//! Shared pager state, rollback-journal framing, and transaction teardown.

use super::access::MainJournal;
use super::{super_journal_page, JournalMode, LockingMode, PageReinitializer, Pgno};
use crate::bitvec::Bitvec;
use crate::memjournal::JournalFile;
use crate::pcache::PCache;
use crate::wal::{ExclusiveMode, Wal, WalSavepoint};
use core::random::{sqlite3_randomness, EntropySource};
use core::sqliteint::{
    BackupObserver, Bitvec as _, BusyHandler, DbError, DbResult, FileName, ResultCode,
};
use core::sqlitelimit::SQLITE_MAX_PAGE_SIZE;
use std::ffi::{c_char, OsStr};
use std::num::NonZeroU32;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::sync::{Arc, Mutex};
use vfs::os::{
    os_delete, vfs_find, FileControl, LockLevel, OpenFlags, OsFile, SyncFlags, Vfs, VfsEntropy,
    IOERR_WRITE,
};

pub(super) const MAGIC: [u8; 8] = [0xd9, 0xd5, 0x05, 0xf9, 0x20, 0xa1, 0x63, 0xd7];
pub(super) const MAX_SECTOR_SIZE: u32 = 65_536;
pub(super) const SPILL_OFF: u8 = 0x01;
pub(super) const SPILL_ROLLBACK: u8 = 0x02;
pub const SPILL_NO_SYNC: u8 = 0x04;
// The active profile enables neither atomic-write optimization.
pub const DIRECT_MODE: bool = false;
pub(super) const ROLLBACK_JOURNAL_BUFFER: i32 = 0;

pub(super) const IOCAP_SAFE_APPEND: u32 = 0x0200;
const IOCAP_UNDELETABLE_WHEN_OPEN: u32 = 0x0800;
const IOCAP_SUBPAGE_READ: u32 = 0x8000;
const FCNTL_COMMIT_PHASETWO: i32 = 22;
const HEADER_FIELDS_SIZE: usize = 28;

// PAGERTRACE and SQLITE_TEST counters are disabled in the active profile.
// Page hashes are only used by the inactive SQLITE_CHECK_PAGES profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum PagerState {
    Open,
    Reader,
    WriterLocked,
    WriterCacheModified,
    WriterDbModified,
    WriterFinished,
    Error,
}

impl PagerState {
    pub(super) fn can_write(self) -> bool {
        matches!(
            self,
            Self::WriterLocked | Self::WriterCacheModified | Self::WriterDbModified
        )
    }
}

pub(super) struct PagerSavepoint {
    pub(super) original_size: Pgno,
    pub(super) in_savepoint: Bitvec,
    pub(super) journal_offset: u64,
    pub(super) header_offset: u64,
    pub(super) subrecord: u32,
    pub(super) truncate_on_release: bool,
    pub(super) wal: Option<WalSavepoint>,
}

/// State shared by the access, recovery and transaction parts of the pager.
pub(super) struct PagerAccess {
    pub(super) vfs: Arc<dyn Vfs>,
    pub(super) vfs_flags: OpenFlags,
    pub(super) file: Option<Arc<Mutex<OsFile>>>,
    pub(super) filenames: Arc<super::PagerFilenames>,
    pub(super) database_id: super::PagerFileIdentity,
    pub(super) rollback_id: super::PagerFileIdentity,
    pub(super) wal_id: Option<super::PagerFileIdentity>,
    pub(super) state: PagerState,
    /// `None` is an unknown OS lock after a failed unlock in the error state.
    /// Recovery must acquire EXCLUSIVE before trusting the database again.
    pub(super) lock: Option<LockLevel>,
    pub(super) locking_mode: LockingMode,
    pub(super) journal_mode: JournalMode,
    pub(super) temporary: bool,
    pub(super) memory: bool,
    pub(super) memory_vfs: bool,
    pub(super) read_only: bool,
    pub(super) no_lock: bool,
    pub(super) use_journal: bool,
    pub(super) no_sync: bool,
    pub(super) full_sync: bool,
    pub(super) extra_sync: bool,
    pub(super) sync_flags: SyncFlags,
    pub(super) wal_sync_flags: u8,
    pub(super) mmap_enabled: bool,
    pub(super) spill_flags: u8,
    pub(super) busy: BusyHandler,
    pub(super) error: Option<DbError>,
    pub(super) cache: PCache,
    pub(super) page_size: NonZeroU32,
    pub(super) sector_size: u32,
    pub(super) extra_size: usize,
    pub(super) scratch: Vec<u8>,
    pub(super) size: Pgno,
    pub(super) original_size: Pgno,
    pub(super) file_size: Pgno,
    pub(super) hint_size: Pgno,
    pub(super) max_page: Pgno,
    pub(super) journal: Option<MainJournal>,
    pub(super) in_journal: Option<Bitvec>,
    pub(super) journal_offset: u64,
    pub(super) journal_header: u64,
    pub(super) journal_records: u32,
    pub(super) checksum_seed: u32,
    pub(super) super_journal_written: bool,
    pub(super) journal_size_limit: i64,
    pub(super) subjournal: Option<JournalFile>,
    pub(super) subrecords: u32,
    pub(super) subjournal_in_memory: bool,
    pub(super) savepoints: Vec<PagerSavepoint>,
    pub(super) change_count_done: bool,
    pub(super) file_version: [u8; 16],
    pub(super) data_version: u32,
    pub(super) hits: u64,
    pub(super) misses: u64,
    pub(super) writes: u64,
    pub(super) spills: u64,
    pub(super) wal: Option<Box<dyn Wal>>,
    pub(super) reinitialize: PageReinitializer,
    pub(super) backups: Vec<Box<dyn BackupObserver + Send>>,
    pub(super) has_held_shared_lock: bool,
}

pub(super) fn path(bytes: &[u8]) -> &Path {
    Path::new(OsStr::from_bytes(bytes))
}

struct DefaultVfsEntropy;

impl EntropySource for DefaultVfsEntropy {
    fn fill_entropy(&self, output: &mut [u8]) -> DbResult<()> {
        if let Some(vfs) = vfs_find(None)? {
            VfsEntropy(vfs.as_ref()).fill_entropy(output)
        } else {
            output.fill(0);
            Ok(())
        }
    }
}

pub(super) fn main_journal(pager: &mut PagerAccess) -> DbResult<&mut MainJournal> {
    pager
        .journal
        .as_mut()
        .ok_or_else(|| DbError::new(ResultCode::MISUSE, "rollback journal is not open"))
}

fn read_u32(mut read: impl FnMut(u64, &mut [u8]) -> DbResult<()>, offset: u64) -> DbResult<u32> {
    let mut word = [0; 4];
    read(offset, &mut word)?;
    Ok(u32::from_be_bytes(word))
}

fn write_u32(journal: &mut MainJournal, offset: u64, value: u32) -> DbResult<()> {
    journal.write(offset, &value.to_be_bytes())
}

pub(super) fn header_offset(pager: &PagerAccess) -> Option<u64> {
    let sector = u64::from(pager.sector_size);
    pager.journal_offset.div_ceil(sector).checked_mul(sector)
}

pub(super) fn record_size(pager: &PagerAccess, main: bool) -> u64 {
    u64::from(pager.page_size.get()) + if main { 8 } else { 4 }
}

pub(super) fn super_journal_name(bytes: &[u8]) -> bool {
    let Some(tail) = bytes.last_chunk::<12>() else {
        return false;
    };
    tail.starts_with(b"-mj") && tail[9] == b'9' && tail[3..].iter().all(u8::is_ascii_hexdigit)
}

pub(super) fn read_super_journal(
    size: u64,
    max_path: usize,
    mut read: impl FnMut(u64, &mut [u8]) -> DbResult<()>,
) -> DbResult<Option<Vec<u8>>> {
    if size < 16 {
        return Ok(None);
    }
    let len = read_u32(&mut read, size - 16)? as usize;
    if len == 0 || len > max_path || len as u64 > size - 16 {
        return Ok(None);
    }
    let checksum = read_u32(&mut read, size - 12)?;
    let mut magic = [0; 8];
    read(size - 8, &mut magic)?;
    let mut name = Vec::new();
    if let Err(error) = name.try_reserve_exact(len) {
        return if magic == MAGIC {
            Err(error.into())
        } else {
            Ok(None)
        };
    }
    name.resize(len, 0);
    read(size - 16 - len as u64, &mut name)?;
    let (unsigned, signed) = name.iter().fold((0u32, 0u32), |(u, s), &b| {
        (u.wrapping_add(u32::from(b)), s.wrapping_add(b as i8 as u32))
    });
    if magic != MAGIC || (checksum != unsigned && checksum != signed) {
        return Ok(None);
    }
    // The checksum covers the whole on-disk name; path lookup uses its C-string prefix.
    if let Some(end) = name.iter().position(|&b| b == 0) {
        name.truncate(end);
    }
    Ok(super_journal_name(&name).then_some(name))
}

impl PagerAccess {
    pub(super) fn lock_db(&mut self, level: LockLevel) -> DbResult<()> {
        debug_assert!(matches!(
            level,
            LockLevel::Shared | LockLevel::Reserved | LockLevel::Exclusive
        ));
        if self.lock.is_some_and(|current| current >= level) {
            return Ok(());
        }
        if !self.no_lock {
            self.db()?.lock(level)?;
        }
        if self.lock.is_some() || level == LockLevel::Exclusive {
            self.lock = Some(level);
        }
        Ok(())
    }

    pub(super) fn unlock_db(&mut self, level: LockLevel) -> DbResult<()> {
        debug_assert!(matches!(level, LockLevel::None | LockLevel::Shared));
        let result = if self.file.is_some() {
            let result = if self.no_lock {
                Ok(())
            } else {
                self.db().and_then(|mut db| db.unlock(level))
            };
            if self.lock.is_some() {
                self.lock = Some(level);
            }
            result
        } else {
            Ok(())
        };
        self.change_count_done = self.temporary;
        result
    }

    pub(super) fn pager_error(&mut self, result: DbResult<()>) -> DbResult<()> {
        if let Err(error) = &result {
            if !self.memory && matches!(error.code.primary(), ResultCode::IOERR | ResultCode::FULL)
            {
                self.error = Some(error.clone());
                self.state = PagerState::Error;
            }
        }
        result
    }

    pub(super) fn check_error(&self) -> DbResult<()> {
        match &self.error {
            Some(error) => Err(error.clone()),
            None => Ok(()),
        }
    }

    fn notify_cache_reset(&mut self) {
        self.data_version = self.data_version.wrapping_add(1);
        for backup in &mut self.backups {
            backup.restart();
        }
    }

    pub(super) fn reset_cache(&mut self) -> DbResult<()> {
        self.notify_cache_reset();
        self.cache.clear()
    }

    pub(super) fn reset_cache_and_pins(&mut self) {
        self.cache.invalidate_pins();
        self.notify_cache_reset();
    }

    pub(super) fn data_version(&self) -> u32 {
        self.data_version
    }

    pub(super) fn direct_read_ok(&mut self, page: Pgno) -> DbResult<bool> {
        if self.file.is_none() || self.cache.is_dirty() || self.db()?.io_methods().is_none() {
            return Ok(false);
        }
        // Eligibility only checks for a returned frame. Ordinary reads still
        // propagate WAL lookup errors.
        if self
            .wal
            .as_mut()
            .is_some_and(|wal| matches!(wal.find_frame(page), Ok(Some(_))))
        {
            return Ok(false);
        }

        Ok(self.db()?.device_characteristics() & IOCAP_SUBPAGE_READ != 0)
    }

    pub(super) fn write_journal_header(&mut self) -> DbResult<()> {
        for savepoint in &mut self.savepoints {
            if savepoint.header_offset == 0 {
                savepoint.header_offset = self.journal_offset;
            }
        }
        let offset = header_offset(self)
            .ok_or_else(|| DbError::new(IOERR_WRITE, "journal header offset overflows"))?;
        self.journal_header = offset;
        self.journal_offset = offset;
        let unrestricted_count = self.no_sync
            || self.journal_mode == JournalMode::Memory
            || self.db()?.device_characteristics() & IOCAP_SAFE_APPEND != 0;
        if self.journal_mode != JournalMode::Memory {
            let mut seed = [0; 4];
            sqlite3_randomness(Some(&DefaultVfsEntropy), Some(&mut seed))?;
            self.checksum_seed = u32::from_ne_bytes(seed);
        }
        let len = self.page_size.get().min(self.sector_size) as usize;
        let bytes = &mut self.scratch[..len];
        bytes.fill(0);
        if unrestricted_count {
            bytes[..8].copy_from_slice(&MAGIC);
            bytes[8..12].copy_from_slice(&u32::MAX.to_be_bytes());
        }
        let (fields, _) = bytes[12..HEADER_FIELDS_SIZE].as_chunks_mut::<4>();
        for (slot, value) in fields.iter_mut().zip([
            self.checksum_seed,
            self.original_size,
            self.sector_size,
            self.page_size.get(),
        ]) {
            *slot = value.to_be_bytes();
        }
        let journal = self
            .journal
            .as_mut()
            .expect("journal header requires an open journal");
        let end = offset
            .checked_add(u64::from(self.sector_size))
            .ok_or_else(|| DbError::new(IOERR_WRITE, "journal header end overflows"))?;
        while self.journal_offset < end {
            let count = (end - self.journal_offset).min(len as u64) as usize;
            let result = journal.write(self.journal_offset, &bytes[..count]);
            self.journal_offset += count as u64;
            result?;
        }
        Ok(())
    }

    pub(super) fn read_journal_header(
        &mut self,
        hot: bool,
        size: u64,
        resize: impl FnOnce(&mut Self, u32) -> DbResult<()>,
    ) -> DbResult<Option<(u32, Pgno)>> {
        let Some(at) = header_offset(self) else {
            return Ok(None);
        };
        self.journal_offset = at;
        let Some(end) = at
            .checked_add(u64::from(self.sector_size))
            .filter(|&end| end <= size)
        else {
            return Ok(None);
        };
        let check_magic = hot || at != self.journal_header;
        let journal = main_journal(self)?;
        if check_magic {
            let mut magic = [0; 8];
            journal.read(at, &mut magic)?;
            if magic != MAGIC {
                return Ok(None);
            }
        }
        let mut read = |offset, out: &mut [u8]| journal.read(offset, out);
        let records = read_u32(&mut read, at + 8)?;
        let seed = read_u32(&mut read, at + 12)?;
        // Preserve the newly read seed even if reading the next field fails.
        let pages = read_u32(&mut read, at + 16);
        self.checksum_seed = seed;
        let pages = pages?;
        if at == 0 {
            let current_page_size = self.page_size.get();
            let journal = main_journal(self)?;
            let mut read = |offset, out: &mut [u8]| journal.read(offset, out);
            let sector = read_u32(&mut read, 20)?;
            let page_size = match read_u32(&mut read, 24)? {
                0 => current_page_size,
                n => n,
            };
            if !(32..=MAX_SECTOR_SIZE).contains(&sector)
                || !sector.is_power_of_two()
                || !(512..=SQLITE_MAX_PAGE_SIZE).contains(&page_size)
                || !page_size.is_power_of_two()
            {
                return Ok(None);
            }
            let result = resize(self, page_size);
            self.sector_size = sector;
            self.journal_offset = u64::from(sector);
            result?;
        } else {
            self.journal_offset = end;
        }
        Ok(Some((records, pages)))
    }

    pub(super) fn write_super_journal(&mut self, name: Option<&FileName>) -> DbResult<()> {
        let Some(name) = name.filter(|_| {
            self.filenames.journal().is_some()
                && self.journal.is_some()
                && self.journal_mode != JournalMode::Memory
        }) else {
            return Ok(());
        };
        let name = &name.path;
        // The parent VFS owns this name; only recovery applies the child bound.
        if !super_journal_name(name) || name.contains(&0) {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "invalid super-journal filename",
            ));
        }
        let len = u32::try_from(name.len())
            .map_err(|_| DbError::new(ResultCode::MISUSE, "super-journal filename is too long"))?;
        let checksum = name
            .iter()
            .fold(0u32, |sum, &b| sum.wrapping_add(b as c_char as u32));
        self.super_journal_written = true;
        if self.full_sync {
            self.journal_offset = header_offset(self)
                .ok_or_else(|| DbError::new(IOERR_WRITE, "journal header offset overflows"))?;
        }
        let at = self.journal_offset;
        let end = at
            .checked_add(u64::from(len) + 20)
            .ok_or_else(|| DbError::new(IOERR_WRITE, "super-journal offset overflows"))?;
        let marker = super_journal_page(self.page_size);
        let journal = main_journal(self)?;
        write_u32(journal, at, marker)?;
        journal.write(at + 4, name)?;
        write_u32(journal, end - 16, len)?;
        write_u32(journal, end - 12, checksum)?;
        journal.write(end - 8, &MAGIC)?;
        self.journal_offset = end;
        let journal = main_journal(self)?;
        if journal.file_size()? > end {
            journal.truncate(end)?;
        }
        Ok(())
    }

    pub(super) fn add_to_savepoints(&mut self, pgno: Pgno) -> DbResult<()> {
        let mut result = Ok(());
        for savepoint in &mut self.savepoints {
            if pgno <= savepoint.original_size {
                let set = savepoint.in_savepoint.set(pgno);
                result = result.and(set);
            }
        }
        result
    }

    pub(super) fn subjournal_requires_page(&mut self, pgno: Pgno) -> bool {
        let Some(first) = self.savepoints.iter().position(|savepoint| {
            pgno <= savepoint.original_size && !savepoint.in_savepoint.test(pgno)
        }) else {
            return false;
        };
        for savepoint in &mut self.savepoints[first + 1..] {
            savepoint.truncate_on_release = false;
        }
        true
    }

    fn release_all_savepoints(&mut self) {
        self.savepoints = Vec::new();
        if self.locking_mode != LockingMode::Exclusive
            || self
                .subjournal
                .as_ref()
                .is_some_and(JournalFile::is_in_memory)
        {
            self.subjournal = None;
        }
        self.subrecords = 0;
    }

    pub(super) fn flush_on_commit(&self, commit: bool) -> bool {
        !self.temporary
            || (commit
                && self.file.is_some()
                && self.state >= PagerState::WriterCacheModified
                && self.cache.percent_dirty() >= 25)
    }

    pub(super) fn unlock(&mut self) {
        self.in_journal = None;
        self.release_all_savepoints();
        // SQLite does not emit pager diagnostics for these cleanup results.
        if let Some(wal) = &mut self.wal {
            if self.state == PagerState::Error {
                let _ = wal.end_write();
            }
            wal.end_read();
            self.state = PagerState::Open;
        } else if self.locking_mode == LockingMode::Normal {
            let characteristics = self.db().map_or(0, |file| file.device_characteristics());
            let keep_journal = matches!(
                self.journal_mode,
                JournalMode::Persist | JournalMode::Truncate
            ) && characteristics & IOCAP_UNDELETABLE_WHEN_OPEN != 0;
            if !keep_journal {
                self.journal = None;
            }
            if self.unlock_db(LockLevel::None).is_err() && self.state == PagerState::Error {
                self.lock = None;
            }
            self.state = PagerState::Open;
        }
        if self.error.is_some() {
            if self.temporary {
                self.state = if self.journal.is_some() {
                    PagerState::Open
                } else {
                    PagerState::Reader
                };
            } else {
                let _ = self.reset_cache();
                self.change_count_done = false;
                self.state = PagerState::Open;
            }
            if self.mmap_enabled {
                let _ = self.db().and_then(|mut file| file.unfetch());
            }
            self.error = None;
        }
        self.journal_offset = 0;
        self.journal_header = 0;
        self.super_journal_written = false;
    }

    fn zero_journal_header(&mut self, truncate: bool) -> DbResult<()> {
        if self.journal_offset == 0 {
            return Ok(());
        }
        let limit = self.journal_size_limit;
        let sync = (!self.no_sync).then_some(self.sync_flags | SyncFlags::DATA_ONLY);
        let journal = main_journal(self)?;
        if truncate || limit == 0 {
            journal.truncate(0)?;
        } else {
            journal.write(0, &[0; HEADER_FIELDS_SIZE])?;
        }
        if let Some(flags) = sync {
            journal.sync(flags)?;
        }
        if limit > 0 && journal.file_size()? > limit as u64 {
            journal.truncate(limit as u64)?;
        }
        Ok(())
    }

    fn finalize_journal(&mut self, has_super: bool) -> DbResult<()> {
        let Some(journal) = &mut self.journal else {
            return Ok(());
        };
        if matches!(journal, MainJournal::New(file) if file.is_in_memory()) {
            self.journal = None;
        } else if self.journal_mode == JournalMode::Truncate {
            if std::mem::take(&mut self.journal_offset) != 0 {
                journal.truncate(0)?;
                if self.full_sync {
                    journal.sync(self.sync_flags)?;
                }
            }
        } else if self.journal_mode == JournalMode::Persist
            || (self.locking_mode == LockingMode::Exclusive && !self.journal_mode.is_wal())
        {
            let result = self.zero_journal_header(has_super || self.temporary);
            self.journal_offset = 0;
            return result;
        } else {
            self.journal = None;
            if !self.temporary {
                let name = self
                    .filenames
                    .journal()
                    .ok_or_else(|| DbError::new(ResultCode::MISUSE, "journal has no filename"))?;
                os_delete(self.vfs.as_ref(), path(&name.path), self.extra_sync)?;
            }
        }
        Ok(())
    }

    pub(super) fn end_transaction(
        &mut self,
        has_super: bool,
        commit: bool,
        truncate_database: impl FnOnce(&mut Self, Pgno) -> DbResult<()>,
    ) -> DbResult<()> {
        if self.state < PagerState::WriterLocked
            && self.lock.is_some_and(|lock| lock < LockLevel::Reserved)
        {
            return Ok(());
        }
        self.release_all_savepoints();
        let mut result = self.finalize_journal(has_super);
        self.in_journal = None;
        self.journal_records = 0;
        if result.is_ok() {
            if self.memory || self.flush_on_commit(commit) {
                self.cache.clean_all();
            } else {
                self.cache.clear_writable();
            }
            result = self.cache.truncate(self.size);
        }
        let mut unlock = Ok(());
        if let Some(wal) = &mut self.wal {
            unlock = wal.end_write();
        } else if result.is_ok() && commit && self.file_size > self.size {
            result = truncate_database(self, self.size);
        }
        if result.is_ok() && commit && self.file.is_some() {
            result = match self.db().and_then(|mut file| {
                file.file_control(FileControl::Custom {
                    opcode: FCNTL_COMMIT_PHASETWO,
                    argument: &mut (),
                })
            }) {
                Err(error) if error.code == ResultCode::NOTFOUND => Ok(()),
                outcome => outcome,
            };
        }
        if self.locking_mode == LockingMode::Normal
            && self
                .wal
                .as_mut()
                .is_none_or(|wal| wal.exclusive_mode(ExclusiveMode::Leave))
        {
            let downgrade = self.unlock_db(LockLevel::Shared);
            unlock = unlock.and(downgrade);
        }
        if self.error.is_none() {
            self.state = PagerState::Reader;
        }
        self.super_journal_written = false;
        result.and(unlock)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::memjournal::{journal_open, mem_journal_open};
    use crate::pager::PAGER_MEMORY;
    use crate::pcache1::PCacheGlobal;
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};
    use vfs::os::{os_open, IOERR_SHORT_READ};
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    struct TestDir(PathBuf);

    impl TestDir {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            loop {
                let path = std::env::temp_dir().join(format!(
                    "sqlite-pager-state-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed),
                ));
                match fs::create_dir(&path) {
                    Ok(()) => return Self(path.canonicalize().unwrap()),
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(error) => panic!("create pager state test directory: {error}"),
                }
            }
        }

        fn pager(&self) -> PagerAccess {
            let path = self.0.join("db");
            test_pager(Some(&filename(path.as_os_str().as_bytes())), 0)
        }
    }

    impl Drop for TestDir {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn filename(bytes: &[u8]) -> FileName {
        FileName {
            path: bytes.into(),
            parameters: Vec::new(),
        }
    }

    fn test_pager(name: Option<&FileName>, flags: u8) -> PagerAccess {
        PagerAccess::open_with_cache(
            Arc::new(UnixVfs::new(b"pager-state-test", LockingStyle::DotFile)),
            name,
            16,
            flags,
            OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            Box::new(|_| {}),
            |page_size, extra, purgeable| {
                PCache::with_config(
                    page_size,
                    extra,
                    purgeable,
                    Arc::new(PCacheGlobal::local_bulk(0)),
                )
            },
        )
        .unwrap()
    }

    #[test]
    fn header_spans_a_sector_and_preserves_the_seed_on_a_short_read() {
        let mut pager = test_pager(None, PAGER_MEMORY);
        pager.journal = Some(MainJournal::New(mem_journal_open()));
        let page_size = pager.page_size.get();
        pager.sector_size = 2 * page_size;
        pager.original_size = 13;
        pager.checksum_seed = 0x1020_3040;
        pager.write_journal_header().unwrap();
        assert_eq!(pager.journal_offset, u64::from(2 * page_size));
        let mut first = [0; 28];
        let mut second = [0; 28];
        let journal = main_journal(&mut pager).unwrap();
        journal.read(0, &mut first).unwrap();
        journal.read(u64::from(page_size), &mut second).unwrap();
        assert_eq!(first, second);
        assert_eq!(
            &first[..12],
            &[0xd9, 0xd5, 0x05, 0xf9, 0x20, 0xa1, 0x63, 0xd7, 255, 255, 255, 255]
        );

        // Legacy journals put zero in the page-size word.
        journal.write(0, &[&first[..24], &[0; 4]].concat()).unwrap();
        pager.journal_offset = 0;
        assert_eq!(
            pager
                .read_journal_header(true, u64::from(2 * page_size), |_, requested| {
                    assert_eq!(requested, page_size);
                    Ok(())
                })
                .unwrap(),
            Some((u32::MAX, 13)),
        );
        main_journal(&mut pager).unwrap().truncate(16).unwrap();
        pager.checksum_seed = 0;
        pager.journal_offset = 0;
        let error = pager
            .read_journal_header(true, u64::from(2 * page_size), |_, _| {
                panic!("incomplete journal must not request a resize")
            })
            .unwrap_err();
        assert_eq!(error.code, IOERR_SHORT_READ);
        assert_eq!(pager.checksum_seed, 0x1020_3040);
        assert_eq!(pager.journal_offset, 0);
    }

    #[test]
    fn super_journal_uses_native_checksum_and_accepts_either_byte_sign() {
        let dir = TestDir::new();
        let mut pager = dir.pager();
        let (file, _) = os_open(
            pager.vfs.as_ref(),
            pager.filenames.journal(),
            OpenFlags::MAIN_JOURNAL | OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        pager.journal = Some(MainJournal::Recovered(file));
        main_journal(&mut pager)
            .unwrap()
            .write(0, &[0; 2048])
            .unwrap();
        pager.full_sync = true;
        pager.sector_size = 512;
        pager.journal_offset = 513;
        let name = filename(b"\xff-mj0123459ab");
        pager.write_super_journal(Some(&name)).unwrap();
        let end = pager.journal_offset;
        assert_eq!(end, 1024 + 20 + name.path.len() as u64);
        let pending = super_journal_page(pager.page_size);
        let journal = main_journal(&mut pager).unwrap();
        assert_eq!(journal.file_size().unwrap(), end);
        assert_eq!(
            read_u32(|at, out| journal.read(at, out), 1024).unwrap(),
            pending
        );
        let ascii_sum: u32 = b"-mj0123459ab".iter().map(|&b| u32::from(b)).sum();
        let native = if c_char::MIN < 0 {
            ascii_sum - 1
        } else {
            ascii_sum + 255
        };
        assert_eq!(
            read_u32(|at, out| journal.read(at, out), end - 12).unwrap(),
            native
        );
        for checksum in [ascii_sum - 1, ascii_sum + 255, ascii_sum] {
            write_u32(journal, end - 12, checksum).unwrap();
            let found =
                read_super_journal(end, name.path.len(), |at, out| journal.read(at, out)).unwrap();
            assert_eq!(
                found.as_deref(),
                (checksum != ascii_sum).then_some(name.path.as_ref())
            );
        }
    }

    #[test]
    fn exclusive_teardown_reuses_only_the_file_backed_statement_journal() {
        let dir = TestDir::new();
        let mut pager = dir.pager();
        pager.locking_mode = LockingMode::Exclusive;
        pager.lock_db(LockLevel::Shared).unwrap();
        pager.lock_db(LockLevel::Exclusive).unwrap();
        let sub_name = dir.0.join("subjournal");
        let flags = OpenFlags::SUBJOURNAL | OpenFlags::READ_WRITE | OpenFlags::CREATE;
        let mut subjournal = journal_open(
            Arc::clone(&pager.vfs),
            Some(filename(sub_name.as_os_str().as_bytes())),
            flags,
            0,
        )
        .unwrap();
        subjournal.write(0, b"old").unwrap();
        pager.subjournal = Some(subjournal);
        pager.state = PagerState::WriterLocked;
        pager.subrecords = 1;
        pager.open_savepoints(1).unwrap();
        pager
            .end_transaction(false, false, |_, _| {
                panic!("rollback must not truncate here")
            })
            .unwrap();
        assert_eq!(pager.state, PagerState::Reader);
        assert_eq!(pager.lock, Some(LockLevel::Exclusive));
        assert_eq!(pager.subrecords, 0);
        assert!(pager.savepoints.is_empty());
        let subjournal = pager
            .subjournal
            .as_mut()
            .expect("on-disk subjournal stays open");
        let mut data = [0; 3];
        subjournal.read(0, &mut data).unwrap();
        assert_eq!(&data, b"old");

        pager.subjournal = Some(mem_journal_open());
        pager.state = PagerState::WriterLocked;
        pager
            .end_transaction(false, false, |_, _| unreachable!())
            .unwrap();
        assert!(pager.subjournal.is_none());
    }

    #[test]
    fn persist_finalization_downgrades_the_lock_even_when_the_header_write_fails() {
        let dir = TestDir::new();
        let mut pager = dir.pager();
        let path = dir.0.join("db-journal");
        fs::write(&path, [0xa5; 512]).unwrap();
        pager.journal_mode = JournalMode::Persist;
        pager.journal_size_limit = 64;
        for (access, expected_error) in [
            (OpenFlags::READ_ONLY, Some(IOERR_WRITE)),
            (OpenFlags::READ_WRITE, None),
        ] {
            let (file, _) = os_open(
                pager.vfs.as_ref(),
                pager.filenames.journal(),
                access | OpenFlags::MAIN_JOURNAL,
            )
            .unwrap();
            pager.journal = Some(MainJournal::Recovered(file));
            pager.lock_db(LockLevel::Shared).unwrap();
            pager.lock_db(LockLevel::Exclusive).unwrap();
            pager.journal_offset = 512;
            pager.state = PagerState::WriterFinished;
            let actual = pager
                .end_transaction(false, true, |_, _| panic!("database size is unchanged"))
                .err()
                .map(|error| error.code);
            assert_eq!(actual, expected_error);
            assert_eq!(pager.state, PagerState::Reader);
            assert_eq!(pager.lock, Some(LockLevel::Shared));
            assert_eq!(pager.journal_offset, 0);
            let bytes = fs::read(&path).unwrap();
            if expected_error.is_some() {
                assert_eq!(bytes, [0xa5; 512]);
            } else {
                assert_eq!(&bytes[..28], &[0; 28]);
                assert_eq!(&bytes[28..], &[0xa5; 36]);
            }
        }
    }

    #[test]
    fn failed_error_unlock_keeps_lock_unknown_until_exclusive_recovery() {
        let dir = TestDir::new();
        let mut pager = dir.pager();
        pager.lock_db(LockLevel::Shared).unwrap();
        pager.lock_db(LockLevel::Exclusive).unwrap();
        let blocker = dir.0.join("db.lock").join("block-rmdir");
        fs::write(&blocker, []).unwrap();
        assert_eq!(
            pager
                .pager_error(Err(DbError::new(IOERR_WRITE, "write failed")))
                .unwrap_err()
                .code,
            IOERR_WRITE
        );
        pager.unlock();
        assert_eq!(pager.state, PagerState::Open);
        assert!(pager.error.is_none());
        assert_eq!(pager.data_version(), 2);
        assert_eq!(pager.lock, None);
        fs::remove_file(blocker).unwrap();
        pager.lock_db(LockLevel::Shared).unwrap();
        assert_eq!(pager.lock, None);
        pager.lock_db(LockLevel::Exclusive).unwrap();
        assert_eq!(pager.lock, Some(LockLevel::Exclusive));
        pager.unlock_db(LockLevel::None).unwrap();
    }
}
