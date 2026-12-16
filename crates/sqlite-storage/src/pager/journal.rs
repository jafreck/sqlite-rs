//! Rollback-journal playback, pager configuration, and dirty-page I/O.

use super::access::{MainJournal, PagerAccess, PagerAccessOps, PagerState};
use super::commit::PagerCommitOps;
use super::state::{
    header_offset, main_journal, path, read_super_journal, record_size, super_journal_name,
    IOCAP_SAFE_APPEND, MAGIC, MAX_SECTOR_SIZE, SPILL_OFF, SPILL_ROLLBACK,
};
use super::{
    lock_database_file, super_journal_page, ClosePolicy, DbPage, JournalFileIdentity, JournalMode,
    LockingMode, PageReinitializer, Pager, PagerFileAccess, PagerFileIdentity, PagerFilenames,
    PagerIo, Pgno, VfsBusyHandler,
    PAGER_CACHESPILL, PAGER_CKPT_FULLFSYNC, PAGER_FULLFSYNC, PAGER_SYNCHRONOUS_EXTRA,
    PAGER_SYNCHRONOUS_FULL, PAGER_SYNCHRONOUS_MASK, PAGER_SYNCHRONOUS_OFF,
};
use crate::bitvec::Bitvec;
use crate::pcache::{PCache, PGHDR_DONT_WRITE, PGHDR_NEED_SYNC};
use crate::wal::{checkpoint_sync_flags, WalFrame, WalUndoReader};
use core::fault::{begin_benign_malloc, end_benign_malloc};
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{
    BackupObserver, Bitvec as _, BusyHandler, CheckpointMode, CheckpointOutcome, DbError, DbResult,
    FileName, InterruptFlag, ResultCode, SavepointOp,
};
use core::sqlitelimit::SQLITE_MAX_PAGE_SIZE;
use core::status::PagerEvent;
use std::num::NonZeroU32;
use std::sync::{Arc, Mutex};
use vfs::os::{
    os_access, os_delete, os_open, Access, FileControl, LockLevel, OpenFlags, OsFile, SyncFlags,
    Vfs, IOERR_SHORT_READ, IOERR_WRITE, SQLITE_DEFAULT_SECTOR_SIZE,
};

const IOCAP_SEQUENTIAL: u32 = 0x0400;
const IOCAP_POWERSAFE_OVERWRITE: u32 = 0x1000;
const FCNTL_SIZE_HINT: i32 = 5;
pub(super) const FCNTL_BUSYHANDLER: i32 = 15;
const NOTICE_RECOVER_ROLLBACK: ResultCode = ResultCode(ResultCode::NOTICE.0 | (2 << 8));

/// A pager with the storage-owned journal and cache I/O implementation.
pub struct JournalPager {
    access: PagerAccess,
    journal: JournalOps,
}

#[cfg(test)]
impl JournalPager {
    fn reserved_bytes(&self) -> u8 {
        self.journal.reserve
    }
}

/// Journal state not shared with the pager's access and commit ranges.
#[derive(Default)]
pub struct JournalOps {
    reserve: u8,
    mmap_limit: i64,
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn corrupt(message: &'static str) -> DbError {
    DbError::new(ResultCode::CORRUPT, message)
}

fn diagnostic(result: DbResult<()>) {
    if let Err(error) = result {
        let _ = sqlite3_log(
            error.code,
            b"%s",
            &[PrintfArg::Text(Some(error.message_bytes()))],
            &mut PrintfContext::default(),
        );
    }
}

fn be32(bytes: &[u8]) -> u32 {
    u32::from_be_bytes(bytes.try_into().expect("four-byte SQLite field"))
}

fn zeroed(len: usize) -> DbResult<Vec<u8>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(len)?;
    buffer.resize(len, 0);
    Ok(buffer)
}

fn backup_update(backups: &mut [Box<dyn BackupObserver + Send>], pgno: Pgno, data: &[u8]) {
    for backup in backups {
        // Backup failures belong to the backup, not to the source pager.
        let _ = backup.update(pgno, data);
    }
}

fn writable_database(pager: &PagerAccess) -> bool {
    pager.file.is_some()
        && matches!(
            pager.state,
            PagerState::Open | PagerState::WriterDbModified | PagerState::WriterFinished
        )
}

fn sector_size(file: Option<&OsFile>) -> u32 {
    let size = file.map_or(SQLITE_DEFAULT_SECTOR_SIZE, OsFile::sector_size);
    if size < 32 {
        512
    } else {
        size.min(MAX_SECTOR_SIZE)
    }
}

fn reset_sector_size(pager: &mut PagerAccess) -> DbResult<()> {
    pager.sector_size = if pager.temporary {
        512
    } else {
        let file = pager.db()?;
        if file.device_characteristics() & IOCAP_POWERSAFE_OVERWRITE != 0 {
            512
        } else {
            sector_size(Some(&file))
        }
    };
    Ok(())
}

fn page_offset(pgno: Pgno, page_size: NonZeroU32) -> u64 {
    u64::from(pgno - 1) * u64::from(page_size.get())
}

fn cached_page(cache: &PCache, pgno: Pgno) -> DbResult<Option<DbPage>> {
    Ok(cache.fetch(pgno, false)?.map(|page| page.pin))
}

fn sync_hot_journal(pager: &mut PagerAccess) -> DbResult<()> {
    let no_sync = pager.no_sync;
    let journal = main_journal(pager)?;
    if !no_sync {
        journal.sync(SyncFlags::NORMAL)?;
    }
    pager.journal_header = journal.file_size()?;
    Ok(())
}

fn open_temporary(pager: &PagerAccess) -> DbResult<OsFile> {
    let flags = pager.vfs_flags
        | OpenFlags::READ_WRITE
        | OpenFlags::CREATE
        | OpenFlags::EXCLUSIVE
        | OpenFlags::DELETE_ON_CLOSE;
    os_open(pager.vfs.as_ref(), None, flags).map(|(file, _)| file)
}

fn size_hint(file: &mut OsFile, mut bytes: i64) {
    file.file_control_hint(FileControl::Custom {
        opcode: FCNTL_SIZE_HINT,
        argument: &mut bytes,
    });
}

fn truncate_database(pager: &mut PagerAccess, pages: Pgno) -> DbResult<()> {
    if !writable_database(pager) {
        return Ok(());
    }
    debug_assert_eq!(pager.lock, Some(LockLevel::Exclusive));
    let page_size = u64::from(pager.page_size.get());
    let new_size = page_size * u64::from(pages);
    let file = Arc::clone(pager.file.as_ref().expect("open database"));
    let mut file = lock_database_file(&file)?;
    let current = file.file_size()?;
    if current != new_size {
        if current > new_size {
            file.truncate(new_size)?;
        } else if new_size - current >= page_size {
            let zeros = &mut pager.scratch[..page_size as usize];
            zeros.fill(0);
            size_hint(&mut file, new_size as i64);
            file.write(new_size - page_size, zeros)?;
        }
        pager.file_size = pages;
    }
    Ok(())
}

fn delete_super_journal(pager: &PagerAccess, name: &[u8]) -> DbResult<()> {
    let Some(ours) = pager.filenames.journal() else {
        return Ok(());
    };
    if !super_journal_name(name) {
        return Ok(());
    }
    let vfs = pager.vfs.as_ref();
    let flags = OpenFlags::READ_ONLY | OpenFlags::SUPER_JOURNAL;
    let (mut super_file, _) = os_open(vfs, Some(&file_name(name)?), flags)?;
    let size = usize::try_from(super_file.file_size()?)
        .map_err(|_| DbError::new(ResultCode::NOMEM, "super-journal size overflows"))?;
    let mut children = zeroed(size)?;
    if size != 0 {
        super_file.read(0, &mut children)?;
    }
    let mut seen = false;
    let mut rest = children.as_slice();
    while !rest.is_empty() {
        let end = rest.iter().position(|&b| b == 0).unwrap_or(rest.len());
        let child = &rest[..end];
        if child == ours.path.as_ref() {
            seen = true;
        } else if os_access(vfs, path(child), Access::Exists)? {
            let (mut file, _) = os_open(vfs, Some(&file_name(child)?), flags)?;
            let size = file.file_size()?;
            if read_super_journal(size, vfs.max_pathname(), |at, buf| file.read(at, buf))?
                .as_deref()
                == Some(name)
            {
                return Ok(());
            }
        }
        rest = &rest[(end + 1).min(rest.len())..];
    }
    drop(super_file);
    if seen {
        os_delete(vfs, path(name), false)?;
    }
    Ok(())
}

fn file_name(bytes: &[u8]) -> DbResult<FileName> {
    let mut path = Vec::new();
    path.try_reserve_exact(bytes.len())?;
    path.extend_from_slice(bytes);
    Ok(FileName {
        path: path.into_boxed_slice(),
        parameters: Vec::new(),
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Playback<T> {
    Continue(T),
    End,
}

impl<T> Playback<T> {
    fn into_savepoint_result(self) -> DbResult<T> {
        match self {
            Self::Continue(value) => Ok(value),
            Self::End => Err(DbError::new(ResultCode::DONE, "end of savepoint journal")),
        }
    }
}

impl JournalOps {
    fn set_page_size(
        &mut self,
        pager: &mut PagerAccess,
        requested: u32,
        reserve: Option<u8>,
    ) -> DbResult<u32> {
        if (512..=SQLITE_MAX_PAGE_SIZE).contains(&requested)
            && requested.is_power_of_two()
            && requested != pager.page_size.get()
            && (!pager.memory || pager.size == 0)
            && pager.cache.reference_count() == 0
        {
            let bytes = if pager.state != PagerState::Open && pager.file.is_some() {
                pager.db()?.file_size()?
            } else {
                0
            };
            let pages = Pgno::try_from(bytes.div_ceil(u64::from(requested)))
                .map_err(|_| corrupt("database page count overflows"))?;
            let scratch = zeroed(requested as usize + 8)?;
            pager.reset_cache()?;
            pager.cache.set_page_size(requested as usize)?;
            pager.scratch = scratch;
            pager.size = pages;
            pager.page_size = NonZeroU32::new(requested).expect("validated page size");
        }
        if let Some(reserve) = reserve {
            self.reserve = reserve;
        }
        self.refresh_mmap_limit(pager);
        Ok(pager.page_size.get())
    }

    fn read_header(
        &mut self,
        pager: &mut PagerAccess,
        hot: bool,
        size: u64,
    ) -> DbResult<Playback<(u32, Pgno)>> {
        pager
            .read_journal_header(hot, size, |pager, page_size| {
                self.set_page_size(pager, page_size, None).map(|_| ())
            })
            .map(|header| header.map_or(Playback::End, Playback::Continue))
    }

    fn playback_page(
        &mut self,
        pager: &mut PagerAccess,
        offset: &mut u64,
        main: bool,
        savepoint: bool,
        done: Option<&mut Bitvec>,
    ) -> DbResult<Playback<()>> {
        let len = pager.page_size.get() as usize;
        let end = offset
            .checked_add(record_size(pager, main))
            .ok_or_else(|| corrupt("journal record offset overflows"))?;
        let mut word = [0; 4];
        let data = &mut pager.scratch[..len];
        if main {
            let journal = pager
                .journal
                .as_mut()
                .ok_or_else(|| misuse("main journal is not open"))?;
            journal.read(*offset, &mut word)?;
            journal.read(*offset + 4, data)?;
        } else {
            let journal = pager
                .subjournal
                .as_mut()
                .ok_or_else(|| corrupt("subjournal is missing"))?;
            journal.read(*offset, &mut word)?;
            journal.read(*offset + 4, data)?;
        }
        *offset = end;
        let pgno = be32(&word);
        if pgno == 0 || pgno == super_journal_page(pager.page_size) {
            return Ok(Playback::End);
        }
        if pgno > pager.size || done.as_ref().is_some_and(|bits| bits.test(pgno)) {
            return Ok(Playback::Continue(()));
        }
        if main {
            main_journal(pager)?.read(end - 4, &mut word)?;
            if !savepoint && pager.rollback_checksum(&pager.scratch[..len]) != be32(&word) {
                return Ok(Playback::End);
            }
        }
        if let Some(done) = done {
            done.set(pgno)?;
        }
        if pgno == 1 {
            self.reserve = pager.scratch[20];
        }
        let mut page = if pager.wal.is_none() {
            cached_page(&pager.cache, pgno)?
        } else {
            None
        };
        let synced = if main {
            pager.no_sync || end <= pager.journal_header
        } else {
            page.as_ref()
                .is_none_or(|page| page.header().flags & PGHDR_NEED_SYNC == 0)
        };
        let mut result = Ok(());
        if pager.wal.is_none() && writable_database(pager) && synced {
            result = pager
                .db()?
                .write(page_offset(pgno, pager.page_size), &pager.scratch[..len]);
            pager.file_size = pager.file_size.max(pgno);
            backup_update(&mut pager.backups, pgno, &pager.scratch[..len]);
        } else if !main && page.is_none() {
            if pgno > pager.max_page {
                return Err(DbError::new(ResultCode::FULL, "pager page limit exceeded"));
            }
            // A forced fetch cannot call the spill callback during rollback.
            let restored = pager.cache.fetch_after_stress(pgno)?.pin;
            restored.make_dirty();
            page = Some(restored);
        }
        if let Some(page) = page {
            page.with_bytes_mut(|bytes, _| bytes.copy_from_slice(&pager.scratch[..len]));
            (pager.reinitialize)(&page);
            if pgno == 1 {
                pager.file_version.copy_from_slice(&pager.scratch[24..40]);
            }
        }
        result.map(Playback::Continue)
    }

    fn playback_main_page(
        &mut self,
        pager: &mut PagerAccess,
        savepoint: bool,
        done: Option<&mut Bitvec>,
    ) -> DbResult<Playback<()>> {
        let mut offset = pager.journal_offset;
        let result = self.playback_page(pager, &mut offset, true, savepoint, done);
        pager.journal_offset = offset;
        result
    }

    fn playback(&mut self, pager: &mut PagerAccess, hot: bool) -> DbResult<()> {
        let saved_page_size = pager.page_size.get();
        let mut count = 0_i64;
        let mut super_name = None;
        let mut super_exists = true;
        let mut result = (|| {
            let max_path = pager.vfs.max_pathname();
            let journal = main_journal(pager)?;
            let size = journal.file_size()?;
            let read = read_super_journal(size, max_path, |at, bytes| journal.read(at, bytes));
            let present = read.and_then(|name| {
                super_name = name;
                super_name.as_ref().map_or(Ok(true), |name| {
                    os_access(pager.vfs.as_ref(), path(name), Access::Exists)
                })
            });
            if !matches!(present, Ok(true)) {
                pager.journal_offset = size;
                super_exists = present?;
                return Ok(());
            }

            pager.journal_offset = 0;
            let mut reset = hot;
            while let Playback::Continue((records, original)) =
                self.read_header(pager, hot, size)?
            {
                let first = pager.journal_offset == u64::from(pager.sector_size);
                let unsynced = !hot
                    && records == 0
                    && pager
                        .journal_header
                        .checked_add(u64::from(pager.sector_size))
                        == Some(pager.journal_offset);
                let records = if records == u32::MAX || unsynced {
                    size.saturating_sub(pager.journal_offset) / record_size(pager, true)
                } else {
                    u64::from(records)
                };
                if first {
                    truncate_database(pager, original)?;
                    pager.size = original;
                    pager.max_page = pager.max_page.max(original);
                }
                for _ in 0..records {
                    if reset {
                        pager.reset_cache()?;
                        reset = false;
                    }
                    match self.playback_main_page(pager, false, None) {
                        Ok(Playback::Continue(())) => count += 1,
                        Ok(Playback::End) => {
                            pager.journal_offset = size;
                            return Ok(());
                        }
                        Err(error) if error.code == IOERR_SHORT_READ => return Ok(()),
                        Err(error) => return Err(error),
                    }
                }
            }
            Ok(())
        })();
        if result.is_ok() {
            result = self.set_page_size(pager, saved_page_size, None).map(|_| ());
        }
        pager.change_count_done = pager.temporary;
        if result.is_ok() && writable_database(pager) {
            result = pager.sync(None);
        }
        result = result.and_then(|()| self.end_transaction(pager, super_name.is_some(), false));
        if super_exists {
            if let Some(name) = super_name {
                result = result.and_then(|()| delete_super_journal(pager, &name));
            }
        }
        if hot && count != 0 {
            let _ = sqlite3_log(
                NOTICE_RECOVER_ROLLBACK,
                b"recovered %d pages from %s",
                &[
                    PrintfArg::Integer(count),
                    PrintfArg::Text(pager.filenames.journal().map(|name| name.path.as_ref())),
                ],
                &mut PrintfContext::default(),
            );
        }
        let sector = reset_sector_size(pager);
        result.and(sector)
    }

    fn rollback_savepoint(
        &mut self,
        pager: &mut PagerAccess,
        index: Option<usize>,
    ) -> DbResult<()> {
        let saved = if let Some(i) = index {
            let point = pager
                .savepoints
                .get(i)
                .ok_or_else(|| misuse("invalid savepoint index"))?;
            Some((
                point.original_size,
                point.journal_offset,
                point.header_offset,
                point.subrecord,
            ))
        } else {
            None
        };
        let mut done = saved
            .map(|(pages, _, _, _)| Bitvec::new(pages))
            .transpose()?;
        pager.size = saved.map_or(pager.original_size, |(pages, _, _, _)| pages);
        pager.change_count_done = pager.temporary;
        if pager.wal.is_some() && saved.is_none() {
            return rollback_wal(pager);
        }

        let size = pager.journal_offset;
        if let Some((_, start, header, _)) = saved.filter(|_| pager.wal.is_none()) {
            let limit = if header == 0 { size } else { header };
            pager.journal_offset = start;
            while pager.journal_offset < limit {
                self.playback_main_page(pager, true, done.as_mut())?
                    .into_savepoint_result()?;
            }
        } else {
            pager.journal_offset = 0;
        }
        while pager.journal_offset < size {
            let (records, _) = self
                .read_header(pager, false, size)?
                .into_savepoint_result()?;
            let records = if records == 0
                && pager
                    .journal_header
                    .checked_add(u64::from(pager.sector_size))
                    == Some(pager.journal_offset)
            {
                size.saturating_sub(pager.journal_offset) / record_size(pager, true)
            } else {
                u64::from(records)
            };
            for _ in 0..records {
                if pager.journal_offset >= size {
                    break;
                }
                self.playback_main_page(pager, true, done.as_mut())?
                    .into_savepoint_result()?;
            }
        }

        if let Some((_, _, _, first)) = saved {
            if let Some(wal) = &mut pager.wal {
                let savepoint = pager.savepoints[index.expect("savepoint index")]
                    .wal
                    .as_mut()
                    .ok_or_else(|| corrupt("missing WAL savepoint state"))?;
                wal.undo_savepoint(savepoint)?;
            }
            let mut offset = u64::from(first) * record_size(pager, false);
            for _ in first..pager.subrecords {
                self.playback_page(pager, &mut offset, false, true, done.as_mut())?
                    .into_savepoint_result()?;
            }
        }
        pager.journal_offset = size;
        Ok(())
    }
}

fn undo_page(
    pager: &mut PagerAccess,
    pgno: Pgno,
    read_wal: &mut WalUndoReader<'_>,
) -> DbResult<()> {
    let result = (|| {
        let Some(page) = pager.cache.pin_for_undo(pgno)? else {
            return Ok(());
        };
        let width = pager.page_size.get() as usize;
        let bytes = &mut pager.scratch[..width];
        let result = (|| {
            if read_wal(bytes)? {
                return Ok(());
            }
            let file = pager
                .file
                .as_ref()
                .ok_or_else(|| misuse("WAL database is not open"))?;
            let mut file = lock_database_file(file)?;
            match file.read(page_offset(pgno, pager.page_size), bytes) {
                Err(error) if error.code == IOERR_SHORT_READ => Ok(()),
                result => result,
            }
        })();
        if pgno == 1 {
            if result.is_ok() {
                pager.file_version.copy_from_slice(&bytes[24..40]);
            } else {
                pager.file_version.fill(0xff);
            }
        }
        result?;
        page.with_bytes_mut(|data, _| data.copy_from_slice(bytes));
        (pager.reinitialize)(&page);
        Ok(())
    })();
    for backup in &mut pager.backups {
        backup.restart();
    }
    result
}

fn rollback_wal(pager: &mut PagerAccess) -> DbResult<()> {
    pager.size = pager.original_size;
    let mut wal = pager.wal.take().expect("WAL rollback");
    let result: DbResult<()> = (|| {
        wal.undo_with_reader(&mut |pgno, read| undo_page(pager, pgno, read))?;
        // Releasing pins during reinitialization can reorder the dirty LRU.
        match pager.cache.dirty_list() {
            Ok(pages) => {
                for pgno in pages {
                    undo_page(pager, pgno, &mut |bytes| wal.read_page(pgno, bytes))?;
                }
            }
            Err(error) if error.code == ResultCode::NOMEM => {
                // Rollback must still work without memory for the snapshot.
                let mut last = 0;
                while let Some(pgno) = pager.cache.next_dirty_page_number(last) {
                    undo_page(pager, pgno, &mut |bytes| wal.read_page(pgno, bytes))?;
                    last = pgno;
                }
            }
            Err(error) => return Err(error),
        }
        Ok(())
    })();
    pager.wal = Some(wal);
    result
}

fn wal_frames(pager: &mut PagerAccess, pages: &[Pgno], commit: bool) -> DbResult<()> {
    let pages = if commit {
        &pages[..pages.partition_point(|&pgno| pgno <= pager.size)]
    } else {
        pages
    };
    if pages.is_empty()
        || (!commit && pages.len() != 1)
        || pages.windows(2).any(|pair| pair[0] >= pair[1])
    {
        return Err(misuse("invalid WAL frame list"));
    }
    let width = pager.page_size.get() as usize;
    let len = width
        .checked_mul(pages.len())
        .ok_or_else(|| DbError::new(ResultCode::NOMEM, "WAL page image size overflows"))?;
    let mut data = zeroed(len)?;
    pager.writes = pager.writes.wrapping_add(pages.len() as u64);
    for (&pgno, bytes) in pages.iter().zip(data.chunks_exact_mut(width)) {
        let page =
            cached_page(&pager.cache, pgno)?.ok_or_else(|| misuse("WAL page is not cached"))?;
        if pgno == 1 {
            pager.write_change_counter(&page);
        }
        page.with_bytes(|data, _| bytes.copy_from_slice(data));
    }
    let wal = pager
        .wal
        .as_mut()
        .ok_or_else(|| misuse("WAL is not open"))?;
    wal.write_frames(
        pager.page_size,
        &mut pages
            .iter()
            .zip(data.chunks_exact(width))
            .map(|(&page, data)| WalFrame { page, data }),
        if commit { pager.size } else { 0 },
        commit,
        pager.wal_sync_flags,
    )?;
    for (&pgno, bytes) in pages.iter().zip(data.chunks_exact(width)) {
        backup_update(&mut pager.backups, pgno, bytes);
    }
    Ok(())
}

fn write_database_pages(pager: &mut PagerAccess, pages: &[Pgno]) -> DbResult<()> {
    let Some(&first) = pages.first() else {
        return Ok(());
    };
    debug_assert_eq!(pager.lock, Some(LockLevel::Exclusive));
    if pager.file.is_none() {
        pager.file = Some(Arc::new(Mutex::new(open_temporary(pager)?)));
    }
    let len = pager.page_size.get() as usize;
    if pager.hint_size < pager.size && (pages.len() > 1 || first > pager.hint_size) {
        size_hint(&mut *pager.db()?, i64::from(pager.size) * len as i64);
        pager.hint_size = pager.size;
    }
    for &pgno in pages {
        if pgno > pager.size {
            continue;
        }
        let page = cached_page(&pager.cache, pgno)?
            .ok_or_else(|| misuse("dirty database page is not cached"))?;
        let flags = page.header().flags;
        if flags & PGHDR_DONT_WRITE != 0 {
            continue;
        }
        debug_assert_eq!(flags & PGHDR_NEED_SYNC, 0);
        if pgno == 1 {
            pager.write_change_counter(&page);
        }
        page.with_bytes(|bytes, _| pager.scratch[..len].copy_from_slice(bytes));
        let result = pager
            .db()?
            .write(page_offset(pgno, pager.page_size), &pager.scratch[..len]);
        if pgno == 1 {
            pager.file_version.copy_from_slice(&pager.scratch[24..40]);
        }
        pager.file_size = pager.file_size.max(pgno);
        pager.writes = pager.writes.wrapping_add(1);
        backup_update(&mut pager.backups, pgno, &pager.scratch[..len]);
        result?;
    }
    Ok(())
}

impl PagerAccessOps for JournalOps {
    fn playback_hot_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()> {
        // Read admission has already synced the hot journal.
        self.playback(pager, true)
    }

    fn unlock(&mut self, pager: &mut PagerAccess) {
        pager.unlock();
    }

    fn unlock_and_rollback(&mut self, pager: &mut PagerAccess) {
        match pager.state {
            PagerState::Open => {}
            PagerState::Reader if pager.locking_mode == LockingMode::Normal => {
                let _ = self.end_transaction(pager, false, false);
            }
            PagerState::Reader => {}
            PagerState::Error
                if pager.journal_mode == JournalMode::Memory && pager.journal.is_some() =>
            {
                let saved = pager.error.take();
                let lock = pager.lock.replace(LockLevel::Exclusive);
                pager.state = PagerState::Open;
                let _ = self.playback(pager, true);
                pager.error = saved;
                pager.lock = lock;
            }
            PagerState::Error => {}
            _ => {
                begin_benign_malloc();
                let _ = pager.rollback(self);
                end_benign_malloc();
            }
        }
        self.unlock(pager);
    }

    fn stress(&mut self, pager: &mut PagerAccess, pgno: Pgno) -> DbResult<()> {
        if pager.error.is_some() || pager.spill_flags & (SPILL_OFF | SPILL_ROLLBACK) != 0 {
            return Ok(());
        }
        let Some(flags) = pager.cache.with_dirty_page(pgno, |hdr, _| hdr.flags) else {
            return Ok(());
        };
        let needs_sync = flags & PGHDR_NEED_SYNC != 0;
        if needs_sync && pager.spill_flags != 0 {
            return Ok(());
        }
        pager.spills = pager.spills.wrapping_add(1);
        let result = if pager.wal.is_some() {
            let page = cached_page(&pager.cache, pgno)?
                .ok_or_else(|| misuse("spill page is not cached"))?;
            pager
                .subjournal_page_if_required(&page)
                .and_then(|()| wal_frames(pager, &[pgno], false))
        } else {
            let sync = if needs_sync || pager.state == PagerState::WriterCacheModified {
                self.sync_rollback_journal(pager, true)
            } else {
                Ok(())
            };
            sync.and_then(|()| write_database_pages(pager, &[pgno]))
        };
        if result.is_ok() {
            pager.cache.clean_page(pgno);
        }
        pager.pager_error(result)
    }

    fn refresh_mmap_limit(&mut self, pager: &mut PagerAccess) {
        let Some(file) = &pager.file else { return };
        match lock_database_file(file) {
            Ok(mut file)
                if file
                    .io_methods()
                    .is_some_and(|methods| methods.version >= 3) =>
            {
                // Fetch borrows never escape the VFS; the cache pin owns a snapshot.
                pager.mmap_enabled = self.mmap_limit > 0;
                let mut limit = self.mmap_limit;
                file.file_control_hint(FileControl::MmapSize(&mut limit));
            }
            Ok(_) => {}
            Err(error) => diagnostic(Err(error)),
        }
    }
}

impl PagerCommitOps for JournalOps {
    fn write_wal_frames(&mut self, pager: &mut PagerAccess, pages: &[Pgno]) -> DbResult<()> {
        wal_frames(pager, pages, true)
    }

    fn write_super_journal(
        &mut self,
        pager: &mut PagerAccess,
        name: Option<&FileName>,
    ) -> DbResult<()> {
        pager.write_super_journal(name)
    }

    fn sync_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()> {
        self.sync_rollback_journal(pager, false)
    }

    fn write_dirty_pages(&mut self, pager: &mut PagerAccess, pages: &[Pgno]) -> DbResult<()> {
        write_database_pages(pager, pages)
    }

    fn truncate_database(&mut self, pager: &mut PagerAccess, pages: Pgno) -> DbResult<()> {
        truncate_database(pager, pages)
    }

    fn end_transaction(
        &mut self,
        pager: &mut PagerAccess,
        has_super: bool,
        commit: bool,
    ) -> DbResult<()> {
        pager.end_transaction(has_super, commit, truncate_database)
    }

    fn playback_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()> {
        self.playback(pager, false)
    }

    fn playback_savepoint(
        &mut self,
        pager: &mut PagerAccess,
        index: Option<usize>,
    ) -> DbResult<()> {
        self.rollback_savepoint(pager, index)
    }
}

impl Pager for JournalPager {
    fn open(
        vfs: Arc<dyn Vfs>,
        filename: Option<&FileName>,
        extra_size: usize,
        flags: u8,
        vfs_flags: OpenFlags,
        reinitialize: PageReinitializer,
    ) -> DbResult<Self> {
        Ok(Self {
            access: PagerAccess::open(vfs, filename, extra_size, flags, vfs_flags, reinitialize)?,
            journal: JournalOps::default(),
        })
    }

    fn close(mut self: Box<Self>, policy: ClosePolicy, interrupt: &InterruptFlag) -> DbResult<()> {
        let pager = &mut self.access;
        // The SQLITE_TEST simulated-I/O toggles are not part of this profile.
        begin_benign_malloc();
        pager.locking_mode = LockingMode::Normal;
        if let Some(wal) = pager.wal.take() {
            let policy =
                if policy == ClosePolicy::Checkpoint && pager.verify_database_unmoved().is_ok() {
                    ClosePolicy::Checkpoint
                } else {
                    ClosePolicy::NoCheckpoint
                };
            let width = pager.page_size.get() as usize;
            let mode = policy.wal_mode(&mut pager.scratch[..width], || Ok(()));
            let _ = wal.close(interrupt, checkpoint_sync_flags(pager.wal_sync_flags), mode);
        }
        pager.reset_cache_and_pins();
        if pager.memory {
            self.journal.unlock(pager);
        } else {
            if pager.journal.is_some() {
                // Leave a hot journal on sync failure for the next opener to recover.
                let sync = sync_hot_journal(pager);
                let _ = pager.pager_error(sync);
            }
            self.journal.unlock_and_rollback(pager);
        }
        pager.journal = None;
        pager.file = None;
        end_benign_malloc();
        Ok(())
    }

    fn read_file_header(&mut self, output: &mut [u8]) -> DbResult<()> {
        output.fill(0);
        if self.access.file.is_some() {
            match self.access.db()?.read(0, output) {
                Err(error) if error.code == IOERR_SHORT_READ => {}
                result => result?,
            }
        }
        Ok(())
    }

    fn set_busy_handler(&mut self, mut busy: VfsBusyHandler) {
        let forward = busy.clone();
        self.access.busy = BusyHandler::new(Some(Box::new(move |_| forward.invoke())));
        if let Some(file) = &self.access.file {
            match lock_database_file(file) {
                Ok(mut file) => file.file_control_hint(FileControl::Custom {
                    opcode: FCNTL_BUSYHANDLER,
                    argument: &mut busy,
                }),
                Err(error) => diagnostic(Err(error)),
            }
        }
    }

    fn reset_busy_handler(&mut self) {
        self.access.busy.reset();
    }

    fn set_page_size(&mut self, page_size: u32, reserve: Option<u8>) -> DbResult<u32> {
        self.journal
            .set_page_size(&mut self.access, page_size, reserve)
    }

    fn max_page_count(&mut self, limit: Option<Pgno>) -> Pgno {
        if let Some(limit) = limit.filter(|&value| value > 0) {
            self.access.max_page = limit;
        }
        self.access.max_page
    }

    fn set_cache_size(&mut self, pages_or_kib: i32) {
        self.access.cache.set_cache_size(pages_or_kib);
    }

    fn set_spill_size(&mut self, pages_or_kib: i32) -> usize {
        self.access.cache.set_spill_size(pages_or_kib)
    }

    fn set_mmap_limit(&mut self, bytes: i64) {
        self.journal.mmap_limit = bytes;
        self.journal.refresh_mmap_limit(&mut self.access);
    }

    fn shrink(&mut self) {
        self.access.cache.shrink();
    }

    fn set_flags(&mut self, flags: u8) {
        let pager = &mut self.access;
        let level = flags & PAGER_SYNCHRONOUS_MASK;
        pager.no_sync = pager.temporary || level == PAGER_SYNCHRONOUS_OFF;
        pager.full_sync = !pager.no_sync && level >= PAGER_SYNCHRONOUS_FULL;
        pager.extra_sync = !pager.no_sync && level == PAGER_SYNCHRONOUS_EXTRA;
        pager.sync_flags = if pager.no_sync {
            SyncFlags::from_bits(0)
        } else if flags & PAGER_FULLFSYNC != 0 {
            SyncFlags::FULL
        } else {
            SyncFlags::NORMAL
        };
        let sync = pager.sync_flags.bits() as u8;
        pager.wal_sync_flags = (sync << 2) | if pager.full_sync { sync } else { 0 };
        if !pager.no_sync && flags & PAGER_CKPT_FULLFSYNC != 0 {
            pager.wal_sync_flags |= (SyncFlags::FULL.bits() as u8) << 2;
        }
        if flags & PAGER_CACHESPILL != 0 {
            pager.spill_flags &= !SPILL_OFF;
        } else {
            pager.spill_flags |= SPILL_OFF;
        }
    }

    fn locking_mode(&mut self, mode: Option<LockingMode>) -> LockingMode {
        self.access.locking_mode(mode)
    }

    fn set_journal_mode(&mut self, mode: JournalMode) -> JournalMode {
        self.access.set_journal_mode(mode, &mut self.journal)
    }

    fn journal_mode(&self) -> JournalMode {
        self.access.journal_mode()
    }

    fn can_change_journal_mode(&self) -> bool {
        self.access.can_change_journal_mode()
    }

    fn journal_size_limit(&mut self, limit: Option<i64>) -> i64 {
        self.access.journal_size_limit(limit)
    }

    fn backups(&mut self) -> &mut Vec<Box<dyn BackupObserver + Send>> {
        self.access.backups()
    }

    fn flush(&mut self) -> DbResult<()> {
        self.journal.flush(&mut self.access)
    }

    fn get(&mut self, pgno: Pgno, flags: u8) -> DbResult<DbPage> {
        self.access.get(pgno, flags, &mut self.journal)
    }

    fn lookup(&mut self, pgno: Pgno) -> Option<DbPage> {
        self.access.lookup(pgno)
    }

    #[cfg(test)]
    fn reference(&mut self, page: &DbPage) -> DbPage {
        page.clone()
    }

    fn unref(&mut self, page: Option<DbPage>) {
        self.access.unref(page);
    }

    fn unref_not_null(&mut self, page: DbPage) {
        self.access.unref_not_null(page);
    }

    fn unref_page_one(&mut self, page: &mut Option<DbPage>) -> DbResult<()> {
        self.access.unref_page_one(page, &mut self.journal)
    }

    fn write(&mut self, page: &DbPage) -> DbResult<()> {
        self.access.write(page, &mut self.journal)
    }

    fn dont_write(&mut self, page: &DbPage) -> DbResult<()> {
        self.access.dont_write(page)
    }

    fn move_page(&mut self, page: &DbPage, new_page: Pgno, is_commit: bool) -> DbResult<()> {
        self.access
            .move_page(page, new_page, is_commit, &mut self.journal)
    }

    fn page_refcount(&self, page: &DbPage) -> u64 {
        self.access.page_refcount(page)
    }

    fn with_page_data(&self, page: &DbPage, read: &mut dyn FnMut(&[u8])) -> DbResult<()> {
        self.access.with_page_data(page, read)
    }

    fn with_page_extra(&self, page: &DbPage, read: &mut dyn FnMut(&[u8])) -> DbResult<()> {
        self.access.with_page_extra(page, read)
    }

    fn page_count(&self) -> Pgno {
        debug_assert!(!matches!(
            self.access.state,
            PagerState::Open | PagerState::WriterFinished
        ));
        self.access.size
    }

    fn begin(&mut self, exclusive: bool, journal_in_memory: bool) -> DbResult<()> {
        self.access.begin(exclusive, journal_in_memory)
    }

    fn commit_phase_one(
        &mut self,
        super_journal: Option<&FileName>,
        no_sync: bool,
    ) -> DbResult<()> {
        self.access
            .commit_phase_one(super_journal, no_sync, &mut self.journal)
    }

    fn exclusive_lock(&mut self) -> DbResult<()> {
        self.access.exclusive_lock()
    }

    fn sync(&mut self, super_journal: Option<&FileName>) -> DbResult<()> {
        self.access.sync(super_journal)
    }

    fn commit_phase_two(&mut self) -> DbResult<()> {
        self.access.commit_phase_two(&mut self.journal)
    }

    fn rollback(&mut self) -> DbResult<()> {
        self.access.rollback(&mut self.journal)
    }

    fn open_savepoints(&mut self, count: usize) -> DbResult<()> {
        self.access.open_savepoints(count)?;
        #[cfg(debug_assertions)]
        if let Ok(dirty) = self.access.cache.dirty_list() {
            debug_assert!(dirty.into_iter().all(|pgno| pgno <= self.access.size
                || self
                    .access
                    .savepoints
                    .iter()
                    .all(|point| { pgno > point.original_size || point.in_savepoint.test(pgno) })));
        }
        Ok(())
    }

    fn savepoint(&mut self, op: SavepointOp, index: i32) -> DbResult<()> {
        self.access.savepoint(op, index, &mut self.journal)
    }

    fn shared_lock(&mut self) -> DbResult<()> {
        self.access.shared_lock(&mut self.journal)
    }

    fn checkpoint(
        &mut self,
        mode: CheckpointMode,
        interrupt: &InterruptFlag,
    ) -> DbResult<CheckpointOutcome> {
        self.access.checkpoint(mode, interrupt, &mut self.journal)
    }

    fn wal_supported(&self) -> bool {
        self.access.wal_supported()
    }

    fn wal_callback(&mut self) -> u32 {
        self.access.wal_callback()
    }

    fn open_wal(&mut self) -> DbResult<bool> {
        self.access.open_wal_with_mapping(&mut self.journal)
    }

    fn close_wal(&mut self, interrupt: &InterruptFlag) -> DbResult<()> {
        self.access.close_wal(interrupt, &mut self.journal)
    }

    fn direct_read_ok(&mut self, page: Pgno) -> DbResult<bool> {
        self.access.direct_read_ok(page)
    }

    fn is_readonly(&self) -> bool {
        self.access.is_readonly()
    }

    fn data_version(&self) -> u32 {
        self.access.data_version()
    }

    fn memory_used(&self) -> i32 {
        self.access.memory_used()
    }

    fn cache_stat(&mut self, event: PagerEvent, reset: bool) -> u32 {
        self.access.cache_stat(event, reset)
    }

    fn filename(&self, null_if_memdb: bool) -> Option<&FileName> {
        self.access.filename(null_if_memdb)
    }

    fn filename_handle(&self) -> Option<Arc<PagerFilenames>> {
        Some(Arc::clone(&self.access.filenames))
    }

    fn file_access(&self) -> Option<PagerFileAccess<'_>> {
        let pager = &self.access;
        Some(PagerFileAccess {
            vfs: &pager.vfs,
            database_file: pager.file.as_ref(),
            database_id: pager.database_id,
            journal_id: if pager.wal.is_some() {
                JournalFileIdentity::Wal(pager.wal_id.expect("open WAL file identity"))
            } else {
                JournalFileIdentity::Rollback {
                    id: pager.rollback_id,
                    open: pager.journal.is_some(),
                }
            },
        })
    }

    fn journal_io(&mut self, id: PagerFileIdentity) -> Option<PagerIo<'_>> {
        if self.access.wal_id == Some(id) {
            return self.access.wal.as_mut().map(|wal| PagerIo::Disk(wal.file()));
        }
        if self.access.rollback_id != id {
            return None;
        }
        self.access.journal.as_mut().map(|journal| match journal {
            MainJournal::New(file) => file.pager_io(),
            MainJournal::Recovered(file) => PagerIo::Disk(file),
        })
    }

    fn file(&self) -> Option<&Mutex<OsFile>> {
        self.access.file()
    }

    #[cfg(test)]
    fn journal_name(&self) -> Option<&FileName> {
        self.access.journal_name()
    }

    fn temp_space(&mut self) -> &mut [u8] {
        &mut self.access.scratch[..self.access.page_size.get() as usize]
    }

    fn is_memdb(&self) -> bool {
        self.access.is_memdb()
    }

    fn clear_cache(&mut self) -> DbResult<()> {
        self.access.clear_cache()
    }

    fn truncate_image(&mut self, pages: Pgno) {
        self.access.size = pages;
    }

    fn lock_page(&self) -> Pgno {
        super_journal_page(self.access.page_size)
    }
}

impl JournalOps {
    fn sync_rollback_journal(&mut self, pager: &mut PagerAccess, new_header: bool) -> DbResult<()> {
        pager.exclusive_lock()?;
        if !pager.no_sync {
            if pager.journal.is_some() && pager.journal_mode != JournalMode::Memory {
                let characteristics = pager.db()?.device_characteristics();
                let append_safe = characteristics & IOCAP_SAFE_APPEND != 0;
                let sequential = characteristics & IOCAP_SEQUENTIAL != 0;
                let full = pager.full_sync;
                let sync = pager.sync_flags;
                let header = pager.journal_header;
                let records = pager.journal_records;
                let next = header_offset(pager)
                    .ok_or_else(|| DbError::new(IOERR_WRITE, "journal header offset overflows"))?;
                let journal = main_journal(pager)?;
                if !append_safe {
                    let mut magic = [0; 8];
                    match journal.read(next, &mut magic) {
                        Ok(()) if magic == MAGIC => journal.write(next, &[0])?,
                        Err(error) if error.code == IOERR_SHORT_READ => {}
                        result => result?,
                    }
                    if full && !sequential {
                        journal.sync(sync)?;
                    }
                    let mut marker = [0; 12];
                    marker[..8].copy_from_slice(&MAGIC);
                    marker[8..].copy_from_slice(&records.to_be_bytes());
                    journal.write(header, &marker)?;
                }
                if !sequential {
                    let flags = if sync == SyncFlags::FULL {
                        sync | SyncFlags::DATA_ONLY
                    } else {
                        sync
                    };
                    journal.sync(flags)?;
                }
                pager.journal_header = pager.journal_offset;
                if new_header && !append_safe {
                    pager.journal_records = 0;
                    pager.write_journal_header()?;
                }
            } else {
                pager.journal_header = pager.journal_offset;
            }
        }
        pager.cache.clear_sync_flags();
        pager.state = PagerState::WriterDbModified;
        Ok(())
    }

    fn flush(&mut self, pager: &mut PagerAccess) -> DbResult<()> {
        if let Some(error) = &pager.error {
            return Err(error.clone());
        }
        if !pager.memory {
            for number in pager.cache.dirty_list()? {
                if pager
                    .cache
                    .with_dirty_page(number, |hdr, _| hdr.references == 0)
                    == Some(true)
                {
                    self.stress(pager, number)?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pager::access::MainJournal;
    use crate::pager::PAGER_SYNCHRONOUS_NORMAL;
    use crate::pcache::PGHDR_MMAP;
    use std::ffi::OsStr;
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::path::PathBuf;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    use vfs::os::IOERR_READ;
    use vfs::os_unix::part_01::{unix_set_system_call, UnixSyscall};
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    const PAGE: usize = 512;

    fn isolated(case: &str) -> bool {
        // PagerAccess uses the process-wide cache; other storage tests replace it.
        let (_, module) = module_path!().split_once("::").unwrap();
        let name = format!("{module}::{case}");
        let worker = "SQLITE_PAGER_JOURNAL_TEST";
        if std::env::var_os(worker).as_deref() == Some(OsStr::new(&name)) {
            return true;
        }
        let result = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &name])
            .env(worker, &name)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.status.success() && stdout.contains("1 passed"),
            "{stdout}\n{}",
            String::from_utf8_lossy(&result.stderr)
        );
        false
    }

    struct TestDir(PathBuf);

    impl TestDir {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            loop {
                let path = std::env::temp_dir().join(format!(
                    "sqlite-pager-journal-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed)
                ));
                match fs::create_dir(&path) {
                    Ok(()) => return Self(path.canonicalize().unwrap()),
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                    Err(error) => panic!("create pager test directory: {error}"),
                }
            }
        }

        fn open(&self) -> JournalPager {
            self.open_with_locking(LockingStyle::DotFile)
        }

        fn open_with_locking(&self, locking: LockingStyle) -> JournalPager {
            let name = file_name(self.0.join("db").as_os_str().as_bytes()).unwrap();
            JournalPager::open(
                Arc::new(UnixVfs::new(b"journal-test", locking)),
                Some(&name),
                16,
                0,
                OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
                Box::new(|_| {}),
            )
            .unwrap()
        }

        fn seed(&self) {
            fs::write(
                self.0.join("db"),
                [[0x11; PAGE], [0x22; PAGE], [0x33; PAGE]].concat(),
            )
            .unwrap();
        }

        fn disk_byte(&self, page: usize) -> u8 {
            fs::read(self.0.join("db")).unwrap()[(page - 1) * PAGE]
        }
    }

    impl Drop for TestDir {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn hot_journal(records: u32, original_size: Pgno) -> Vec<u8> {
        let mut bytes = vec![0; PAGE];
        bytes[..8].copy_from_slice(&MAGIC);
        for (slot, word) in bytes[8..28].as_chunks_mut::<4>().0.iter_mut().zip([
            records,
            u32::MAX - 4,
            original_size,
            PAGE as u32,
            PAGE as u32,
        ]) {
            slot.copy_from_slice(&word.to_be_bytes());
        }
        bytes
    }

    fn append_record(bytes: &mut Vec<u8>, page: Pgno, data: [u8; PAGE], valid: bool) {
        // A 512-byte page samples only offsets 312 and 112, with u32 wraparound.
        let checksum = (u32::MAX - 4)
            .wrapping_add(u32::from(data[312]))
            .wrapping_add(u32::from(data[112]))
            ^ u32::from(!valid);
        bytes.extend_from_slice(&page.to_be_bytes());
        bytes.extend_from_slice(&data);
        bytes.extend_from_slice(&checksum.to_be_bytes());
    }

    fn assert_revoked(page: &DbPage) {
        assert_eq!(page.try_header().unwrap_err().code, ResultCode::MISUSE);
        assert!(catch_unwind(AssertUnwindSafe(|| page.with_bytes(|data, _| data[0]))).is_err());
        assert!(catch_unwind(AssertUnwindSafe(|| {
            page.with_bytes_mut(|data, _| data[0] = 0xff);
        }))
        .is_err());
    }

    #[test]
    fn hot_recovery_resizes_restores_reserve_and_stops_at_bad_checksum() {
        if !isolated("hot_recovery_resizes_restores_reserve_and_stops_at_bad_checksum") {
            return;
        }
        let dir = TestDir::new();
        dir.seed();
        let mut pager = dir.open();
        let mut journal = hot_journal(3, 2);
        let mut page_one = [4; PAGE];
        page_one[20] = 17;
        append_record(&mut journal, 1, page_one, true);
        append_record(&mut journal, 2, [5; PAGE], false);
        append_record(&mut journal, 2, [6; PAGE], true);
        journal.resize(journal.len().max(pager.access.sector_size as usize), 0);
        fs::write(dir.0.join("db-journal"), journal).unwrap();

        let local_size = pager.access.page_size;
        pager.shared_lock().unwrap();
        assert_eq!(pager.access.page_size, local_size);
        assert_eq!(pager.reserved_bytes(), 17);
        assert_eq!(dir.disk_byte(1), 4);
        assert_eq!(dir.disk_byte(2), 0x22);
        assert_eq!(
            fs::metadata(dir.0.join("db")).unwrap().len(),
            2 * PAGE as u64
        );
        assert!(!dir.0.join("db-journal").exists());
    }

    #[test]
    fn recovered_child_journals_delete_super_journal_only_after_last_child() {
        if !isolated("recovered_child_journals_delete_super_journal_only_after_last_child") {
            return;
        }
        let dir = TestDir::new();
        dir.seed();
        let super_path = dir.0.join("db-mj000000900");
        let super_name = file_name(super_path.as_os_str().as_bytes()).unwrap();
        let child = dir.0.join("db-journal");
        let other = dir.0.join("peer-journal");
        let mut children = child.as_os_str().as_bytes().to_vec();
        children.push(0);
        children.extend_from_slice(other.as_os_str().as_bytes());
        children.push(0);
        fs::write(&super_path, children).unwrap();

        let mut pager = dir.open();
        pager.set_page_size(PAGE as u32, None).unwrap();
        pager.shared_lock().unwrap();
        let page = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        pager.write(&page).unwrap();
        page.with_bytes_mut(|bytes, _| bytes[0] = 9);
        pager.commit_phase_one(Some(&super_name), false).unwrap();
        fs::copy(&child, &other).unwrap();
        pager.rollback().unwrap();
        assert_eq!(dir.disk_byte(1), 0x11);
        assert!(super_path.exists());
        assert!(!child.exists());
        fs::remove_file(other).unwrap();

        pager.begin(false, false).unwrap();
        pager.write(&page).unwrap();
        page.with_bytes_mut(|bytes, _| bytes[0] = 8);
        pager.commit_phase_one(Some(&super_name), false).unwrap();
        pager.rollback().unwrap();
        assert_eq!(dir.disk_byte(1), 0x11);
        assert!(!super_path.exists());
        pager.unref_page_one(&mut Some(page)).unwrap();
    }

    #[test]
    fn savepoint_replays_main_and_statement_journals_across_a_spill_header() {
        if !isolated("savepoint_replays_main_and_statement_journals_across_a_spill_header") {
            return;
        }
        let dir = TestDir::new();
        dir.seed();
        let mut pager = dir.open();
        pager.set_flags(PAGER_SYNCHRONOUS_FULL | PAGER_CACHESPILL);
        pager.set_page_size(PAGE as u32, None).unwrap();
        pager.access.sector_size = PAGE as u32;
        pager.shared_lock().unwrap();
        let root = pager.get(1, 0).unwrap();
        pager.begin(false, true).unwrap();
        let second = pager.get(2, 0).unwrap();
        pager.write(&second).unwrap();
        second.with_bytes_mut(|bytes, _| bytes[0] = 0xa2);
        pager.open_savepoints(1).unwrap();
        pager.write(&second).unwrap();
        second.with_bytes_mut(|bytes, _| bytes[0] = 0xb2);

        pager.flush().unwrap();
        assert_eq!(dir.disk_byte(2), 0x22, "pinned pages must not spill");
        pager.unref_not_null(second);
        pager.set_flags(PAGER_SYNCHRONOUS_FULL);
        pager.flush().unwrap();
        assert_eq!(dir.disk_byte(2), 0x22, "spill can be disabled");
        pager.set_flags(PAGER_SYNCHRONOUS_FULL | PAGER_CACHESPILL);
        pager.flush().unwrap();
        assert_eq!(dir.disk_byte(2), 0xb2);

        let third = pager.get(3, 0).unwrap();
        pager.write(&third).unwrap();
        third.with_bytes_mut(|bytes, _| bytes[0] = 0xb3);
        pager.savepoint(SavepointOp::Rollback, 0).unwrap();
        assert_eq!(third.with_bytes(|bytes, _| bytes[0]), 0x33);
        assert_eq!(dir.disk_byte(2), 0xa2);
        pager.unref_not_null(third);
        pager.rollback().unwrap();
        assert_eq!(dir.disk_byte(2), 0x22);
        assert_eq!(dir.disk_byte(3), 0x33);
        pager.unref_page_one(&mut Some(root)).unwrap();
    }

    #[test]
    fn malformed_savepoint_journal_preserves_done_and_io_errors() {
        if !isolated("malformed_savepoint_journal_preserves_done_and_io_errors") {
            return;
        }
        for (index, damage, expected) in [
            (-1, "header", ResultCode::DONE),
            (0, "main-record", ResultCode::DONE),
            (0, "subrecord", ResultCode::DONE),
            (-1, "truncated", IOERR_SHORT_READ),
        ] {
            let dir = TestDir::new();
            dir.seed();
            let mut pager = dir.open();
            pager.set_page_size(PAGE as u32, None).unwrap();
            pager.access.sector_size = PAGE as u32;
            pager.shared_lock().unwrap();
            let root = pager.get(1, 0).unwrap();
            pager.begin(false, true).unwrap();
            if damage == "subrecord" {
                pager.write(&root).unwrap();
            }
            pager.open_savepoints(1).unwrap();
            pager.write(&root).unwrap();
            root.with_bytes_mut(|bytes, _| bytes[0] = 0xa1);
            let access = &mut pager.access;
            match damage {
                "header" => main_journal(access)
                    .unwrap()
                    .write(24, &513_u32.to_be_bytes()),
                "main-record" => main_journal(access).unwrap().write(PAGE as u64, &[0; 4]),
                "subrecord" => access
                    .subjournal
                    .as_mut()
                    .unwrap()
                    .write(0, &super_journal_page(access.page_size).to_be_bytes()),
                "truncated" => {
                    let end = PAGE as u64 + 4;
                    let journal = main_journal(access).unwrap();
                    journal.write(8, &u32::MAX.to_be_bytes()).unwrap();
                    journal.truncate(end).unwrap();
                    access.journal_offset = end;
                    Ok(())
                }
                _ => unreachable!(),
            }
            .unwrap();
            assert_eq!(
                pager
                    .savepoint(SavepointOp::Rollback, index)
                    .unwrap_err()
                    .code,
                expected,
                "{damage}"
            );
        }
    }

    #[test]
    fn wal_rollback_reloads_referenced_frames_and_restarts_backup() {
        if !isolated("wal_rollback_reloads_referenced_frames_and_restarts_backup") {
            return;
        }
        struct Backup(Arc<Mutex<Vec<(Pgno, u8)>>>);
        impl BackupObserver for Backup {
            fn restart(&mut self) {
                self.0.lock().unwrap().push((0, 0));
            }
            fn update(&mut self, page: Pgno, data: &[u8]) -> DbResult<()> {
                self.0.lock().unwrap().push((page, data[0]));
                Ok(())
            }
        }

        let dir = TestDir::new();
        dir.seed();
        let mut pager = dir.open();
        pager.set_page_size(PAGE as u32, None).unwrap();
        pager.access.sector_size = PAGE as u32;
        pager.locking_mode(Some(LockingMode::Exclusive));
        pager.shared_lock().unwrap();
        assert!(!pager.open_wal().unwrap());
        pager.shared_lock().unwrap();
        let root = pager.get(1, 0).unwrap();
        let backup = Arc::new(Mutex::new(Vec::new()));
        pager.backups().push(Box::new(Backup(Arc::clone(&backup))));
        pager.begin(false, false).unwrap();
        let second = pager.get(2, 0).unwrap();
        pager.write(&second).unwrap();
        second.with_bytes_mut(|bytes, _| bytes[0] = 0xa2);
        pager.unref_not_null(second);
        pager.flush().unwrap();
        assert_eq!(backup.lock().unwrap().as_slice(), &[(2, 0xa2)]);
        assert_eq!(dir.disk_byte(2), 0x22, "a spill writes only to WAL");

        let second = pager.get(2, 0).unwrap();
        let third = pager.get(3, 0).unwrap();
        pager.write(&third).unwrap();
        third.with_bytes_mut(|bytes, _| bytes[0] = 0xa3);
        pager.rollback().unwrap();
        assert_eq!(second.with_bytes(|bytes, _| bytes[0]), 0x22);
        assert_eq!(third.with_bytes(|bytes, _| bytes[0]), 0x33);
        assert_eq!(
            backup.lock().unwrap().as_slice(),
            &[(2, 0xa2), (0, 0), (0, 0)]
        );
        pager.unref_not_null(second);
        pager.unref_not_null(third);
        pager.unref_page_one(&mut Some(root)).unwrap();
        Box::new(pager)
            .close(ClosePolicy::NoCheckpoint, &InterruptFlag::default())
            .unwrap();
    }

    #[test]
    fn wal_undo_reloads_dirty_pages_even_if_reinitializing_a_page_reorders_the_cache() {
        if !isolated("wal_undo_reloads_dirty_pages_even_if_reinitializing_a_page_reorders_the_cache")
        {
            return;
        }
        let dir = TestDir::new();
        fs::write(
            dir.0.join("db"),
            [[0x11; PAGE], [0x22; PAGE], [0x33; PAGE], [0x44; PAGE]].concat(),
        )
        .unwrap();
        let mut pager = dir.open();
        pager.set_page_size(PAGE as u32, None).unwrap();
        pager.locking_mode(Some(LockingMode::Exclusive));
        pager.shared_lock().unwrap();
        assert!(!pager.open_wal().unwrap());
        pager.shared_lock().unwrap();
        let root = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        let [second, third, fourth] = [2, 3, 4].map(|pgno| {
            let page = pager.get(pgno, 0).unwrap();
            pager.write(&page).unwrap();
            page.with_bytes_mut(|bytes, _| bytes[0] = 0xff);
            page
        });
        let mut second = Some(second);
        pager.access.reinitialize = Box::new(move |page| {
            if page.page_number() == 4 {
                drop(second.take());
            }
        });

        pager.savepoint(SavepointOp::Rollback, -1).unwrap();
        let second = pager.get(2, 0).unwrap();
        assert_eq!(second.with_bytes(|bytes, _| bytes[0]), 0x22);
        assert_eq!(third.with_bytes(|bytes, _| bytes[0]), 0x33);
        assert_eq!(fourth.with_bytes(|bytes, _| bytes[0]), 0x44);
        pager.rollback().unwrap();
        for page in [second, third, fourth] {
            pager.unref_not_null(page);
        }
        pager.unref_page_one(&mut Some(root)).unwrap();
        Box::new(pager)
            .close(ClosePolicy::NoCheckpoint, &InterruptFlag::default())
            .unwrap();
    }

    #[test]
    fn transaction_savepoint_undo_needs_no_new_cache_headers() {
        if !isolated("transaction_savepoint_undo_needs_no_new_cache_headers") {
            return;
        }
        let dir = TestDir::new();
        dir.seed();
        let mut pager = dir.open();
        pager.set_page_size(PAGE as u32, None).unwrap();
        pager.locking_mode(Some(LockingMode::Exclusive));
        pager.shared_lock().unwrap();
        assert!(!pager.open_wal().unwrap());
        pager.shared_lock().unwrap();
        let root = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        let second = pager.get(2, 0).unwrap();
        pager.write(&second).unwrap();
        second.with_bytes_mut(|bytes, _| bytes[0] = 0xb2);
        pager.commit_phase_one(None, false).unwrap();
        pager.commit_phase_two().unwrap();
        pager.unref_not_null(second);
        assert_eq!(dir.disk_byte(2), 0x22);

        pager.begin(false, false).unwrap();
        for pgno in [2, 3] {
            let page = pager.get(pgno, 0).unwrap();
            pager.write(&page).unwrap();
            page.with_bytes_mut(|bytes, _| bytes[0] = 0xa0 + pgno as u8);
            pager.unref_not_null(page);
        }
        pager.flush().unwrap();
        let second = pager.get(2, 0).unwrap();
        assert_eq!(second.with_bytes(|bytes, _| bytes[0]), 0xa2);

        pager.access.cache.fail_header_allocation(true);
        assert!(matches!(
            pager.access.cache.fetch(3, false),
            Err(error) if error.code == ResultCode::NOMEM
        ));
        let result = pager.savepoint(SavepointOp::Rollback, -1);
        pager.access.cache.fail_header_allocation(false);
        result.unwrap();
        pager
            .with_page_data(&root, &mut |bytes| assert_eq!(bytes[0], 0x11))
            .unwrap();
        pager
            .with_page_data(&second, &mut |bytes| assert_eq!(bytes[0], 0xb2))
            .unwrap();
        assert!(pager.lookup(3).is_none());
        let third = pager.get(3, 0).unwrap();
        assert_eq!(third.with_bytes(|bytes, _| bytes[0]), 0x33);
        pager.write(&second).unwrap();
        second.with_bytes_mut(|bytes, _| bytes[0] = 0xc2);
        pager.rollback().unwrap();
        assert_eq!(second.with_bytes(|bytes, _| bytes[0]), 0xb2);
        pager.unref_not_null(third);
        pager.unref_not_null(second);
        pager.unref_page_one(&mut Some(root)).unwrap();
        Box::new(pager)
            .close(ClosePolicy::NoCheckpoint, &InterruptFlag::default())
            .unwrap();
    }

    #[test]
    fn failed_wal_reload_is_sticky_only_for_full_rollback() {
        if !isolated("failed_wal_reload_is_sticky_only_for_full_rollback") {
            return;
        }
        fn fail_database_read(_: &fs::File, _: &mut [u8], offset: u64) -> std::io::Result<usize> {
            assert_eq!(offset, PAGE as u64);
            Err(std::io::Error::other("failed to reload database page two"))
        }

        for full_rollback in [false, true] {
            let dir = TestDir::new();
            dir.seed();
            let mut pager = dir.open();
            pager.set_page_size(PAGE as u32, None).unwrap();
            pager.locking_mode(Some(LockingMode::Exclusive));
            pager.shared_lock().unwrap();
            assert!(!pager.open_wal().unwrap());
            pager.shared_lock().unwrap();
            let root = pager.get(1, 0).unwrap();
            pager.begin(false, false).unwrap();
            let second = pager.get(2, 0).unwrap();
            pager.write(&second).unwrap();
            second.with_bytes_mut(|bytes, _| bytes[0] = 0xa2);
            let second = if full_rollback {
                pager.unref_not_null(second);
                pager.flush().unwrap();
                pager.get(2, 0).unwrap()
            } else {
                second
            };

            unix_set_system_call(Some("pread"), Some(UnixSyscall::Pread(fail_database_read)))
                .unwrap();
            let result = if full_rollback {
                pager.rollback()
            } else {
                pager.savepoint(SavepointOp::Rollback, -1)
            };
            unix_set_system_call(Some("pread"), None).unwrap();
            let error = result.unwrap_err();
            assert_eq!(error.code, IOERR_READ);
            assert_eq!(pager.page_refcount(&root), 1);
            assert_eq!(pager.page_refcount(&second), 1);
            if full_rollback {
                assert_eq!(pager.access.state, PagerState::Error);
                for page in [&root, &second] {
                    assert_eq!(
                        pager
                            .with_page_data(page, &mut |_| panic!("failed rollback exposed bytes"))
                            .unwrap_err(),
                        error
                    );
                }
                assert_eq!(pager.get(2, 0).err(), Some(error));
            } else {
                assert!(pager.access.state.can_write());
                pager.open_savepoints(1).unwrap();
                pager.savepoint(SavepointOp::Rollback, -1).unwrap();
                assert!(pager.access.state.can_write());
                pager
                    .with_page_data(&second, &mut |bytes| assert_eq!(bytes[0], 0x22))
                    .unwrap();
                pager.rollback().unwrap();
            }
            pager.unref_not_null(second);
            pager.unref_page_one(&mut Some(root)).unwrap();
            pager.shared_lock().unwrap();
            let root = pager.get(1, 0).unwrap();
            let second = pager.get(2, 0).unwrap();
            assert_eq!(second.with_bytes(|bytes, _| bytes[0]), 0x22);
            pager.unref_not_null(second);
            pager.unref_page_one(&mut Some(root)).unwrap();
            Box::new(pager)
                .close(ClosePolicy::NoCheckpoint, &InterruptFlag::default())
                .unwrap();
        }
    }

    #[test]
    fn close_revokes_resident_and_fetch_backed_pins() {
        if !isolated("close_revokes_resident_and_fetch_backed_pins") {
            return;
        }
        let dir = TestDir::new();
        dir.seed();
        let mut pager = dir.open_with_locking(LockingStyle::None);
        pager.set_page_size(PAGE as u32, None).unwrap();
        pager.shared_lock().unwrap();
        let resident = pager.get(2, 0).unwrap();
        assert_eq!(resident.header().flags & PGHDR_MMAP, 0);
        pager.set_mmap_limit((3 * PAGE) as i64);
        let mapped = pager.get(2, 0).unwrap();
        assert_eq!(mapped.header().flags & PGHDR_MMAP, PGHDR_MMAP);
        pager
            .with_page_data(&mapped, &mut |bytes| assert_eq!(bytes[0], 0x22))
            .unwrap();
        pager
            .with_page_extra(&mapped, &mut |extra| assert_eq!(extra[0], 0))
            .unwrap();
        let other = dir.open();
        assert_eq!(
            other
                .with_page_data(&mapped, &mut |_| panic!("foreign snapshot exposed bytes"))
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        let mapped_clone = pager.reference(&mapped);
        assert_eq!(mapped.with_bytes(|bytes, _| bytes[0]), 0x22);

        Box::new(pager)
            .close(ClosePolicy::NoCheckpoint, &InterruptFlag::default())
            .unwrap();
        for page in [resident, mapped, mapped_clone] {
            assert_revoked(&page);
        }
    }

    #[test]
    fn short_header_read_zero_fills_and_live_pin_prevents_resize() {
        if !isolated("short_header_read_zero_fills_and_live_pin_prevents_resize") {
            return;
        }
        let dir = TestDir::new();
        fs::write(dir.0.join("db"), b"abc").unwrap();
        let mut pager = dir.open();
        let mut header = [9; 6];
        pager.read_file_header(&mut header).unwrap();
        assert_eq!(&header, b"abc\0\0\0");
        pager.set_page_size(PAGE as u32, None).unwrap();
        pager.shared_lock().unwrap();
        assert_eq!(pager.page_count(), 1);
        let page = pager.get(1, 0).unwrap();
        assert_eq!(pager.set_page_size(1024, Some(12)).unwrap(), PAGE as u32);
        assert_eq!(pager.reserved_bytes(), 12);
        assert_eq!(pager.temp_space().len(), PAGE);
        pager.unref_page_one(&mut Some(page)).unwrap();
        assert_eq!(pager.set_page_size(1024, None).unwrap(), 1024);
        assert_eq!(pager.reserved_bytes(), 12);
    }

    #[test]
    fn journal_sync_error_does_not_spill_and_survives_until_last_unpin() {
        if !isolated("journal_sync_error_does_not_spill_and_survives_until_last_unpin") {
            return;
        }
        let dir = TestDir::new();
        dir.seed();
        let mut pager = dir.open();
        pager.set_flags(PAGER_SYNCHRONOUS_NORMAL | PAGER_CACHESPILL);
        pager.set_page_size(PAGE as u32, None).unwrap();
        pager.shared_lock().unwrap();
        let root = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        let page = pager.get(2, 0).unwrap();
        pager.write(&page).unwrap();
        page.with_bytes_mut(|bytes, _| bytes[0] = 0xa2);
        pager.unref_not_null(page);
        let (readonly, _) = os_open(
            pager.access.vfs.as_ref(),
            pager.journal_name(),
            OpenFlags::MAIN_JOURNAL | OpenFlags::READ_ONLY,
        )
        .unwrap();
        pager.access.journal = Some(MainJournal::Recovered(readonly));

        let error = pager.flush().unwrap_err().code;
        assert_eq!(error, IOERR_WRITE);
        assert_eq!(pager.flush().unwrap_err().code, error);
        assert_eq!(pager.access.state, PagerState::Error);
        assert_eq!(dir.disk_byte(2), 0x22);
        pager.unref_page_one(&mut Some(root)).unwrap();
        assert_eq!(pager.access.state, PagerState::Open);
        assert!(pager.access.error.is_none());
    }

    #[test]
    fn error_cleanup_uses_the_memory_journal_before_discarding_it() {
        if !isolated("error_cleanup_uses_the_memory_journal_before_discarding_it") {
            return;
        }
        let dir = TestDir::new();
        dir.seed();
        let mut pager = dir.open();
        pager.set_page_size(PAGE as u32, None).unwrap();
        assert_eq!(
            pager.set_journal_mode(JournalMode::Memory),
            JournalMode::Memory
        );
        pager.shared_lock().unwrap();
        let root = pager.get(1, 0).unwrap();
        pager.begin(false, false).unwrap();
        let page = pager.get(2, 0).unwrap();
        pager.write(&page).unwrap();
        page.with_bytes_mut(|bytes, _| bytes[0] = 0xa2);
        pager.unref_not_null(page);
        pager.flush().unwrap();
        assert_eq!(dir.disk_byte(2), 0xa2);

        let failure = Err(DbError::new(IOERR_WRITE, "write failed after a spill"));
        assert_eq!(
            pager.access.pager_error(failure).unwrap_err().code,
            IOERR_WRITE
        );
        pager.unref_page_one(&mut Some(root)).unwrap();
        assert_eq!(dir.disk_byte(2), 0x22);
        assert_eq!(pager.access.state, PagerState::Open);
        assert!(pager.access.journal.is_none());
    }
}
