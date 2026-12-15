//! Pager transaction completion, savepoints, page relocation, and WAL control.

use crate::bitvec::Bitvec;
use crate::btreeint::SQLITE_FILE_HEADER;
#[cfg(test)]
use crate::pager::access::MainJournal;
use crate::pager::access::{PagerAccess, PagerAccessOps, PagerSavepoint, PagerState};
use crate::pager::{lock_database_file, super_journal_page, DbPage, JournalMode, LockingMode, Pgno};
#[cfg(test)]
use crate::pcache::PGHDR_CLEAN;
use crate::pcache::{header_size, PGHDR_DIRTY, PGHDR_NEED_SYNC};
use crate::wal::{checkpoint_sync_flags, WalCloseMode};
use core::sqliteint::{
    BackupObserver, Bitvec as _, CheckpointMode, CheckpointOutcome, DbError, DbResult, FileName,
    InterruptFlag, ResultCode, SavepointOp,
};
use core::sqlitelimit::SQLITE_MAX_PAGE_SIZE;
#[cfg(test)]
use core::status::PagerEvent;
use core::util::fault_sim;
use std::ffi::OsStr;
use std::num::NonZeroU32;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock};
use vfs::os::{os_access, os_delete, Access, LockLevel, OsFile, Vfs, IOERR_SHORT_READ};

/// Journal and cache I/O owned by the earlier pager ranges. The completion
/// code determines the call order; these operations run with the pager's
/// transaction locks held and without a cache data guard.
pub(super) trait PagerCommitOps: PagerAccessOps {
    /// Append the sorted page list and commit at `pager.size`.
    fn write_wal_frames(&mut self, pager: &mut PagerAccess, pages: &[Pgno]) -> DbResult<()>;
    fn write_super_journal(
        &mut self,
        pager: &mut PagerAccess,
        name: Option<&FileName>,
    ) -> DbResult<()>;
    fn sync_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()>;
    fn write_dirty_pages(&mut self, pager: &mut PagerAccess, pages: &[Pgno]) -> DbResult<()>;
    fn truncate_database(&mut self, pager: &mut PagerAccess, pages: Pgno) -> DbResult<()>;
    fn end_transaction(
        &mut self,
        pager: &mut PagerAccess,
        has_super_journal: bool,
        commit: bool,
    ) -> DbResult<()>;
    /// Play back the transaction journal and finalize it only on success.
    fn playback_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()>;
    /// `None` reverts the entire transaction without ending it.
    fn playback_savepoint(&mut self, pager: &mut PagerAccess, index: Option<usize>)
        -> DbResult<()>;
}

/// The pager's journal slot, including an unopened rollback slot.
#[cfg(test)]
pub enum JournalHandle<'a> {
    Rollback(&'a mut MainJournal),
    ClosedRollback,
    Wal(&'a mut OsFile),
}

static BUILTIN_MEMDB_VFS: OnceLock<Arc<dyn Vfs>> = OnceLock::new();

pub(super) fn is_builtin_memdb_vfs(vfs: &Arc<dyn Vfs>) -> bool {
    BUILTIN_MEMDB_VFS
        .get()
        .is_some_and(|builtin| Arc::ptr_eq(builtin, vfs))
}

/// Record the storage-owned memdb VFS when registering it, independently of
/// its registry name and the backing flags it returns on open.
pub fn set_builtin_memdb_vfs(vfs: &Arc<dyn Vfs>) -> DbResult<()> {
    let builtin = BUILTIN_MEMDB_VFS.get_or_init(|| Arc::clone(vfs));
    if Arc::ptr_eq(builtin, vfs) {
        Ok(())
    } else {
        Err(misuse("the built-in memdb VFS is already set"))
    }
}

// SQLITE_ENABLE_BATCH_ATOMIC_WRITE is not enabled in the active profile.
// Phase one must always use the journaled, non-atomic write path.

impl PagerAccess {
    pub fn commit_phase_one(
        &mut self,
        super_journal: Option<&FileName>,
        no_sync: bool,
        ops: &mut impl PagerCommitOps,
    ) -> DbResult<()> {
        self.check_transaction_error()?;
        if fault_sim(400) != ResultCode::OK {
            return Err(DbError::new(
                ResultCode::IOERR,
                "pager phase-one commit fault",
            ));
        }
        match self.state {
            PagerState::WriterLocked | PagerState::WriterFinished => return Ok(()),
            PagerState::WriterCacheModified | PagerState::WriterDbModified => {}
            _ => return Err(misuse("phase one requires a write transaction")),
        }

        if !self.flush_on_commit(true) {
            for backup in &mut self.backups {
                backup.restart();
            }
        } else if self.wal.is_some() {
            let mut pages = self.cache.dirty_list()?;
            pages.retain(|&pgno| pgno <= self.size);
            // A commit still needs a frame if all modified pages were spilled
            // or if truncation removed every dirty page.
            if pages.is_empty() {
                let page = self.get(1, 0, ops)?;
                ops.write_wal_frames(self, &[page.page_number()])?;
            } else {
                ops.write_wal_frames(self, &pages)?;
            }
            self.cache.clean_all();
        } else {
            self.incr_change_counter(ops)?;
            ops.write_super_journal(self, super_journal)?;
            ops.sync_journal(self)?;
            let pages = self.cache.dirty_list()?;
            ops.write_dirty_pages(self, &pages)?;
            self.cache.clean_all();
            if self.size > self.file_size {
                let pages = self.size - Pgno::from(self.size == super_journal_page(self.page_size));
                ops.truncate_database(self, pages)?;
            }
            if !no_sync {
                self.sync(super_journal)?;
            }
        }

        if self.wal.is_none() {
            self.state = PagerState::WriterFinished;
        }
        Ok(())
    }

    pub fn commit_phase_two(&mut self, ops: &mut impl PagerCommitOps) -> DbResult<()> {
        self.check_transaction_error()?;
        if !(matches!(
            self.state,
            PagerState::WriterLocked | PagerState::WriterFinished
        ) || (self.wal.is_some() && self.state == PagerState::WriterCacheModified))
        {
            return Err(misuse("phase two requires a prepared write transaction"));
        }
        self.data_version = self.data_version.wrapping_add(1);
        if self.state == PagerState::WriterLocked
            && self.locking_mode == LockingMode::Exclusive
            && self.journal_mode == JournalMode::Persist
        {
            self.state = PagerState::Reader;
            return Ok(());
        }

        let result = ops.end_transaction(self, self.super_journal_written, true);
        self.pager_error(result)
    }

    pub fn rollback(&mut self, ops: &mut impl PagerCommitOps) -> DbResult<()> {
        self.check_transaction_error()?;
        if matches!(self.state, PagerState::Open | PagerState::Reader) {
            return Ok(());
        }
        let result = if self.wal.is_some() {
            let playback = self.savepoint(SavepointOp::Rollback, -1, ops);
            let end = ops.end_transaction(self, self.super_journal_written, false);
            playback.and(end)
        } else if self.journal.is_none() || self.state == PagerState::WriterLocked {
            let modified = self.state != PagerState::WriterLocked;
            let end = ops.end_transaction(self, false, false);
            if modified && !self.memory {
                // With journal_mode=OFF, active readers must not trust the cache.
                self.error = Some(DbError::new(
                    ResultCode::ABORT,
                    "pager rolled back without a journal",
                ));
                self.state = PagerState::Error;
                return end;
            }
            end
        } else {
            ops.playback_journal(self)
        };
        self.pager_error(result)
    }

    fn check_transaction_error(&self) -> DbResult<()> {
        self.check_error()
    }

    pub fn open_savepoints(&mut self, count: usize) -> DbResult<()> {
        self.check_transaction_error()?;
        if matches!(self.state, PagerState::Open | PagerState::Reader) {
            return Err(misuse("opening savepoints requires a write transaction"));
        }
        if self.use_journal && count > self.savepoints.len() {
            self.open_missing_savepoints(count)?;
        }
        Ok(())
    }

    fn open_missing_savepoints(&mut self, count: usize) -> DbResult<()> {
        self.savepoints
            .try_reserve_exact(count - self.savepoints.len())?;
        let journal_offset = if self.journal.is_some() && self.journal_offset != 0 {
            self.journal_offset
        } else {
            u64::from(self.sector_size)
        };
        while self.savepoints.len() < count {
            self.savepoints.push(PagerSavepoint {
                original_size: self.size,
                in_savepoint: Bitvec::new(self.size)?,
                journal_offset,
                header_offset: 0,
                subrecord: self.subrecords,
                truncate_on_release: true,
                wal: self.wal.as_ref().map(|wal| wal.savepoint()),
            });
        }
        Ok(())
    }

    pub fn savepoint(
        &mut self,
        op: SavepointOp,
        index: i32,
        ops: &mut impl PagerCommitOps,
    ) -> DbResult<()> {
        self.check_transaction_error()?;
        let target = usize::try_from(index).ok();
        match op {
            SavepointOp::Begin => Err(misuse("use open_savepoints to begin a pager savepoint")),
            SavepointOp::Release => {
                let index =
                    target.ok_or_else(|| misuse("cannot release a transaction savepoint"))?;
                let Some(savepoint) = self.savepoints.get(index) else {
                    return Ok(());
                };
                let truncate = savepoint.truncate_on_release;
                let subrecord = savepoint.subrecord;
                self.savepoints.truncate(index);
                if let Some(journal) = self.subjournal.as_mut().filter(|_| truncate) {
                    if journal.is_in_memory() {
                        journal.truncate(
                            (u64::from(self.page_size.get()) + 4) * u64::from(subrecord),
                        )?;
                    }
                    self.subrecords = subrecord;
                }
                Ok(())
            }
            SavepointOp::Rollback => {
                if target.is_some_and(|index| index >= self.savepoints.len()) {
                    return Ok(());
                }
                self.savepoints
                    .truncate(target.map_or(0, |index| index + 1));
                if self.wal.is_some() || self.journal.is_some() {
                    ops.playback_savepoint(self, target)?;
                }
                Ok(())
            }
        }
    }

    pub fn move_page(
        &mut self,
        page: &DbPage,
        new_page: Pgno,
        is_commit: bool,
        ops: &mut impl PagerCommitOps,
    ) -> DbResult<()> {
        self.check_transaction_error()?;
        if !matches!(
            self.state,
            PagerState::WriterCacheModified | PagerState::WriterDbModified
        ) || !self.cache.owns_pin(page)
        {
            return Err(misuse(
                "page move requires a pinned page in a modified write transaction",
            ));
        }
        let old_page = page.page_number();
        if new_page == 0 || new_page == old_page || new_page == super_journal_page(self.page_size) {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "invalid page move destination",
            ));
        }
        if self.temporary {
            self.write(page, ops)?;
        }
        if page.header().flags & PGHDR_DIRTY != 0 {
            self.subjournal_page_if_required(page)?;
        }

        if self.cache.relocate_for_pager(
            page,
            new_page,
            self.temporary.then_some(self.size),
            is_commit,
        )? {
            let old = match self.get(old_page, 0, ops) {
                Ok(old) => old,
                Err(error) => {
                    // A later write must journal the old location again.
                    self.forget_journaled_page(old_page);
                    return Err(error);
                }
            };
            old.update_flags(PGHDR_NEED_SYNC, 0)?;
            old.make_dirty();
        }
        Ok(())
    }

    fn forget_journaled_page(&mut self, pgno: Pgno) {
        if let Some(bits) = self
            .in_journal
            .as_mut()
            .filter(|_| pgno <= self.original_size)
        {
            bits.clear(pgno);
        }
    }

    #[cfg(test)]
    pub fn rekey(&mut self, page: &DbPage, number: Pgno, flags: u16) -> DbResult<()> {
        if !self.cache.owns_pin(page)
            || page.header().flags & PGHDR_DIRTY == 0
            || flags & (PGHDR_DIRTY | PGHDR_CLEAN) != PGHDR_DIRTY
        {
            return Err(misuse("rekey requires a dirty page in this pager's cache"));
        }
        let old = page.header().flags;
        let mutable = !(PGHDR_CLEAN | PGHDR_DIRTY);
        page.update_flags(flags & mutable, mutable)?;
        if let Err(error) = page.rekey(number) {
            page.update_flags(old & mutable, mutable)?;
            return Err(error);
        }
        Ok(())
    }

    pub fn locking_mode(&mut self, mode: Option<LockingMode>) -> LockingMode {
        if let Some(mode) = mode {
            if !self.temporary && !self.wal.as_ref().is_some_and(|wal| wal.uses_heap_memory()) {
                self.locking_mode = mode;
            }
        }
        self.locking_mode
    }

    pub fn set_journal_mode(
        &mut self,
        mode: JournalMode,
        ops: &mut impl PagerAccessOps,
    ) -> JournalMode {
        let old = self.journal_mode;
        if old == mode
            || self.state == PagerState::Error
            || (self.memory && !matches!(mode, JournalMode::Off | JournalMode::Memory))
            || (self.temporary && mode.is_wal())
        {
            return old;
        }

        self.journal_mode = mode;
        if self.locking_mode == LockingMode::Normal
            && matches!(old, JournalMode::Truncate | JournalMode::Persist)
            && matches!(
                mode,
                JournalMode::Delete | JournalMode::Memory | JournalMode::Off
            )
        {
            self.journal = None;
            let original_state = self.state;
            let acquired = self.lock.is_none_or(|lock| lock < LockLevel::Reserved);
            // Deleting an inactive persistent journal is optional, but never
            // delete it while another connection might hold RESERVED.
            let locked = if !acquired {
                true
            } else {
                (original_state != PagerState::Open || self.shared_lock(ops).is_ok())
                    && self.lock_db(LockLevel::Reserved).is_ok()
            };
            if locked {
                if let Some(name) = self.filenames.journal() {
                    let _ = os_delete(self.vfs.as_ref(), filename_path(name), false);
                }
            }
            if acquired && original_state == PagerState::Open && self.state != PagerState::Open {
                ops.unlock(self);
            } else if acquired && locked && original_state == PagerState::Reader {
                let _ = self.unlock_db(LockLevel::Shared);
            }
        } else if matches!(mode, JournalMode::Off | JournalMode::Memory) {
            self.journal = None;
        }
        self.journal_mode
    }

    pub fn journal_mode(&self) -> JournalMode {
        self.journal_mode
    }

    pub fn can_change_journal_mode(&self) -> bool {
        matches!(
            self.state,
            PagerState::Open | PagerState::Reader | PagerState::WriterLocked
        ) && !(self.journal.is_some() && self.journal_offset != 0)
    }

    pub fn journal_size_limit(&mut self, limit: Option<i64>) -> i64 {
        if let Some(limit) = limit.filter(|&limit| limit >= -1) {
            self.journal_size_limit = limit;
            if let Some(wal) = &mut self.wal {
                wal.limit(limit);
            }
        }
        self.journal_size_limit
    }

    pub fn clear_cache(&mut self) -> DbResult<()> {
        if !self.temporary {
            self.reset_cache()?;
        }
        Ok(())
    }

    pub fn wal_supported(&self) -> bool {
        !self.no_lock
            && self.file.as_deref().is_some_and(|file| {
                self.locking_mode == LockingMode::Exclusive
                    || lock_database_file(file).is_ok_and(|file| {
                        file.io_methods()
                            .is_some_and(|methods| methods.version >= 2 && methods.shared_memory)
                    })
            })
    }

    pub(super) fn open_wal_with_mapping(&mut self, ops: &mut impl PagerAccessOps) -> DbResult<bool> {
        let attempted = !self.temporary && self.wal.is_none() && self.wal_supported();
        let result = self.open_wal();
        if attempted {
            ops.refresh_mmap_limit(self);
        }
        result
    }

    fn lock_exclusive_for_wal(&mut self) -> DbResult<()> {
        let Some(original @ (LockLevel::Shared | LockLevel::Exclusive)) = self.lock else {
            return Err(misuse("exclusive WAL lock requires a shared database lock"));
        };
        if let Err(error) = self.lock_db(LockLevel::Exclusive) {
            // A failed upgrade may have installed a VFS PENDING lock.
            let _ = self.unlock_db(original);
            return Err(error);
        }
        Ok(())
    }

    /// Open just the handle without changing pager state or journal mode.
    fn open_wal_handle(&mut self, ops: &mut impl PagerCommitOps) -> DbResult<()> {
        let exclusive = self.locking_mode == LockingMode::Exclusive;
        let result = (|| {
            if exclusive {
                self.lock_exclusive_for_wal()?;
            }
            self.open_wal_file(exclusive)
        })();
        ops.refresh_mmap_limit(self);
        result
    }

    pub fn close_wal(
        &mut self,
        interrupt: &InterruptFlag,
        ops: &mut impl PagerCommitOps,
    ) -> DbResult<()> {
        if !self.journal_mode.is_wal() {
            return Err(misuse(
                "closing a WAL for a journal-mode transition requires WAL mode",
            ));
        }
        if self.wal.is_none() {
            self.lock_db(LockLevel::Shared)?;
            let name = self
                .filenames
                .wal()
                .ok_or_else(|| misuse("WAL has no filename"))?;
            if os_access(self.vfs.as_ref(), filename_path(name), Access::Exists)? {
                self.open_wal_handle(ops)?;
            }
        }
        if self.wal.is_some() {
            self.lock_exclusive_for_wal()?;
            let wal = self.wal.take().expect("WAL handle was opened");
            self.wal_id = None;
            let page_size = self.page_size.get() as usize;
            let result = wal.close(
                interrupt,
                checkpoint_sync_flags(self.wal_sync_flags),
                WalCloseMode::Checkpoint(&mut self.scratch[..page_size]),
            );
            ops.refresh_mmap_limit(self);
            if result.is_err() && self.locking_mode == LockingMode::Normal {
                let _ = self.unlock_db(LockLevel::Shared);
            }
            return result;
        }
        Ok(())
    }

    pub fn checkpoint(
        &mut self,
        mode: CheckpointMode,
        interrupt: &InterruptFlag,
        ops: &mut impl PagerCommitOps,
    ) -> DbResult<CheckpointOutcome> {
        if self.wal.is_none() && self.journal_mode.is_wal() {
            let idle = self.state == PagerState::Open;
            // SQLite ignores the read bootstrap result and checkpoints only
            // if it obtained a WAL handle. Do not mask errors from that checkpoint.
            if self
                .shared_lock_with_wal(ops, Self::prepare_checkpoint_wal)
                .is_ok()
                && (idle || self.wal.is_some())
            {
                if self.wal.is_some() {
                    // Page one in the read snapshot may supersede the main-file header.
                    let _ = self
                        .checkpoint_page_size(true)
                        .or_else(|_| self.checkpoint_page_size(false))
                        .and_then(|page_size| self.set_checkpoint_page_size(page_size));
                }
                ops.unlock(self);
            }
        }
        let Some(wal) = &mut self.wal else {
            return Ok(CheckpointOutcome::Complete(None));
        };
        let page_size = self.page_size.get() as usize;
        wal.checkpoint(
            mode,
            (!matches!(mode, CheckpointMode::Passive | CheckpointMode::Noop))
                .then_some(&mut self.busy),
            interrupt,
            self.wal_sync_flags,
            &mut self.scratch[..page_size],
        )
    }

    fn prepare_checkpoint_wal(&mut self, ops: &mut impl PagerCommitOps) -> DbResult<()> {
        self.open_wal_if_present(ops)?;
        if self.wal.is_none() && self.db()?.file_size()? != 0 {
            let header = self.read_checkpoint_header(false)?;
            // SQLite opens the WAL before checking page geometry.
            if header.starts_with(SQLITE_FILE_HEADER) && header[19] == 2 {
                self.open_wal_with_mapping(ops)?;
            }
        }
        Ok(())
    }

    fn read_checkpoint_header(&mut self, from_snapshot: bool) -> DbResult<[u8; 100]> {
        let mut header = [0; 100];
        let from_wal = match (from_snapshot, &mut self.wal) {
            (true, Some(wal)) => wal
                .find_frame(1)?
                .map(|frame| wal.read_frame(frame, &mut header))
                .transpose()?
                .is_some(),
            _ => false,
        };
        if !from_wal {
            match self.db()?.read(0, &mut header) {
                Err(error) if error.code == IOERR_SHORT_READ => {}
                result => result?,
            }
        }
        Ok(header)
    }

    fn checkpoint_page_size(&mut self, from_snapshot: bool) -> DbResult<u32> {
        let header = self.read_checkpoint_header(from_snapshot)?;
        let page_size = (u32::from(header[16]) << 8) | (u32::from(header[17]) << 16);
        if !header.starts_with(SQLITE_FILE_HEADER)
            || header[19] > 2
            || header[21..24] != [64, 32, 32]
            || !(512..=SQLITE_MAX_PAGE_SIZE).contains(&page_size)
            || !page_size.is_power_of_two()
            || page_size - u32::from(header[20]) < 480
        {
            return Err(DbError::new(ResultCode::NOTADB, "invalid database header"));
        }
        Ok(page_size)
    }

    fn set_checkpoint_page_size(&mut self, page_size: u32) -> DbResult<()> {
        if self.page_size.get() != page_size {
            let mut scratch = Vec::new();
            scratch.try_reserve_exact(page_size as usize + 8)?;
            scratch.resize(page_size as usize + 8, 0);
            self.reset_cache()?;
            self.cache.set_page_size(page_size as usize)?;
            self.scratch = scratch;
            self.page_size = NonZeroU32::new(page_size).expect("validated database page size");
        }
        Ok(())
    }

    pub fn wal_callback(&mut self) -> u32 {
        self.wal.as_mut().map_or(0, |wal| wal.callback())
    }

    pub fn filename(&self, null_if_memdb: bool) -> Option<&FileName> {
        if null_if_memdb {
            self.filenames.database()
        } else {
            self.filenames.database.as_ref()
        }
    }

    pub fn vfs(&self) -> &dyn Vfs {
        self.vfs.as_ref()
    }

    pub fn file(&self) -> Option<&Mutex<OsFile>> {
        self.file.as_deref()
    }

    #[cfg(test)]
    pub fn journal_file(&mut self) -> JournalHandle<'_> {
        if let Some(wal) = &mut self.wal {
            JournalHandle::Wal(wal.file())
        } else {
            self.journal
                .as_mut()
                .map_or(JournalHandle::ClosedRollback, JournalHandle::Rollback)
        }
    }

    #[cfg(test)]
    pub fn journal_name(&self) -> Option<&FileName> {
        self.filenames.journal()
    }

    pub fn page_refcount(&self, page: &DbPage) -> u64 {
        page.header().references
    }

    pub fn with_page_data(&self, page: &DbPage, read: &mut dyn FnMut(&[u8])) -> DbResult<()> {
        self.with_page_snapshot(page, |data, _| read(data))
    }

    pub fn with_page_extra(&self, page: &DbPage, read: &mut dyn FnMut(&[u8])) -> DbResult<()> {
        self.with_page_snapshot(page, |_, extra| read(extra))
    }

    fn with_page_snapshot(&self, page: &DbPage, read: impl FnOnce(&[u8], &[u8])) -> DbResult<()> {
        self.check_transaction_error()?;
        if !self.cache.owns_snapshot(page) {
            return Err(misuse("page pin belongs to another pager"));
        }
        page.try_with_bytes(read)
    }

    pub fn backups(&mut self) -> &mut Vec<Box<dyn BackupObserver + Send>> {
        &mut self.backups
    }

    pub fn is_readonly(&self) -> bool {
        self.read_only
    }

    pub fn is_memdb(&self) -> bool {
        self.temporary || self.memory_vfs
    }

    pub fn memory_used(&self) -> i32 {
        let page = self.page_size.get() as usize;
        let per_page =
            (page + header_size() + size_of::<[usize; 5]>()).saturating_add(self.extra_size);
        let total = per_page
            .saturating_mul(self.cache.page_count())
            .saturating_add(size_of::<Self>() + page);
        i32::try_from(total).unwrap_or(i32::MAX)
    }

    #[cfg(test)]
    pub fn cache_stat(&mut self, event: PagerEvent, reset: bool, total: &mut u64) {
        let counter = match event {
            PagerEvent::Hit => &mut self.hits,
            PagerEvent::Miss => &mut self.misses,
            PagerEvent::Write => &mut self.writes,
            PagerEvent::Spill => &mut self.spills,
        };
        *total = total.wrapping_add(u64::from(*counter as u32));
        if reset {
            *counter = 0;
        }
    }
}

fn filename_path(name: &FileName) -> &Path {
    Path::new(OsStr::from_bytes(&name.path))
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pager::PAGER_MEMORY;
    use crate::pcache::{self, CacheBackend, CacheBackendFactory, Create, PGHDR_WRITEABLE};
    use crate::wal::WalFrame;
    use core::sqliteint::CheckpointFrames;
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
    use std::time::Duration;
    use vfs::os::{FullPath, OpenFlags, VfsFile, IOERR_WRITE};
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    #[derive(Debug, PartialEq, Eq)]
    enum Call {
        WalFrames(Vec<Pgno>),
        SuperJournal(bool),
        SyncJournal,
        Write(Vec<Pgno>),
        Grow(Pgno),
        End(bool, bool),
        RollbackJournal,
        RecoverHotJournal,
        Savepoint(Option<usize>, usize),
        Mmap,
    }

    #[derive(Default)]
    struct Ops {
        calls: Vec<Call>,
        end_error: Option<DbError>,
        playback_error: Option<DbError>,
        recovered_page: Option<Vec<u8>>,
    }

    impl PagerAccessOps for Ops {
        fn playback_hot_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()> {
            let page = self
                .recovered_page
                .take()
                .expect("test opened a hot journal");
            assert_eq!(pager.lock, Some(LockLevel::Exclusive));
            assert!(pager.wal.is_none());
            self.calls.push(Call::RecoverHotJournal);
            pager.db()?.write(0, &page)?;
            pager.journal = None;
            os_delete(
                pager.vfs.as_ref(),
                filename_path(pager.journal_name().unwrap()),
                false,
            )?;
            pager.unlock_db(LockLevel::Shared)
        }

        fn unlock(&mut self, pager: &mut PagerAccess) {
            if let Some(wal) = &mut pager.wal {
                wal.end_read();
            } else {
                pager.unlock_db(LockLevel::None).unwrap();
            }
            pager.state = PagerState::Open;
        }

        fn unlock_and_rollback(&mut self, _: &mut PagerAccess) {
            panic!("test unexpectedly dropped all pager pins");
        }

        fn stress(&mut self, _: &mut PagerAccess, _: Pgno) -> DbResult<()> {
            panic!("test unexpectedly spilled the cache");
        }

        fn refresh_mmap_limit(&mut self, _: &mut PagerAccess) {
            self.calls.push(Call::Mmap);
        }
    }

    impl PagerCommitOps for Ops {
        fn write_wal_frames(&mut self, _: &mut PagerAccess, pages: &[Pgno]) -> DbResult<()> {
            self.calls.push(Call::WalFrames(pages.to_vec()));
            Ok(())
        }

        fn write_super_journal(
            &mut self,
            pager: &mut PagerAccess,
            name: Option<&FileName>,
        ) -> DbResult<()> {
            self.calls.push(Call::SuperJournal(name.is_some()));
            pager.super_journal_written |= name.is_some();
            Ok(())
        }

        fn sync_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()> {
            self.calls.push(Call::SyncJournal);
            pager.exclusive_lock()?;
            pager.cache.clear_sync_flags();
            pager.state = PagerState::WriterDbModified;
            Ok(())
        }

        fn write_dirty_pages(&mut self, _: &mut PagerAccess, pages: &[Pgno]) -> DbResult<()> {
            self.calls.push(Call::Write(pages.to_vec()));
            Ok(())
        }

        fn truncate_database(&mut self, _: &mut PagerAccess, pages: Pgno) -> DbResult<()> {
            self.calls.push(Call::Grow(pages));
            Ok(())
        }

        fn end_transaction(
            &mut self,
            pager: &mut PagerAccess,
            has_super: bool,
            commit: bool,
        ) -> DbResult<()> {
            self.calls.push(Call::End(has_super, commit));
            pager.state = PagerState::Reader;
            self.end_error.take().map_or(Ok(()), Err)
        }

        fn playback_journal(&mut self, pager: &mut PagerAccess) -> DbResult<()> {
            self.calls.push(Call::RollbackJournal);
            pager.state = PagerState::Reader;
            Ok(())
        }

        fn playback_savepoint(
            &mut self,
            pager: &mut PagerAccess,
            index: Option<usize>,
        ) -> DbResult<()> {
            self.calls
                .push(Call::Savepoint(index, pager.savepoints.len()));
            self.playback_error.take().map_or(Ok(()), Err)
        }

    }

    fn name(bytes: &[u8]) -> FileName {
        FileName {
            path: bytes.into(),
            parameters: Vec::new(),
        }
    }

    fn isolated_cache_test(case: &str) -> bool {
        // PagerAccess::open initializes a process-wide page cache. Do not
        // race storage tests that install and shut down alternate caches.
        let (_, module) = module_path!().split_once("::").unwrap();
        let test = format!("{module}::{case}");
        let worker = "SQLITE_PAGER_COMMIT_TEST";
        if std::env::var_os(worker).as_deref() == Some(OsStr::new(&test)) {
            return true;
        }
        let result = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &test])
            .env(worker, &test)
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

    fn open_with_vfs(name: &FileName, flags: u8, vfs: Arc<dyn Vfs>) -> PagerAccess {
        PagerAccess::open(
            vfs,
            Some(name),
            16,
            flags,
            OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            Box::new(|_| {}),
        )
        .unwrap()
    }

    fn open(name: &FileName, flags: u8, ops: &mut Ops) -> PagerAccess {
        let mut pager = open_with_vfs(
            name,
            flags,
            Arc::new(UnixVfs::new(b"unix-dotfile", LockingStyle::DotFile)),
        );
        pager.shared_lock(ops).unwrap();
        pager
    }

    struct TestDir(PathBuf);

    impl TestDir {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            loop {
                let path = std::env::temp_dir().join(format!(
                    "sqlite-pager-commit-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed),
                ));
                match fs::create_dir(&path) {
                    Ok(()) => return Self(path),
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                    Err(error) => panic!("cannot create test directory: {error}"),
                }
            }
        }

        fn database(&self) -> FileName {
            name(self.0.join("db").as_os_str().as_bytes())
        }
    }

    impl Drop for TestDir {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    struct MemoryFlagVfs(UnixVfs);

    impl Vfs for MemoryFlagVfs {
        fn name(&self) -> &[u8] {
            self.0.name()
        }

        fn max_pathname(&self) -> usize {
            self.0.max_pathname()
        }

        fn open(
            &self,
            name: Option<&FileName>,
            flags: OpenFlags,
        ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
            let (file, actual) = self.0.open(name, flags)?;
            Ok((file, actual | OpenFlags::from_bits(0x80)))
        }

        fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
            self.0.access(path, mode)
        }

        fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
            self.0.full_pathname(path, capacity)
        }

        fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
            self.0.randomness(output)
        }

        fn sleep(&self, duration: Duration) -> Duration {
            self.0.sleep(duration)
        }

        fn current_time(&self) -> DbResult<f64> {
            self.0.current_time()
        }
    }

    #[test]
    fn filename_uses_builtin_identity_while_is_memdb_uses_actual_open_flags() {
        if !isolated_cache_test(
            "filename_uses_builtin_identity_while_is_memdb_uses_actual_open_flags",
        ) {
            return;
        }
        let dir = TestDir::new();
        let database = dir.database();
        let disk = open_with_vfs(
            &database,
            0,
            Arc::new(UnixVfs::new(b"memdb", LockingStyle::DotFile)),
        );
        assert!(!disk.is_memdb());
        assert!(disk.filename(true).is_some());

        let flagged = || MemoryFlagVfs(UnixVfs::new(b"custom-memory", LockingStyle::DotFile));
        let builtin: Arc<dyn Vfs> = Arc::new(flagged());
        set_builtin_memdb_vfs(&builtin).unwrap();
        let custom = open_with_vfs(&database, 0, Arc::new(flagged()));
        assert!(custom.is_memdb());
        assert_eq!(
            custom.filename(true).unwrap().path,
            disk.filename(true).unwrap().path
        );
        let builtin = open_with_vfs(&database, 0, builtin);
        assert!(builtin.is_memdb());
        assert!(builtin.filename(true).is_none());
        assert!(builtin.filename(false).is_some());
        let memory = open_with_vfs(&name(b":memory:"), PAGER_MEMORY, Arc::clone(&disk.vfs));
        assert!(memory.is_memdb());
        assert!(memory.filename(true).is_none());
        assert!(memory.filename(false).is_some());
    }

    #[test]
    fn cache_stat_wraps_before_accumulating_and_resets_only_the_requested_counter() {
        if !isolated_cache_test(
            "cache_stat_wraps_before_accumulating_and_resets_only_the_requested_counter",
        ) {
            return;
        }
        let mut ops = Ops::default();
        let mut pager = open(&name(b":memory:"), PAGER_MEMORY, &mut ops);
        pager.hits = u64::from(u32::MAX) + 1;
        pager.spills = pager.hits + 3;
        let mut total = 91;
        pager.cache_stat(PagerEvent::Hit, false, &mut total);
        assert_eq!(total, 91);
        pager.cache_stat(PagerEvent::Spill, true, &mut total);
        assert_eq!(total, 94);
        pager.cache_stat(PagerEvent::Spill, false, &mut total);
        assert_eq!(total, 94);
        assert_eq!(pager.hits, u64::from(u32::MAX) + 1);
        pager.cache_stat(PagerEvent::Hit, true, &mut total);
        assert_eq!(pager.hits, 0);
    }

    #[test]
    fn rollback_commit_prepares_before_finalizing_and_preserves_extended_error() {
        if !isolated_cache_test(
            "rollback_commit_prepares_before_finalizing_and_preserves_extended_error",
        ) {
            return;
        }
        let dir = TestDir::new();
        let mut ops = Ops::default();
        let mut pager = open(&dir.database(), 0, &mut ops);
        assert!(matches!(
            pager.journal_file(),
            JournalHandle::ClosedRollback
        ));
        pager.begin(false, false).unwrap();
        pager.commit_phase_one(None, false, &mut ops).unwrap();
        assert!(ops.calls.is_empty());
        assert_eq!(pager.state, PagerState::WriterLocked);

        let last = pager.get(2, 0, &mut ops).unwrap();
        pager.write(&last, &mut ops).unwrap();
        // A WAL-mode transition may already have modified the database
        // header under a rollback journal before setting the new mode.
        assert!(!pager.can_change_journal_mode());
        assert_eq!(
            pager.set_journal_mode(JournalMode::Wal, &mut ops),
            JournalMode::Wal
        );
        let super_journal = name(b"super");
        pager
            .commit_phase_one(Some(&super_journal), true, &mut ops)
            .unwrap();
        assert_eq!(pager.state, PagerState::WriterFinished);
        assert_eq!(
            ops.calls,
            [
                Call::SuperJournal(true),
                Call::SyncJournal,
                Call::Write(vec![1, 2]),
                Call::Grow(2),
            ]
        );
        assert_eq!(
            pager
                .get(1, 0, &mut ops)
                .unwrap()
                .with_bytes(|page, _| { u32::from_be_bytes(page[24..28].try_into().unwrap()) }),
            1
        );
        assert!(!pager.cache.is_dirty());
        assert!(matches!(pager.journal_file(), JournalHandle::Rollback(_)));
        assert!(!pager.can_change_journal_mode());

        pager.data_version = u32::MAX;
        let error = DbError::new(IOERR_WRITE, "finalization");
        ops.end_error = Some(error.clone());
        assert_eq!(pager.commit_phase_two(&mut ops), Err(error.clone()));
        assert_eq!(pager.data_version, 0);
        assert_eq!(pager.state, PagerState::Error);
        assert_eq!(pager.rollback(&mut ops), Err(error));
        assert_eq!(ops.calls.last(), Some(&Call::End(true, true)));
        assert_eq!(ops.calls.len(), 5);
    }

    #[test]
    fn journal_off_rollback_invalidates_cache_for_active_readers() {
        if !isolated_cache_test("journal_off_rollback_invalidates_cache_for_active_readers") {
            return;
        }
        let dir = TestDir::new();
        let mut ops = Ops::default();
        let mut pager = open(&dir.database(), 0, &mut ops);
        assert_eq!(
            pager.set_journal_mode(JournalMode::Off, &mut ops),
            JournalMode::Off
        );
        pager.begin(false, false).unwrap();
        let page = pager.get(1, 0, &mut ops).unwrap();
        pager.write(&page, &mut ops).unwrap();
        pager.rollback(&mut ops).unwrap();
        assert_eq!(ops.calls, [Call::End(false, false)]);
        assert_eq!(pager.state, PagerState::Error);
        assert_eq!(
            pager.get(1, 0, &mut ops).err().unwrap().code,
            ResultCode::ABORT
        );
        let mut reject_read = |_: &[u8]| panic!("invalid snapshot exposed page bytes");
        assert_eq!(
            pager
                .with_page_data(&page, &mut reject_read)
                .unwrap_err()
                .code,
            ResultCode::ABORT
        );
        let mut healthy_ops = Ops::default();
        let healthy = open(&name(b":memory:"), PAGER_MEMORY, &mut healthy_ops);
        assert_eq!(
            healthy
                .with_page_data(&page, &mut reject_read)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(
            healthy
                .with_page_extra(&page, &mut reject_read)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
    }

    #[test]
    fn savepoint_release_respects_outer_records_and_rollback_keeps_target() {
        if !isolated_cache_test(
            "savepoint_release_respects_outer_records_and_rollback_keeps_target",
        ) {
            return;
        }
        let mut ops = Ops::default();
        let mut pager = open(&name(b":memory:"), PAGER_MEMORY, &mut ops);
        pager.begin(false, true).unwrap();
        let page = pager.get(1, 0, &mut ops).unwrap();
        pager.write(&page, &mut ops).unwrap();
        assert!(matches!(
            pager.journal_file(),
            JournalHandle::Rollback(MainJournal::New(journal)) if journal.is_in_memory()
        ));
        pager.open_savepoints(2).unwrap();
        assert_eq!(
            pager.savepoints[0].journal_offset,
            u64::from(pager.sector_size)
        );
        assert_eq!(
            pager.open_savepoints(usize::MAX).unwrap_err().code,
            ResultCode::NOMEM
        );
        pager.write(&page, &mut ops).unwrap();
        assert_eq!(pager.subrecords, 1);
        assert!(!pager.savepoints[1].truncate_on_release);
        let record_bytes = u64::from(pager.page_size.get()) + 4;
        assert_eq!(
            pager.subjournal.as_mut().unwrap().file_size().unwrap(),
            record_bytes
        );

        pager.savepoint(SavepointOp::Release, 1, &mut ops).unwrap();
        assert_eq!(pager.subrecords, 1);
        pager.open_savepoints(3).unwrap();
        assert_eq!(pager.savepoints[1].subrecord, 1);
        pager.savepoint(SavepointOp::Rollback, 0, &mut ops).unwrap();
        assert_eq!(pager.savepoints.len(), 1);
        assert_eq!(ops.calls, [Call::Savepoint(Some(0), 1)]);
        pager.savepoint(SavepointOp::Rollback, 3, &mut ops).unwrap();
        assert_eq!(ops.calls.len(), 1);
        pager.savepoint(SavepointOp::Release, 0, &mut ops).unwrap();
        assert_eq!(pager.subrecords, 0);
        assert_eq!(pager.subjournal.as_mut().unwrap().file_size().unwrap(), 0);
        pager
            .savepoint(SavepointOp::Rollback, -1, &mut ops)
            .unwrap();
        assert_eq!(ops.calls.last(), Some(&Call::Savepoint(None, 0)));
        assert_eq!(pager.state, PagerState::WriterCacheModified);
        pager.rollback(&mut ops).unwrap();
        assert_eq!(pager.state, PagerState::Reader);
        assert_eq!(ops.calls.last(), Some(&Call::RollbackJournal));
    }

    #[test]
    fn moving_temp_page_keeps_pins_extra_data_and_old_slot_for_rollback() {
        if !isolated_cache_test("moving_temp_page_keeps_pins_extra_data_and_old_slot_for_rollback")
        {
            return;
        }
        let mut ops = Ops::default();
        let mut pager = open(&name(b":memory:"), PAGER_MEMORY, &mut ops);
        pager.begin(false, true).unwrap();
        let from = pager.get(2, 0, &mut ops).unwrap();
        let copy = from.clone();
        let to = pager.get(3, 0, &mut ops).unwrap();
        pager.write(&from, &mut ops).unwrap();
        pager.write(&to, &mut ops).unwrap();
        from.with_bytes_mut(|bytes, extra| {
            bytes[0] = 42;
            extra[0] = 91;
        });
        to.with_bytes_mut(|bytes, _| bytes[0] = 17);
        to.update_flags(PGHDR_NEED_SYNC, 0).unwrap();
        pager.open_savepoints(1).unwrap();

        assert_eq!(
            pager.move_page(&from, 3, false, &mut ops).unwrap_err().code,
            ResultCode::CORRUPT
        );
        assert_eq!(copy.page_number(), 2);
        drop(to);
        pager.move_page(&from, 3, false, &mut ops).unwrap();
        assert_eq!(copy.page_number(), 3);
        assert_eq!(pager.page_refcount(&from), 2);
        pager
            .with_page_data(&from, &mut |bytes| assert_eq!(bytes[0], 42))
            .unwrap();
        pager
            .with_page_extra(&copy, &mut |extra| assert_eq!(extra[0], 91))
            .unwrap();
        assert_ne!(from.header().flags & PGHDR_NEED_SYNC, 0);
        assert_eq!(
            pager
                .get(2, 0, &mut ops)
                .unwrap()
                .with_bytes(|bytes, _| bytes[0]),
            17
        );
        let mut record = [0; 5];
        pager
            .subjournal
            .as_mut()
            .unwrap()
            .read(0, &mut record)
            .unwrap();
        assert_eq!(record, [0, 0, 0, 2, 42]);

        pager
            .rekey(&from, 4, PGHDR_DIRTY | PGHDR_WRITEABLE)
            .unwrap();
        assert_eq!(copy.page_number(), 4);
        assert_eq!(from.header().flags, PGHDR_DIRTY | PGHDR_WRITEABLE);
    }

    struct RekeyFaultFactory(Arc<AtomicUsize>);

    impl CacheBackendFactory for RekeyFaultFactory {
        fn initialize(&self) -> DbResult<()> {
            pcache::default_backend().initialize()
        }

        fn create(
            &self,
            page_size: usize,
            extra_size: usize,
            purgeable: bool,
        ) -> DbResult<Box<dyn CacheBackend>> {
            let backend = pcache::default_backend().create(page_size, extra_size, purgeable)?;
            Ok(Box::new(RekeyFaultCache(backend, Arc::clone(&self.0))))
        }
    }

    struct RekeyFaultCache(Box<dyn CacheBackend>, Arc<AtomicUsize>);

    impl CacheBackend for RekeyFaultCache {
        fn set_limit(&mut self, pages: usize) {
            self.0.set_limit(pages);
        }

        fn page_count(&self) -> usize {
            self.0.page_count()
        }

        fn fetch(&mut self, pgno: Pgno, create: Create) -> DbResult<bool> {
            self.0.fetch(pgno, create)
        }

        fn with_page(&mut self, pgno: Pgno, access: &mut dyn FnMut(&mut [u8], &mut [u8])) {
            self.0.with_page(pgno, access);
        }

        fn unpin(&mut self, pgno: Pgno, discard: bool) {
            self.0.unpin(pgno, discard);
        }

        fn reserve_rekey(&mut self) -> DbResult<()> {
            let remaining = self.1.load(Ordering::Relaxed);
            if remaining != 0 && self.1.fetch_sub(1, Ordering::Relaxed) == 1 {
                return Err(DbError::new(ResultCode::NOMEM, "rekey reservation fault"));
            }
            self.0.reserve_rekey()
        }

        fn rekey(&mut self, old: Pgno, new: Pgno) {
            self.0.rekey(old, new);
        }

        fn truncate(&mut self, first: Pgno) {
            self.0.truncate(first);
        }

        fn shrink(&mut self) {
            self.0.shrink();
        }
    }

    #[test]
    fn temp_page_relocation_keeps_both_mappings_when_any_reservation_fails() {
        if !isolated_cache_test(
            "temp_page_relocation_keeps_both_mappings_when_any_reservation_fails",
        ) {
            return;
        }
        let fault = Arc::new(AtomicUsize::new(0));
        pcache::register_backend(Some(Arc::new(RekeyFaultFactory(Arc::clone(&fault))))).unwrap();
        let mut ops = Ops::default();
        let mut pager = open(&name(b":memory:"), PAGER_MEMORY, &mut ops);
        pager.begin(false, true).unwrap();
        let source = pager.get(2, 0, &mut ops).unwrap();
        pager.write(&source, &mut ops).unwrap();
        source.with_bytes_mut(|bytes, _| bytes[0] = 12);
        source.update_flags(PGHDR_NEED_SYNC, 0).unwrap();
        let destination = pager.get(3, 0, &mut ops).unwrap();
        pager.write(&destination, &mut ops).unwrap();
        destination.with_bytes_mut(|bytes, _| bytes[0] = 23);
        destination.update_flags(0, PGHDR_NEED_SYNC).unwrap();
        let destination_flags = destination.header().flags;
        drop(destination);
        let source_flags = source.header().flags;

        for reservation in 1..=3 {
            fault.store(reservation, Ordering::Relaxed);
            assert_eq!(
                pager
                    .move_page(&source, 3, false, &mut ops)
                    .unwrap_err()
                    .code,
                ResultCode::NOMEM
            );
            assert_eq!(source.page_number(), 2);
            for (key, byte, flags) in [(2, 12, source_flags), (3, 23, destination_flags)] {
                let page = pager.lookup(key).expect("unchanged cache mapping");
                assert_eq!(page.header().flags, flags);
                assert_eq!(page.with_bytes(|data, _| data[0]), byte);
            }
            assert!(pager.lookup(4).is_none());
            assert_eq!(pager.cache.dirty_list().unwrap(), [2, 3]);
        }
        pager.move_page(&source, 3, false, &mut ops).unwrap();
        assert_eq!(source.page_number(), 3);
        assert_eq!(source.header().flags & PGHDR_NEED_SYNC, 0);
        let original = pager.lookup(2).unwrap();
        assert_eq!(original.with_bytes(|data, _| data[0]), 23);
        assert_ne!(original.header().flags & PGHDR_NEED_SYNC, 0);
    }

    #[test]
    fn wal_commit_supplies_a_frame_after_all_dirty_pages_spill() {
        if !isolated_cache_test("wal_commit_supplies_a_frame_after_all_dirty_pages_spill") {
            return;
        }
        let dir = TestDir::new();
        let mut ops = Ops::default();
        let mut pager = open(&dir.database(), 0, &mut ops);
        assert!(!pager.wal_supported());
        pager.locking_mode(Some(LockingMode::Exclusive));
        assert!(pager.wal_supported());
        assert!(!pager.open_wal_with_mapping(&mut ops).unwrap());
        assert!(pager.open_wal_with_mapping(&mut ops).unwrap());
        assert_eq!(
            pager.locking_mode(Some(LockingMode::Normal)),
            LockingMode::Exclusive
        );
        pager.shared_lock(&mut ops).unwrap();
        let page = pager.get(1, 0, &mut ops).unwrap();
        pager.begin(false, false).unwrap();
        pager.write(&page, &mut ops).unwrap();
        page.make_clean();
        pager.commit_phase_one(None, false, &mut ops).unwrap();
        assert_eq!(pager.state, PagerState::WriterCacheModified);
        assert_eq!(ops.calls, [Call::Mmap, Call::WalFrames(vec![1])]);
        assert!(
            matches!(pager.journal_file(), JournalHandle::Wal(file) if file.io_methods().is_some())
        );

        pager.open_savepoints(2).unwrap();
        assert!(pager.savepoints[0].wal.is_some());
        let error = DbError::new(IOERR_WRITE, "WAL undo");
        ops.playback_error = Some(error.clone());
        ops.end_error = Some(DbError::new(ResultCode::FULL, "ending WAL write"));
        assert_eq!(pager.rollback(&mut ops), Err(error));
        assert_eq!(
            ops.calls[2..],
            [Call::Savepoint(None, 0), Call::End(false, false)]
        );
        assert_eq!(pager.state, PagerState::Error);
    }

    fn database_page(size: usize, version: u8) -> Vec<u8> {
        let mut page = vec![0; size];
        page[..16].copy_from_slice(SQLITE_FILE_HEADER);
        let encoded_size = u16::try_from(size).unwrap_or(1);
        page[16..18].copy_from_slice(&encoded_size.to_be_bytes());
        page[18..24].copy_from_slice(&[version, version, 0, 64, 32, 32]);
        page[28..32].copy_from_slice(&1_u32.to_be_bytes());
        page[100] = 13;
        page[105..107].copy_from_slice(&(size as u16).to_be_bytes());
        page
    }

    #[test]
    fn checkpoint_bootstrap_checks_main_header_when_no_wal_exists() {
        if !isolated_cache_test("checkpoint_bootstrap_checks_main_header_when_no_wal_exists") {
            return;
        }
        let dir = TestDir::new();
        let database = dir.database();
        let mut ops = Ops::default();
        let mut pager = open_with_vfs(
            &database,
            0,
            Arc::new(UnixVfs::new(b"unix-dotfile", LockingStyle::DotFile)),
        );
        pager.locking_mode(Some(LockingMode::Exclusive));
        let interrupt = InterruptFlag::default();
        {
            let mut invalid = database_page(512, 2);
            invalid[0] = 0;
            for contents in [&[][..], invalid.as_slice()] {
                fs::write(filename_path(&database), contents).unwrap();
                pager.set_journal_mode(JournalMode::Wal, &mut ops);
                assert_eq!(
                    pager
                        .checkpoint(CheckpointMode::Passive, &interrupt, &mut ops)
                        .unwrap(),
                    CheckpointOutcome::Complete(None),
                );
                assert!(pager.wal.is_none());
                assert!(!filename_path(pager.filenames.wal().unwrap()).exists());
                assert_eq!(pager.lock, Some(LockLevel::None));
            }
        }

        fs::write(filename_path(&database), database_page(65_536, 2)).unwrap();
        pager.set_journal_mode(JournalMode::Wal, &mut ops);
        let frames = pager
            .checkpoint(CheckpointMode::Passive, &interrupt, &mut ops)
            .unwrap();
        assert_eq!(
            frames,
            CheckpointOutcome::Complete(Some(CheckpointFrames {
                log: 0,
                backfilled: 0
            }))
        );
        assert_eq!(pager.page_size.get(), 65_536);
        assert_eq!(pager.scratch.len(), 65_536 + 8);
        assert_eq!(pager.lock, Some(LockLevel::Exclusive));
        assert_eq!(pager.state, PagerState::Open);
        assert_eq!(ops.calls, [Call::Mmap]);
    }

    #[test]
    fn checkpoint_bootstrap_opens_wal_before_checking_page_geometry() {
        if !isolated_cache_test("checkpoint_bootstrap_opens_wal_before_checking_page_geometry") {
            return;
        }
        let dir = TestDir::new();
        let database = dir.database();
        let mut invalid = database_page(512, 2);
        invalid[21] = 0;
        fs::write(filename_path(&database), invalid).unwrap();
        let mut ops = Ops::default();
        let mut pager = open_with_vfs(
            &database,
            0,
            Arc::new(UnixVfs::new(b"unix-dotfile", LockingStyle::DotFile)),
        );
        pager.locking_mode(Some(LockingMode::Exclusive));
        pager.set_journal_mode(JournalMode::Wal, &mut ops);
        assert_eq!(
            pager
                .checkpoint(CheckpointMode::Passive, &InterruptFlag::default(), &mut ops)
                .unwrap(),
            CheckpointOutcome::Complete(Some(CheckpointFrames {
                log: 0,
                backfilled: 0,
            }))
        );
        assert!(pager.wal.is_some());
        assert_eq!(ops.calls, [Call::Mmap]);
    }

    #[test]
    fn checkpoint_uses_valid_geometry_from_either_main_or_wal_page_one() {
        if !isolated_cache_test("checkpoint_uses_valid_geometry_from_either_main_or_wal_page_one") {
            return;
        }
        for damaged_main in [true, false] {
            let dir = TestDir::new();
            let database = dir.database();
            let path = filename_path(&database);
            let vfs: Arc<dyn Vfs> = Arc::new(UnixVfs::new(b"unix-dotfile", LockingStyle::DotFile));
            let page_size = NonZeroU32::new(if damaged_main { 65_536 } else { 512 }).unwrap();
            let valid = database_page(page_size.get() as usize, 2);
            let mut damaged = valid.clone();
            damaged[..18].fill(0);
            let frame = if damaged_main { &valid } else { &damaged };
            fs::write(path, &valid).unwrap();

            let mut ops = Ops::default();
            let mut writer = open_with_vfs(&database, 0, Arc::clone(&vfs));
            writer.locking_mode(Some(LockingMode::Exclusive));
            writer.shared_lock(&mut ops).unwrap();
            writer.open_wal().unwrap();
            let wal = writer.wal.as_mut().unwrap();
            wal.begin_read().unwrap();
            wal.begin_write().unwrap();
            wal.write_frames(
                page_size,
                &mut std::iter::once(WalFrame { page: 1, data: frame }),
                1,
                true,
                0,
            )
            .unwrap();
            drop(writer);

            if damaged_main {
                fs::write(path, &damaged).unwrap();
            }
            let mut pager = open_with_vfs(&database, 0, vfs);
            pager.locking_mode(Some(LockingMode::Exclusive));
            assert_ne!(pager.page_size, page_size);
            pager.set_journal_mode(JournalMode::Wal, &mut ops);
            assert_eq!(
                pager
                    .checkpoint(CheckpointMode::Passive, &InterruptFlag::default(), &mut ops)
                    .unwrap(),
                CheckpointOutcome::Complete(Some(CheckpointFrames {
                    log: 1,
                    backfilled: 1,
                }))
            );
            assert_eq!(pager.page_size, page_size);
            assert_eq!(&fs::read(path).unwrap(), frame);
        }
    }

    #[test]
    fn checkpoint_bootstrap_recovers_hot_journal_before_rechecking_wal_mode() {
        if !isolated_cache_test(
            "checkpoint_bootstrap_recovers_hot_journal_before_rechecking_wal_mode",
        ) {
            return;
        }
        let dir = TestDir::new();
        let database = dir.database();
        fs::write(filename_path(&database), database_page(512, 2)).unwrap();
        let mut pager = open_with_vfs(
            &database,
            0,
            Arc::new(UnixVfs::new(b"unix-dotfile", LockingStyle::DotFile)),
        );
        let recovered = database_page(512, 1);
        let mut ops = Ops {
            recovered_page: Some(recovered.clone()),
            ..Ops::default()
        };
        pager.set_journal_mode(JournalMode::Wal, &mut ops);
        let journal = filename_path(pager.journal_name().unwrap()).to_path_buf();
        fs::write(&journal, [0xd9]).unwrap();
        assert_eq!(
            pager
                .checkpoint(CheckpointMode::Passive, &InterruptFlag::default(), &mut ops)
                .unwrap(),
            CheckpointOutcome::Complete(None)
        );
        assert_eq!(ops.calls, [Call::RecoverHotJournal]);
        assert!(!journal.exists());
        assert_eq!(fs::read(filename_path(&database)).unwrap(), recovered);
        assert_eq!(pager.journal_mode(), JournalMode::Delete);
        assert!(pager.wal.is_none());
        assert_eq!(pager.lock, Some(LockLevel::None));
        assert_eq!(pager.state, PagerState::Open);
    }

    #[test]
    fn close_wal_preserves_committed_frames_when_busy_then_checkpoints_on_retry() {
        if !isolated_cache_test(
            "close_wal_preserves_committed_frames_when_busy_then_checkpoints_on_retry",
        ) {
            return;
        }
        let dir = TestDir::new();
        let database = dir.database();
        let path = filename_path(&database);
        let before = database_page(1024, 2);
        fs::write(path, &before).unwrap();
        let vfs: Arc<dyn Vfs> = Arc::new(UnixVfs::new(b"unix-excl", LockingStyle::Exclusive));
        let mut pager = open_with_vfs(&database, 0, Arc::clone(&vfs));
        let mut ops = Ops::default();
        let interrupt = InterruptFlag::default();
        pager.set_journal_mode(JournalMode::Wal, &mut ops);
        pager
            .checkpoint(CheckpointMode::Passive, &interrupt, &mut ops)
            .unwrap();

        let mut committed = before.clone();
        committed[24..28].copy_from_slice(&1_u32.to_be_bytes());
        committed[92..96].copy_from_slice(&1_u32.to_be_bytes());
        let wal = pager.wal.as_mut().unwrap();
        wal.begin_read().unwrap();
        wal.begin_write().unwrap();
        wal.write_frames(
            pager.page_size,
            &mut std::iter::once(WalFrame {
                page: 1,
                data: &committed,
            }),
            1,
            true,
            pager.wal_sync_flags,
        )
        .unwrap();
        wal.end_read();

        interrupt.store(true);
        assert_eq!(
            pager
                .checkpoint(CheckpointMode::Passive, &interrupt, &mut ops)
                .unwrap_err()
                .code,
            ResultCode::INTERRUPT
        );
        interrupt.store(false);

        let mut reader = open_with_vfs(&database, 0, vfs);
        reader.shared_lock(&mut Ops::default()).unwrap();
        let wal_path = filename_path(pager.filenames.wal().unwrap()).to_path_buf();
        let frames = fs::read(&wal_path).unwrap();
        assert_eq!(
            pager.close_wal(&interrupt, &mut ops).unwrap_err().code,
            ResultCode::BUSY
        );
        assert_eq!(pager.lock, Some(LockLevel::Shared));
        assert!(matches!(pager.journal_file(), JournalHandle::Wal(_)));
        assert_eq!(fs::read(&wal_path).unwrap(), frames);
        assert_eq!(fs::read(path).unwrap(), before);
        let mut visible = vec![0; committed.len()];
        let wal = reader.wal.as_mut().unwrap();
        let frame = wal.find_frame(1).unwrap().unwrap();
        wal.read_frame(frame, &mut visible).unwrap();
        assert_eq!(visible, committed);

        drop(reader);
        pager.close_wal(&interrupt, &mut ops).unwrap();
        assert_eq!(pager.lock, Some(LockLevel::Exclusive));
        assert!(matches!(
            pager.journal_file(),
            JournalHandle::ClosedRollback
        ));
        assert_eq!(fs::read(path).unwrap(), committed);
        assert!(!wal_path.exists());
        assert_eq!(ops.calls, [Call::Mmap, Call::Mmap]);
    }
}
