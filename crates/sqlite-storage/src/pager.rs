//! Pager flags, page handles, and the contract for the pager implementation.

#![forbid(unsafe_code)]

use core::global::SQLITE3_PENDING_BYTE;
use core::status::PagerEvent;
use core::sqliteint::{
    BackupObserver, BusyHandler, CheckpointMode, CheckpointOutcome, DbError, DbResult, FileName,
    InterruptFlag, ResultCode, SavepointOp,
};
use std::num::NonZeroU32;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::atomic::AtomicU64;
use std::sync::{Arc, Mutex, MutexGuard, Weak};
use std::thread::{self, ThreadId};
use vfs::os::{OpenFlags, OsFile, PagerFileKind, PagerOpenNames, Vfs};

use crate::wal::WalCloseMode;

pub(crate) use crate::pcache::PagePin as DbPage;
pub type Pgno = u32;

pub const SQLITE_DEFAULT_JOURNAL_SIZE_LIMIT: i64 = -1;
pub const PAGER_OMIT_JOURNAL: u8 = 0x01;
pub const PAGER_MEMORY: u8 = 0x02;
pub const PAGER_GET_NOCONTENT: u8 = 0x01;
pub const PAGER_GET_READONLY: u8 = 0x02;

pub const PAGER_SYNCHRONOUS_OFF: u8 = 0x01;
pub const PAGER_SYNCHRONOUS_NORMAL: u8 = 0x02;
pub const PAGER_SYNCHRONOUS_FULL: u8 = 0x03;
pub const PAGER_SYNCHRONOUS_EXTRA: u8 = 0x04;
pub const PAGER_SYNCHRONOUS_MASK: u8 = 0x07;
pub const PAGER_FULLFSYNC: u8 = 0x08;
pub const PAGER_CKPT_FULLFSYNC: u8 = 0x10;
pub const PAGER_CACHESPILL: u8 = 0x20;
pub const PAGER_FLAGS_MASK: u8 = 0x38;

pub const PAGER_LOCKINGMODE_QUERY: i8 = -1;
pub const PAGER_LOCKINGMODE_NORMAL: i8 = 0;
pub const PAGER_LOCKINGMODE_EXCLUSIVE: i8 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i8)]
pub enum LockingMode {
    Normal = PAGER_LOCKINGMODE_NORMAL,
    Exclusive = PAGER_LOCKINGMODE_EXCLUSIVE,
}

pub const PAGER_JOURNALMODE_QUERY: i8 = -1;
pub const PAGER_JOURNALMODE_DELETE: i8 = 0;
pub const PAGER_JOURNALMODE_PERSIST: i8 = 1;
pub const PAGER_JOURNALMODE_OFF: i8 = 2;
pub const PAGER_JOURNALMODE_TRUNCATE: i8 = 3;
pub const PAGER_JOURNALMODE_MEMORY: i8 = 4;
pub const PAGER_JOURNALMODE_WAL: i8 = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i8)]
pub enum JournalMode {
    Delete = PAGER_JOURNALMODE_DELETE,
    Persist = PAGER_JOURNALMODE_PERSIST,
    Off = PAGER_JOURNALMODE_OFF,
    Truncate = PAGER_JOURNALMODE_TRUNCATE,
    Memory = PAGER_JOURNALMODE_MEMORY,
    Wal = PAGER_JOURNALMODE_WAL,
}

impl JournalMode {
    pub const fn is_wal(self) -> bool {
        matches!(self, Self::Wal)
    }
}

pub fn is_open(file: Option<&OsFile>) -> bool {
    file.is_some_and(|file| file.io_methods().is_some())
}

pub fn super_journal_page(page_size: NonZeroU32) -> Pgno {
    let page_bytes = page_size.get();
    SQLITE3_PENDING_BYTE.load(Relaxed) / page_bytes + 1
}

pub(crate) type PageReinitializer = Box<dyn FnMut(&DbPage) + Send>;

/// Cloneable `FileControl::Custom` argument for `SQLITE_FCNTL_BUSYHANDLER`.
/// Invoke it on the admitted thread during a VFS operation; otherwise it declines.
#[derive(Clone)]
pub struct VfsBusyHandler(Weak<BusyHandlerSlot>);

impl VfsBusyHandler {
    pub(crate) fn new(slot: &Arc<BusyHandlerSlot>) -> Self {
        Self(Arc::downgrade(slot))
    }

    pub fn invoke(&self) -> bool {
        let Some(slot) = self.0.upgrade() else {
            return false;
        };
        let mut active = slot.lock();
        let Some((owner, handler)) = active.as_mut() else {
            return false;
        };
        if *owner != thread::current().id() {
            return false;
        }
        // Run user code without the slot lock. Recursive invocation declines.
        let Some(handler) = handler.take() else {
            return false;
        };
        drop(active);
        let mut invocation = BusyInvocation {
            slot: &slot,
            handler: Some(handler),
        };
        invocation
            .handler
            .as_mut()
            .expect("active busy invocation")
            .invoke()
    }
}

type ActiveBusyHandler = Option<(ThreadId, Option<BusyHandler>)>;

#[derive(Default)]
pub(crate) struct BusyHandlerSlot(Mutex<ActiveBusyHandler>);

impl BusyHandlerSlot {
    fn lock(&self) -> MutexGuard<'_, ActiveBusyHandler> {
        self.0.lock().expect("connection busy handler")
    }

    pub(crate) fn with_handler<T>(
        &self,
        caller: &mut BusyHandler,
        preserve_count: bool,
        operation: impl FnOnce() -> DbResult<T>,
    ) -> DbResult<T> {
        let mut active = self.lock();
        if active.is_some() {
            return Err(DbError::new(
                ResultCode::LOCKED,
                "pager busy handler is already in use",
            ));
        }
        let saved_count = preserve_count.then_some(caller.count);
        let handler = std::mem::replace(caller, BusyHandler::new(None));
        *active = Some((thread::current().id(), Some(handler)));
        drop(active);
        let _scope = BusyScope {
            slot: self,
            caller,
            saved_count,
        };
        operation()
    }
}

struct BusyInvocation<'a> {
    slot: &'a BusyHandlerSlot,
    handler: Option<BusyHandler>,
}

impl Drop for BusyInvocation<'_> {
    fn drop(&mut self) {
        self.slot.lock().as_mut().expect("active busy scope").1 = self.handler.take();
    }
}

struct BusyScope<'a> {
    slot: &'a BusyHandlerSlot,
    caller: &'a mut BusyHandler,
    saved_count: Option<i32>,
}

impl Drop for BusyScope<'_> {
    fn drop(&mut self) {
        let (_, handler) = self.slot.lock().take().expect("active busy scope");
        *self.caller = handler.expect("returned busy handler");
        if let Some(count) = self.saved_count {
            self.caller.count = count;
        }
    }
}

/// Immutable filename data allocated at pager open. Cloning the shared
/// handle does not allocate or copy paths or URI parameters.
#[derive(Debug)]
pub struct PagerFilenames {
    database: Option<FileName>,
    journal: Option<FileName>,
    wal: Option<FileName>,
    hide_database: bool,
}

impl PagerFilenames {
    pub(crate) fn for_open(&self, kind: PagerFileKind) -> Option<PagerOpenNames<'_>> {
        Some(PagerOpenNames {
            kind,
            database: self.database.as_ref()?,
            journal: self.journal()?,
            wal: self.wal()?,
        })
    }

    /// `None` represents SQLite's empty public filename for memory and
    /// unnamed temporary databases, not a missing B-tree.
    pub fn database(&self) -> Option<&FileName> {
        if self.hide_database {
            None
        } else {
            self.database.as_ref()
        }
    }

    pub fn journal(&self) -> Option<&FileName> {
        self.journal.as_ref()
    }

    pub fn wal(&self) -> Option<&FileName> {
        self.wal.as_ref()
    }
}

/// Opaque identity of a pager file slot, not a file or permission to do I/O.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PagerFileIdentity(u64);

impl PagerFileIdentity {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let mut id = NEXT.load(Relaxed);
        loop {
            let next = id
                .checked_add(1)
                .expect("pager file identity space exhausted");
            match NEXT.compare_exchange_weak(id, next, Relaxed, Relaxed) {
                Ok(_) => return Self(id),
                Err(current) => id = current,
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JournalFileIdentity {
    /// The rollback slot exists before the journal opens and keeps its ID
    /// across openings, including transitions between memory and disk.
    Rollback { id: PagerFileIdentity, open: bool },
    /// The active WAL has a new identity each time its handle is opened.
    Wal(PagerFileIdentity),
}

/// Scoped access used by the ABI layer to lend a pager's existing file object.
pub enum PagerIo<'a> {
    Disk(&'a mut OsFile),
    MemoryJournal(&'a mut crate::memjournal::JournalFile),
}

/// Borrowed storage-only information used to service B-tree file controls.
#[doc(hidden)]
pub(crate) struct PagerFileAccess<'a> {
    pub(crate) vfs: &'a Arc<dyn Vfs>,
    pub(crate) database_file: Option<&'a Arc<Mutex<OsFile>>>,
    pub(crate) database_id: PagerFileIdentity,
    pub(crate) journal_id: JournalFileIdentity,
}

/// The closing connection's SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE setting.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ClosePolicy {
    #[default]
    Checkpoint,
    NoCheckpoint,
}

impl ClosePolicy {
    pub fn wal_mode(
        self,
        scratch: &mut [u8],
        verify_database_unmoved: impl FnOnce() -> DbResult<()>,
    ) -> WalCloseMode<'_> {
        // A moved database (or an error checking it) must not be written.
        match self {
            Self::Checkpoint if verify_database_unmoved().is_ok() => {
                WalCloseMode::Checkpoint(scratch)
            }
            _ => WalCloseMode::NoCheckpoint,
        }
    }
}

/// Pager operations whose bodies are owned by the pager implementation.
pub(crate) trait Pager: Send {
    fn open(
        vfs: Arc<dyn Vfs>,
        filename: Option<&FileName>,
        extra_size: usize,
        flags: u8,
        vfs_flags: OpenFlags,
        reinitialize: PageReinitializer,
    ) -> DbResult<Self>
    where
        Self: Sized;
    fn close(self: Box<Self>, policy: ClosePolicy, interrupt: &InterruptFlag) -> DbResult<()>;
    fn read_file_header(&mut self, output: &mut [u8]) -> DbResult<()>;
    fn set_busy_handler(&mut self, busy: VfsBusyHandler);
    fn reset_busy_handler(&mut self);
    fn set_page_size(&mut self, page_size: u32, reserve: Option<u8>) -> DbResult<u32>;
    fn max_page_count(&mut self, limit: Option<Pgno>) -> Pgno;
    fn set_cache_size(&mut self, pages_or_kib: i32);
    fn set_spill_size(&mut self, pages_or_kib: i32) -> usize;
    fn set_mmap_limit(&mut self, bytes: i64);
    fn shrink(&mut self);
    fn set_flags(&mut self, flags: u8);
    fn locking_mode(&mut self, mode: Option<LockingMode>) -> LockingMode;
    fn set_journal_mode(&mut self, mode: JournalMode) -> JournalMode;
    fn journal_mode(&self) -> JournalMode;
    fn can_change_journal_mode(&self) -> bool;
    fn journal_size_limit(&mut self, limit: Option<i64>) -> i64;
    fn backups(&mut self) -> &mut Vec<Box<dyn BackupObserver + Send>>;
    fn flush(&mut self) -> DbResult<()>;

    fn get(&mut self, pgno: Pgno, flags: u8) -> DbResult<DbPage>;
    fn lookup(&mut self, pgno: Pgno) -> Option<DbPage>;
    #[cfg(test)]
    fn reference(&mut self, page: &DbPage) -> DbPage;
    fn unref(&mut self, page: Option<DbPage>);
    fn unref_not_null(&mut self, page: DbPage);
    /// Take the pin only after verifying that it belongs to this pager.
    fn unref_page_one(&mut self, page: &mut Option<DbPage>) -> DbResult<()>;
    fn write(&mut self, page: &DbPage) -> DbResult<()>;
    fn dont_write(&mut self, page: &DbPage) -> DbResult<()>;
    fn move_page(&mut self, page: &DbPage, new_page: Pgno, is_commit: bool) -> DbResult<()>;
    fn page_refcount(&self, page: &DbPage) -> u64;
    /// Do not expose cached bytes if the pin or the pager snapshot is invalid.
    fn with_page_data(&self, page: &DbPage, read: &mut dyn FnMut(&[u8])) -> DbResult<()>;
    fn with_page_extra(&self, page: &DbPage, read: &mut dyn FnMut(&[u8])) -> DbResult<()>;
    fn page_count(&self) -> Pgno;

    fn begin(&mut self, exclusive: bool, journal_in_memory: bool) -> DbResult<()>;
    fn commit_phase_one(&mut self, super_journal: Option<&FileName>, no_sync: bool)
        -> DbResult<()>;
    fn exclusive_lock(&mut self) -> DbResult<()>;
    fn sync(&mut self, super_journal: Option<&FileName>) -> DbResult<()>;
    fn commit_phase_two(&mut self) -> DbResult<()>;
    fn rollback(&mut self) -> DbResult<()>;
    fn open_savepoints(&mut self, count: usize) -> DbResult<()>;
    fn savepoint(&mut self, op: SavepointOp, index: i32) -> DbResult<()>;
    fn shared_lock(&mut self) -> DbResult<()>;

    fn checkpoint(
        &mut self,
        mode: CheckpointMode,
        interrupt: &InterruptFlag,
    ) -> DbResult<CheckpointOutcome>;
    fn wal_supported(&self) -> bool;
    fn wal_callback(&mut self) -> u32;
    fn open_wal(&mut self) -> DbResult<bool>;
    /// Journal-mode transition, not connection close: must checkpoint the WAL.
    fn close_wal(&mut self, interrupt: &InterruptFlag) -> DbResult<()>;
    fn direct_read_ok(&mut self, page: Pgno) -> DbResult<bool>;
    fn is_readonly(&self) -> bool;
    fn data_version(&self) -> u32;
    fn memory_used(&self) -> i32;
    fn cache_stat(&mut self, event: PagerEvent, reset: bool) -> u32;
    fn filename(&self, null_if_memdb: bool) -> Option<&FileName>;
    /// Alternate pager implementations may not support shared filenames.
    fn filename_handle(&self) -> Option<Arc<PagerFilenames>> {
        None
    }
    /// Alternate pager implementations may not support file-control access.
    #[doc(hidden)]
    fn file_access(&self) -> Option<PagerFileAccess<'_>> {
        None
    }

    fn journal_io(&mut self, _id: PagerFileIdentity) -> Option<PagerIo<'_>> {
        None
    }
    fn file(&self) -> Option<&Mutex<OsFile>>;
    #[cfg(test)]
    fn journal_name(&self) -> Option<&FileName>;
    fn temp_space(&mut self) -> &mut [u8];
    fn is_memdb(&self) -> bool;
    fn clear_cache(&mut self) -> DbResult<()>;
    fn truncate_image(&mut self, pages: Pgno);
    fn lock_page(&self) -> Pgno;
}

pub(crate) use access::{dispatch_file_control, lock_database_file};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn super_journal_uses_page_containing_the_pending_byte() {
        assert_eq!(super_journal_page(NonZeroU32::new(512).unwrap()), 2_097_153);
        assert_eq!(super_journal_page(NonZeroU32::new(65_536).unwrap()), 16_385);
    }
}
pub(crate) mod access;
pub(crate) mod commit;
pub(crate) mod journal;
mod state;
