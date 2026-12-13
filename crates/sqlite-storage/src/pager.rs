//! Pager flags, page handles, and the contract for the pager implementation.

#![forbid(unsafe_code)]

use core::global::SQLITE3_PENDING_BYTE;
use core::sqliteint::{
    BackupObserver, BusyHandler, CheckpointMode, CheckpointOutcome, DbResult, FileName,
    InterruptFlag, SavepointOp,
};
use core::status::PagerEvent;
use std::num::NonZeroU32;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Arc, Mutex};
use vfs::os::{OpenFlags, OsFile, Vfs};

use crate::wal::WalCloseMode;

pub use crate::pcache::PagePin as DbPage;
pub use commit::JournalHandle;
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

pub type PageReinitializer = Box<dyn FnMut(&DbPage) + Send>;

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
pub trait Pager: Send {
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
    fn set_busy_handler(&mut self, busy: BusyHandler);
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
    fn reference(&mut self, page: &DbPage) -> DbPage;
    fn unref(&mut self, page: Option<DbPage>);
    fn unref_not_null(&mut self, page: DbPage);
    fn unref_page_one(&mut self, page: DbPage);
    fn write(&mut self, page: &DbPage) -> DbResult<()>;
    fn dont_write(&mut self, page: &DbPage);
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
    fn filename(&self, null_if_memdb: bool) -> Option<&FileName>;
    fn vfs(&self) -> &dyn Vfs;
    fn file(&self) -> Option<&Mutex<OsFile>>;
    fn journal_file(&mut self) -> JournalHandle<'_>;
    fn journal_name(&self) -> Option<&FileName>;
    fn temp_space(&mut self) -> &mut [u8];
    fn is_memdb(&self) -> bool;
    fn cache_stat(&mut self, event: PagerEvent, reset: bool, total: &mut u64);
    fn clear_cache(&mut self) -> DbResult<()>;
    fn sector_size(file: Option<&OsFile>) -> u32
    where
        Self: Sized;
    fn truncate_image(&mut self, pages: Pgno);
    fn rekey(&mut self, page: &DbPage, number: Pgno, flags: u16) -> DbResult<()>;
    fn lock_page(&self) -> Pgno;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn super_journal_uses_page_containing_the_pending_byte() {
        assert_eq!(super_journal_page(NonZeroU32::new(512).unwrap()), 2_097_153);
        assert_eq!(super_journal_page(NonZeroU32::new(65_536).unwrap()), 16_385);
    }
}
pub mod access;
pub mod commit;
pub mod journal;
mod state;
