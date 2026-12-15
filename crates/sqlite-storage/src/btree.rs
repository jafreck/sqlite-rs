//! Opaque B-tree handles, payloads, and operation declarations.

#![forbid(unsafe_code)]

use crate::btmutex::{BtreeGuard, BtreeId, BtreeLocks, ConnectionId};
use crate::btreeint::{BtSharedState, BtreeState, CursorData, TableLockKind};
use crate::pager::{
    dispatch_file_control, lock_database_file, ClosePolicy, JournalFileIdentity, PagerFileAccess,
    PagerFileIdentity, PagerFilenames, PagerIo, Pgno, PAGER_MEMORY, PAGER_OMIT_JOURNAL,
};
use core::sqliteint::{
    BusyHandler, CheckpointMode, CheckpointOutcome, DbError, DbResult, FileName, InterruptFlag,
    KeyInfo, ResultCode, SavepointOp, Schema, UnpackedRecord, Value,
};
use std::cmp::Ordering;
use std::sync::{Arc, Mutex, Weak};
use vfs::os::{FileControl, OpenFlags, OsFile, Vfs};

pub use crate::btreeint::{BtShared, TransactionState};

pub const SQLITE_N_BTREE_META: usize = 16;
pub const SQLITE_DEFAULT_AUTOVACUUM: u8 = BTREE_AUTOVACUUM_NONE;
pub const BTREE_AUTOVACUUM_NONE: u8 = 0;
pub const BTREE_AUTOVACUUM_FULL: u8 = 1;
pub const BTREE_AUTOVACUUM_INCR: u8 = 2;

pub const BTREE_OMIT_JOURNAL: u8 = PAGER_OMIT_JOURNAL;
pub const BTREE_MEMORY: u8 = PAGER_MEMORY;
pub const BTREE_SINGLE: u8 = 4;
pub const BTREE_UNORDERED: u8 = 8;
pub const BTREE_INTKEY: u8 = 1;
pub const BTREE_BLOBKEY: u8 = 2;

pub const BTREE_FREE_PAGE_COUNT: usize = 0;
pub const BTREE_SCHEMA_VERSION: usize = 1;
pub const BTREE_FILE_FORMAT: usize = 2;
pub const BTREE_DEFAULT_CACHE_SIZE: usize = 3;
pub const BTREE_LARGEST_ROOT_PAGE: usize = 4;
pub const BTREE_TEXT_ENCODING: usize = 5;
pub const BTREE_USER_VERSION: usize = 6;
pub const BTREE_INCR_VACUUM: usize = 7;
pub const BTREE_APPLICATION_ID: usize = 8;
pub const BTREE_DATA_VERSION: usize = 15;

pub const BTREE_HINT_RANGE: u8 = 0;
pub const BTREE_HINT_TABLECURSOR: u8 = 1;
pub const BTREE_BULKLOAD: u8 = 0x01;
pub const BTREE_SEEK_EQ: u8 = 0x02;
pub const BTREE_WRCSR: u8 = 0x04;
pub const BTREE_FORDELETE: u8 = 0x08;
pub const BTREE_SAVEPOSITION: u8 = 0x02;
pub const BTREE_AUXDELETE: u8 = 0x04;
pub const BTREE_APPEND: u8 = 0x08;
pub const BTREE_PREFORMAT: u8 = 0x80;

pub enum BtreePayload<'a> {
    Table {
        rowid: i64,
        data: &'a [u8],
        zero_tail: usize,
    },
    Index {
        encoded_key: &'a [u8],
        unpacked_key: &'a [Value],
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransactionRequest {
    Read,
    Write,
    Exclusive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CursorPosition {
    Row,
    End,
}

#[derive(Clone, Copy)]
struct Binding {
    connection: ConnectionId,
    tree: BtreeId,
    sharable: bool,
}

impl Binding {
    fn enter(self, locks: &BtreeLocks) -> DbResult<BtreeGuard<'_>> {
        locks.enter_handle(self.connection, self.tree)
    }

    fn check(self, guard: &BtreeGuard<'_>) -> DbResult<()> {
        guard.check(self.connection, self.tree)
    }

    fn detach(self, locks: &mut BtreeLocks, closing: bool) -> DbResult<()> {
        if self.connection != locks.connection_id() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "B-tree belongs to another connection",
            ));
        }
        locks.detach(self.tree, closing)
    }
}

pub struct Btree {
    binding: Binding,
    pub(super) shared: Arc<BtShared>,
    pub(super) state: BtreeState,
}

enum PagerIoSource {
    Database(Option<Weak<Mutex<OsFile>>>),
    Journal(Weak<BtShared>),
}

/// A non-owning capability for a pager file slot. It does not keep a file open.
pub struct PagerIoHandle {
    id: PagerFileIdentity,
    source: PagerIoSource,
}

impl PagerIoHandle {
    pub fn identity(&self) -> PagerFileIdentity {
        self.id
    }

    pub fn with_file<T>(
        &self,
        run: impl FnOnce(Option<PagerIo<'_>>) -> DbResult<T>,
    ) -> DbResult<T> {
        match &self.source {
            PagerIoSource::Database(file) => match file.as_ref().and_then(Weak::upgrade) {
                Some(file) => {
                    let mut file = lock_database_file(&file)?;
                    run(Some(PagerIo::Disk(&mut file)))
                }
                None => run(None),
            },
            PagerIoSource::Journal(tree) => match tree.upgrade() {
                Some(tree) => tree
                    .state
                    .with_checked_out(|state| run(state.pager.journal_io(self.id))),
                None => run(None),
            },
        }
    }
}

/// Copied planning metadata. No schema, cursor, or pager guard escapes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BtreeReadView {
    pub transaction: TransactionState,
    pub page_count: Pgno,
}

impl Btree {
    /// Bind an already-open cache to a connection. Opening the pager and
    /// finding existing shared caches belong to the B-tree implementation.
    pub fn attach(locks: &mut BtreeLocks, shared: Arc<BtShared>) -> DbResult<Self> {
        let binding = Binding {
            connection: locks.connection_id(),
            tree: shared.id(),
            sharable: shared.sharable,
        };
        locks.attach(Arc::clone(&shared.gate), shared.sharable)?;
        Ok(Self {
            binding,
            shared,
            state: BtreeState::default(),
        })
    }

    pub fn enter<'a>(&self, locks: &'a BtreeLocks) -> DbResult<BtreeGuard<'a>> {
        self.binding.enter(locks)
    }

    pub fn id(&self) -> BtreeId {
        self.binding.tree
    }

    pub(super) fn connection_id(&self) -> ConnectionId {
        self.binding.connection
    }

    /// Return the original pager filename data without copying it or borrowing
    /// mutable B-tree state.
    pub fn pager_filenames(&self) -> DbResult<Arc<PagerFilenames>> {
        self.shared
            .filenames
            .clone()
            .ok_or_else(|| DbError::new(ResultCode::NOTFOUND, "pager has no shared filename data"))
    }

    /// Return the same VFS instance the pager uses, not the registry default.
    pub fn pager_vfs(&self, guard: &BtreeGuard<'_>) -> DbResult<Arc<dyn Vfs>> {
        self.with_pager_files(guard, |files| Arc::clone(files.vfs))
    }

    /// The database slot has an identity even if a temporary or in-memory
    /// database has not opened a VFS file.
    pub fn database_file_identity(&self, guard: &BtreeGuard<'_>) -> DbResult<PagerFileIdentity> {
        self.with_pager_files(guard, |files| files.database_id)
    }

    /// Query the byte length through the live database file's VFS.
    /// Returns `None` if the pager has no open database file.
    pub fn database_file_size(&self, guard: &BtreeGuard<'_>) -> DbResult<Option<u64>> {
        let file = self.with_pager_files(guard, |files| files.database_file.cloned())?;
        file.as_deref()
            .map(|file| lock_database_file(file)?.file_size())
            .transpose()
    }

    /// The journal slot SQLite would return now: the live WAL if open,
    /// otherwise the rollback slot (even if it is unopened).
    pub fn journal_file_identity(&self, guard: &BtreeGuard<'_>) -> DbResult<JournalFileIdentity> {
        self.with_pager_files(guard, |files| files.journal_id)
    }

    pub fn pager_io_handle(
        &self,
        guard: &BtreeGuard<'_>,
        journal: bool,
    ) -> DbResult<PagerIoHandle> {
        self.with_pager_files(guard, |files| {
            if journal {
                let id = match files.journal_id {
                    JournalFileIdentity::Rollback { id, .. } | JournalFileIdentity::Wal(id) => id,
                };
                PagerIoHandle {
                    id,
                    source: PagerIoSource::Journal(Arc::downgrade(&self.shared)),
                }
            } else {
                PagerIoHandle {
                    id: files.database_id,
                    source: PagerIoSource::Database(files.database_file.map(Arc::downgrade)),
                }
            }
        })
    }

    /// Delegate an xFileControl to the database file, or return NOTFOUND if
    /// the file is unopened. The callback retains logical B-tree admission
    /// but can reenter metadata access. Recursive control of the same file
    /// cannot take a second mutable borrow and returns LOCKED.
    pub fn file_control(&self, guard: &BtreeGuard<'_>, control: FileControl<'_>) -> DbResult<()> {
        self.file_control_impl(guard, control, None)
    }

    /// Like `file_control`, with the admitted connection's busy handler
    /// available to the VFS. Preserve the retry count across the control.
    pub fn file_control_with_busy(
        &self,
        guard: &BtreeGuard<'_>,
        control: FileControl<'_>,
        busy: &mut BusyHandler,
    ) -> DbResult<()> {
        self.file_control_impl(guard, control, Some(busy))
    }

    fn file_control_impl(
        &self,
        guard: &BtreeGuard<'_>,
        control: FileControl<'_>,
        busy: Option<&mut BusyHandler>,
    ) -> DbResult<()> {
        let file = self
            .with_pager_files(guard, |files| files.database_file.cloned())?
            .ok_or_else(|| DbError::new(ResultCode::NOTFOUND, "no VFS file methods"))?;
        let dispatch = || dispatch_file_control(&file, control);
        match busy {
            Some(busy) => self.shared.busy.with_handler(busy, true, dispatch),
            None => dispatch(),
        }
    }

    fn with_pager_files<T>(
        &self,
        guard: &BtreeGuard<'_>,
        read: impl FnOnce(PagerFileAccess<'_>) -> T,
    ) -> DbResult<T> {
        self.binding.check(guard)?;
        let state = self.shared.state.lock()?;
        state
            .pager
            .file_access()
            .map(read)
            .ok_or_else(|| DbError::new(ResultCode::NOTFOUND, "pager has no file-control access"))
    }

    pub fn read_view(&self, guard: &BtreeGuard<'_>) -> DbResult<BtreeReadView> {
        self.binding.check(guard)?;
        let transaction = self.state.transaction;
        let state = self.shared.state.lock()?;
        state.check_transaction(transaction);
        Ok(BtreeReadView {
            transaction,
            page_count: state.page_count,
        })
    }
}

pub struct BtCursor {
    binding: Binding,
    pub(super) data: Arc<Mutex<CursorData>>,
}

impl BtSharedState {
    /// Bind an initialized cursor and register it while the owning tree is
    /// admitted. The storage caller holds the tree's short shared-state lock.
    pub fn bind_cursor(
        &mut self,
        tree: &Btree,
        guard: &BtreeGuard<'_>,
        data: CursorData,
    ) -> DbResult<BtCursor> {
        tree.binding.check(guard)?;
        let data = Arc::new(Mutex::new(data));
        self.register_cursor(Arc::downgrade(&data))?;
        Ok(BtCursor {
            binding: tree.binding,
            data,
        })
    }
}

impl BtCursor {
    pub fn enter<'a>(&self, locks: &'a BtreeLocks) -> DbResult<BtreeGuard<'a>> {
        self.binding.enter(locks)
    }

    pub fn tree_id(&self) -> BtreeId {
        self.binding.tree
    }

    pub fn root_page(&self, guard: &BtreeGuard<'_>) -> DbResult<Pgno> {
        self.binding.check(guard)?;
        Ok(self.data.lock().expect("B-tree cursor lock").root)
    }
}

/// Operations defined out of line by the B-tree implementation.
pub trait BtreeOperations {
    fn open(
        locks: &mut BtreeLocks,
        vfs: Arc<dyn Vfs>,
        filename: Option<&FileName>,
        flags: u8,
        vfs_flags: OpenFlags,
    ) -> DbResult<Btree>;
    /// If this releases the last shared-cache handle, pass the closing
    /// connection's policy to the pager.
    fn close(
        &mut self,
        locks: &mut BtreeLocks,
        tree: Btree,
        policy: ClosePolicy,
        interrupt: &InterruptFlag,
    ) -> DbResult<()>;
    fn set_cache_size(&mut self, tree: &mut Btree, pages: i32) -> DbResult<()>;
    fn set_spill_size(&mut self, tree: &mut Btree, pages: i32) -> DbResult<()>;
    fn set_mmap_limit(&mut self, tree: &mut Btree, bytes: i64) -> DbResult<()>;
    fn set_pager_flags(&mut self, tree: &mut Btree, flags: u8) -> DbResult<()>;
    fn set_page_size(
        &mut self,
        tree: &mut Btree,
        bytes: u32,
        reserve: Option<u8>,
        fixed: bool,
    ) -> DbResult<()>;
    fn page_size(&self, tree: &Btree) -> u32;
    fn max_page_count(&mut self, tree: &mut Btree, limit: Option<Pgno>) -> Pgno;
    fn last_page(&self, tree: &Btree) -> Pgno;
    fn secure_delete(&mut self, tree: &mut Btree, mode: Option<u8>) -> u8;
    fn requested_reserve(&self, tree: &Btree) -> u8;
    fn reserve_no_mutex(&self, tree: &Btree) -> u8;
    fn set_auto_vacuum(&mut self, tree: &mut Btree, mode: u8) -> DbResult<()>;
    fn auto_vacuum(&self, tree: &Btree) -> u8;
    fn begin_transaction(
        &mut self,
        tree: &mut Btree,
        mode: TransactionRequest,
        schema_version: Option<&mut u32>,
    ) -> DbResult<()>;
    fn commit_phase_one(
        &mut self,
        tree: &mut Btree,
        super_journal: Option<&FileName>,
    ) -> DbResult<()>;
    fn commit_phase_two(&mut self, tree: &mut Btree, cleanup: bool) -> DbResult<()>;
    fn commit(&mut self, tree: &mut Btree) -> DbResult<()>;
    fn rollback(
        &mut self,
        tree: &mut Btree,
        trip_code: ResultCode,
        write_only: bool,
    ) -> DbResult<()>;
    fn begin_statement(&mut self, tree: &mut Btree, savepoint: usize) -> DbResult<()>;
    fn create_table(&mut self, tree: &mut Btree, flags: u8) -> DbResult<Pgno>;
    fn transaction_state(&self, tree: &Btree) -> TransactionState;
    fn is_in_backup(&self, tree: &Btree) -> bool;
    fn with_schema<T>(
        &mut self,
        tree: &mut Btree,
        use_schema: impl FnOnce(&mut Schema) -> T,
    ) -> DbResult<T>;
    fn schema_locked(&self, tree: &Btree) -> DbResult<()>;
    fn lock_table(&mut self, tree: &mut Btree, table: Pgno, kind: TableLockKind) -> DbResult<()>;
    fn savepoint(&mut self, tree: &mut Btree, op: SavepointOp, index: i32) -> DbResult<()>;
    fn checkpoint(
        &mut self,
        tree: &mut Btree,
        mode: CheckpointMode,
        interrupt: &InterruptFlag,
    ) -> DbResult<CheckpointOutcome>;
    fn filename(&self, tree: &Btree) -> Option<FileName>;
    fn journal_name(&self, tree: &Btree) -> Option<FileName>;
    fn incremental_vacuum(&mut self, tree: &mut Btree) -> DbResult<bool>;
    fn drop_table(&mut self, tree: &mut Btree, root: Pgno) -> DbResult<Option<Pgno>>;
    fn clear_table(
        &mut self,
        tree: &mut Btree,
        root: Pgno,
        count: Option<&mut i64>,
    ) -> DbResult<()>;
    fn trip_all_cursors(
        &mut self,
        tree: &mut Btree,
        code: ResultCode,
        write_only: bool,
    ) -> DbResult<()>;
    fn get_meta(&self, tree: &Btree, index: usize) -> DbResult<u32>;
    fn update_meta(&mut self, tree: &mut Btree, index: usize, value: u32) -> DbResult<()>;
    fn new_database(&mut self, tree: &mut Btree) -> DbResult<()>;
    fn integrity_check(
        &mut self,
        tree: &mut Btree,
        roots: &[Pgno],
        counts: &mut [Value],
        max_errors: i32,
        interrupt: &InterruptFlag,
        message: &mut Vec<u8>,
    ) -> DbResult<i32>;
    fn set_version(&mut self, tree: &mut Btree, version: u8) -> DbResult<()>;
    fn is_readonly(&self, tree: &Btree) -> bool;
    fn header_size(&self) -> usize;
    fn seek_count(&self, tree: &mut Btree) -> u64;
    fn clear_cache(&mut self, tree: &mut Btree) -> DbResult<()>;
    fn is_sharable(&self, tree: &Btree) -> bool;
    fn connection_count(&self, tree: &Btree) -> usize;
}

/// The backup implementation owns the B-tree file copy operation.
pub trait BtreeBackup {
    fn copy_file(&mut self, destination: &mut Btree, source: &mut Btree) -> DbResult<()>;
}

/// Operations defined out of line on B-tree cursors.
pub trait CursorOperations {
    type ValidCursorMarker;

    fn open_cursor(
        &mut self,
        tree: &Btree,
        root: Pgno,
        write_flags: u8,
        key: Option<Arc<KeyInfo>>,
    ) -> DbResult<BtCursor>;
    fn fake_valid_cursor(&self) -> Self::ValidCursorMarker;
    fn cursor_size(&self) -> usize;
    fn zero_cursor(&self, cursor: &mut CursorData);
    fn set_hint_flags(&mut self, cursor: &mut BtCursor, flags: u8);
    fn close_cursor(&mut self, cursor: BtCursor) -> DbResult<()>;
    fn clear_table_of_cursor(&mut self, cursor: &mut BtCursor) -> DbResult<()>;
    fn seek_table(
        &mut self,
        cursor: &mut BtCursor,
        rowid: i64,
        bias_right: bool,
    ) -> DbResult<Ordering>;
    fn seek_index(
        &mut self,
        cursor: &mut BtCursor,
        key: &mut UnpackedRecord<'_>,
    ) -> DbResult<Ordering>;
    fn has_moved(&self, cursor: &BtCursor) -> bool;
    fn restore(&mut self, cursor: &mut BtCursor) -> DbResult<bool>;
    fn delete(&mut self, cursor: &mut BtCursor, flags: u8) -> DbResult<()>;
    fn insert(
        &mut self,
        cursor: &mut BtCursor,
        payload: &BtreePayload<'_>,
        flags: u8,
        seek: Ordering,
    ) -> DbResult<()>;
    fn first(&mut self, cursor: &mut BtCursor) -> DbResult<CursorPosition>;
    fn is_empty(&mut self, cursor: &mut BtCursor) -> DbResult<bool>;
    fn last(&mut self, cursor: &mut BtCursor) -> DbResult<CursorPosition>;
    fn next(&mut self, cursor: &mut BtCursor, flags: u8) -> DbResult<CursorPosition>;
    fn previous(&mut self, cursor: &mut BtCursor, flags: u8) -> DbResult<CursorPosition>;
    fn eof(&self, cursor: &BtCursor) -> bool;
    fn integer_key(&self, cursor: &BtCursor) -> i64;
    fn pin(&mut self, cursor: &mut BtCursor);
    fn unpin(&mut self, cursor: &mut BtCursor);
    fn offset(&self, cursor: &BtCursor) -> u64;
    fn read_payload(
        &mut self,
        cursor: &mut BtCursor,
        offset: u32,
        output: &mut [u8],
    ) -> DbResult<()>;
    fn with_local_payload<T>(
        &mut self,
        cursor: &mut BtCursor,
        use_payload: impl FnOnce(&[u8]) -> T,
    ) -> DbResult<T>;
    fn payload_size(&self, cursor: &BtCursor) -> u32;
    fn max_record_size(&self, cursor: &BtCursor) -> i64;
    fn row_count_estimate(&self, cursor: &BtCursor) -> i64;
    fn read_payload_checked(
        &mut self,
        cursor: &mut BtCursor,
        offset: u32,
        output: &mut [u8],
    ) -> DbResult<()>;
    fn write_payload(&mut self, cursor: &mut BtCursor, offset: u32, input: &[u8]) -> DbResult<()>;
    fn mark_incremental_blob(&mut self, cursor: &mut BtCursor);
    fn clear(&mut self, cursor: &mut BtCursor);
    fn has_hint(&self, cursor: &BtCursor, mask: u8) -> bool;
    fn is_valid(&self, cursor: &BtCursor) -> bool;
    fn count(&mut self, cursor: &mut BtCursor, interrupt: &InterruptFlag) -> DbResult<i64>;
    fn transfer_row(
        &mut self,
        destination: &mut BtCursor,
        source: &mut BtCursor,
        rowid: i64,
    ) -> DbResult<()>;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btmutex::BtreeMutex;

    #[test]
    fn rejected_detach_leaves_the_original_attachment_available_for_retry() {
        let mut owner = BtreeLocks::default();
        let mut other = BtreeLocks::default();
        let gate = Arc::new(BtreeMutex::default());
        let binding = Binding {
            connection: owner.connection_id(),
            tree: gate.id(),
            sharable: true,
        };
        owner.attach(Arc::clone(&gate), true).unwrap();
        other.attach(Arc::clone(&gate), true).unwrap();

        assert_eq!(
            binding.detach(&mut other, false).unwrap_err().code,
            ResultCode::MISUSE
        );
        drop(binding.enter(&owner).unwrap());
        binding.detach(&mut owner, false).unwrap();
        assert!(binding.enter(&owner).is_err());
        owner.attach(gate, true).unwrap();
    }
}
pub mod balance;
pub mod cursor;
pub mod mutation;
pub mod page;
pub mod transaction;

pub use mutation::checkpoint_with_busy;
pub use transaction::{flush_cache, shrink_cache};
