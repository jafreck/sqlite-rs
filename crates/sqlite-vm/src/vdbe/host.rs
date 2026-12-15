use std::{borrow::Cow, num::NonZeroU32};

use core::malloc::ConnectionMemory;
use core::sqliteint::{
    BusyHandler, CheckpointMode, CheckpointOutcome, ConflictAction, DbError, DbId, DbMask,
    DbResult, Encoding, FuncDef, FunctionContext, FunctionValue, InterruptFlag, ResolvedCollation,
    ResultCode, SavepointOp, Schema, Table, TableId, Value, VirtualTableId,
};
use core::vdbemem::FunctionHost;
use storage::btmutex::{BtreeGuard, BtreeId};
use storage::btree::{mutation, BtCursor, Btree, BtreePayload};

use crate::exec::exit::AbortError;
use crate::exec::sorter_index_schema::{IndexAccess, SorterIndexSchemaHost};
use crate::program::invalid;
use crate::vdbeint::{IndexSorterCursor, SorterHost};
use crate::{Mem, Opcode, Pc, Program, Register, VmState};

use super::TransactionCursorServices;

/// Host-assigned cursor identity, not an address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VirtualCursorId(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BtreeSource {
    Database(DbId),
    Transient(BtreeId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VirtualTransaction {
    Begin(Option<VirtualTableId>),
    Sync,
    Commit,
    Rollback,
    Savepoint { operation: SavepointOp, index: i32 },
}

pub trait SorterCursor {
    fn write(&mut self, record: &Mem<'_>) -> DbResult<()>;
    /// Returns true if positioned on the first row, or false if empty.
    fn rewind(&mut self) -> DbResult<bool>;
    /// Returns true if positioned on another row, or false at EOF.
    fn next(&mut self) -> DbResult<bool>;
    fn row_key(&mut self, destination: &mut Mem<'_>) -> DbResult<()>;
    fn reset(&mut self);
    fn close(self: Box<Self>) -> DbResult<()>;
}

pub enum VmCursor {
    Btree {
        source: BtreeSource,
        cursor: BtCursor,
    },
    Virtual {
        table: VirtualTableId,
        cursor: VirtualCursorId,
    },
    Sorter(Box<dyn IndexSorterCursor>),
    Pseudo {
        record: Option<Register>,
        columns: u32,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct VmSite {
    pub pc: Pc,
    pub opcode: Opcode,
    pub frame_depth: usize,
}

pub enum Trace<'a> {
    Statement(&'a [u8]),
    Row(VmSite),
}

pub struct HaltContext<'a> {
    pub program: &'a Program,
    pub error: Option<&'a DbError>,
    pub action: ConflictAction,
    pub statement_journal: Option<NonZeroU32>,
    pub changes: i64,
}

pub enum HaltOutcome {
    Complete,
    /// Exact SQLITE_BUSY on a read-only program. The host leaves the journal open.
    Retry(DbError),
    /// Like `Retry`, but the error carries a diagnostic imported from xSync.
    RetryWithMessage(DbError),
    /// The finalization result supersedes the incoming statement result.
    /// This includes a statement-savepoint close error after SQLITE_CONSTRAINT.
    ReplaceError(DbError),
    /// Replace the result code, using this error's text only as a fallback.
    ReplaceErrorPreservingMessage(DbError),
    /// Import a statement diagnostic without changing the result code.
    ReplaceMessage(Cow<'static, [u8]>),
    /// Cleanup failed, but must not displace an existing statement error.
    CleanupError(DbError),
}

/// Finalization left the statement active with a non-BUSY error.
pub struct NonterminalError {
    pub error: DbError,
    pub action: ConflictAction,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TriggerCounters {
    pub last_rowid: i64,
    /// The connection's last statement change count, not this VM's count.
    pub changes: i64,
}

/// Expansion is supplied by the trace module, not by the execution loop.
pub trait SqlExpander {
    fn expand_sql(&self, statement: &VmState, sql: &[u8]) -> DbResult<Vec<u8>>;
}

pub type ProgressHook<'a> = (NonZeroU32, &'a mut dyn FnMut() -> bool);
pub type LockedRun<'a> = dyn FnMut(&mut dyn VmHost) + 'a;
pub type FinalizationRun<'a> = dyn FnMut(&mut dyn VmFinalizationHost) + 'a;

/// Terminal cleanup for a statement whose ordinary reset did not complete.
/// The connection may not defer either operation back to the consuming VM.
pub trait VmFinalizationHost: VmHost {
    /// Run once under ordered admission. Unlike normal execution, cleanup
    /// must obtain admission even when normal admission has failed.
    fn with_finalization_locks(&mut self, mask: DbMask, run: &mut FinalizationRun<'_>);

    /// Take ownership of a cursor whose xClose could not be invoked. Close it
    /// under the required admission; xClose's own result is not an error.
    fn dispose_virtual_cursor(&mut self, cursor: VirtualCursorId);

    /// Roll back outstanding statement effects, consume the journal token,
    /// and retire the active statement even if the rollback reports an error.
    fn discard_statement(&mut self, halt: HaltContext<'_>) -> DbResult<()>;
}

pub type FunctionServices<'a> = (
    Option<ResolvedCollation<'a>>,
    Option<&'a mut dyn FunctionHost>,
    Option<&'a mut dyn FnMut() -> Option<i64>>,
);

pub type VirtualInRun<'a> =
    dyn FnMut(&mut dyn VmHost, &Mem<'static>, bool, &mut Mem<'static>) -> DbResult<bool> + 'a;

pub type TransactionCursorRun<'a> = dyn FnMut(&mut dyn TransactionCursorHost) -> DbResult<()> + 'a;

/// Connection services for transaction and cursor opcodes.
pub trait TransactionCursorHost: VmHost {
    /// Lend the additional services available in the current connection scope.
    fn transaction_cursor_services(&mut self) -> DbResult<&mut dyn TransactionCursorServices> {
        Err(missing("transaction/cursor services"))
    }

    /// Admit the requested trees in storage lock order, preserving any
    /// admission already held. Lend the capability from the admitted host.
    fn with_transaction_btree_locks(
        &mut self,
        mask: DbMask,
        run: &mut TransactionCursorRun<'_>,
    ) -> DbResult<()> {
        with_ordered_btree_locks(self, mask, |host| run(host.transaction_cursor_host()?))
    }
}

/// Connection services only. Registers, cursor slots and continuations belong to the VM.
pub trait VmHost {
    fn interrupt_flag(&self) -> &InterruptFlag;

    /// Return the connection's shared allocator, including its lookaside and OOM state.
    fn connection_memory(&self) -> Option<ConnectionMemory> {
        None
    }

    /// Capture the VFS system error before any cursor or transaction cleanup.
    fn capture_system_error(&mut self, _code: ResultCode) {}

    fn report_corrupt_filesystem(&mut self) {}

    /// Mark the connection corrupt-readonly if halt left a transaction open.
    fn protect_corrupt_transaction(&mut self) {}

    fn make_cell(&self) -> Mem<'static> {
        Mem::default()
    }

    fn register_encoding(&self) -> Encoding {
        Encoding::Utf8
    }

    /// Only immediate expiry prevents an executing statement from type-checking.
    fn typecheck_expired(&self) -> bool {
        false
    }

    fn strict_table(&self, _table: TableId) -> DbResult<&Table> {
        Err(missing("strict table lookup"))
    }

    fn resolve_collation(
        &mut self,
        _name: &[u8],
        _encoding: Encoding,
    ) -> DbResult<ResolvedCollation<'_>> {
        Err(missing("collation resolution"))
    }

    fn reset_busy_count(&mut self) {}

    fn once_reset_threshold(&self) -> i32 {
        0x7fff_fffe
    }

    fn progress_hook(&mut self) -> Option<ProgressHook<'_>> {
        None
    }

    fn progress_interval(&mut self) -> Option<NonZeroU32> {
        self.progress_hook().map(|(interval, _)| interval)
    }

    fn invoke_progress(&mut self) -> Option<(NonZeroU32, bool)> {
        let (interval, callback) = self.progress_hook()?;
        Some((interval, callback()))
    }

    /// Enter the selected trees in storage lock order, invoke `run` once with
    /// a scoped host, and release admission before returning. Acquisition
    /// errors must be returned before invoking `run`.
    fn with_btree_locks(&mut self, _mask: DbMask, _run: &mut LockedRun<'_>) -> DbResult<()> {
        Err(missing("B-tree lock scope"))
    }

    /// Borrow transaction and cursor services for this host's current scope.
    fn transaction_cursor_host(&mut self) -> DbResult<&mut dyn TransactionCursorHost> {
        Err(missing("transaction/cursor services"))
    }

    /// Borrow the sorter factory for the current connection scope.
    fn sorter_host(&mut self) -> DbResult<&mut dyn SorterHost> {
        Err(missing("sorter services"))
    }

    fn sorter_index_schema_host(&mut self) -> DbResult<&mut dyn SorterIndexSchemaHost> {
        Err(missing("sorter/index/schema services"))
    }

    /// Open a private, delete-on-close B-tree in a write transaction.
    /// `flags` contains the B-tree flags from the opcode, in addition to the
    /// implicit single-tree and omit-journal flags. The VM opens the root cursor.
    fn open_transient_btree(&mut self, _flags: u8) -> DbResult<BtreeId> {
        Err(missing("transient B-tree open"))
    }

    /// Admit a source not already in the opcode's lock scope, including a
    /// private tree returned by `open_transient_btree`. As with the statement
    /// lock scope, invoke `run` once and do not hold reentrant data guards.
    fn with_btree_source(
        &mut self,
        _source: BtreeSource,
        _run: &mut LockedRun<'_>,
    ) -> DbResult<()> {
        Err(missing("B-tree source lock scope"))
    }

    /// Look up a tree and its admission in the current scope.
    fn btree(&mut self, _source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
        Err(missing("B-tree access"))
    }

    /// Lend the tree, its current admission, and the connection's registered busy handler.
    /// Return `None` for the handler only when no callback is registered; hosts that
    /// cannot lend this capability return the missing-capability error.
    fn btree_with_busy(
        &mut self,
        _source: BtreeSource,
    ) -> DbResult<(&mut Btree, &BtreeGuard<'_>, Option<&mut BusyHandler>)> {
        Err(missing("B-tree access with busy handler"))
    }

    /// Insert under the current admission. Hosts with a registered busy handler
    /// must lend it for the pager operation.
    fn insert_table_row(
        &mut self,
        source: BtreeSource,
        cursor: &mut BtCursor,
        payload: &BtreePayload<'_>,
        hint: mutation::InsertHint,
    ) -> DbResult<()> {
        let (tree, guard) = self.btree(source)?;
        mutation::insert(tree, guard, cursor, payload, hint, None)
    }

    /// Delete under the current admission. Hosts with a registered busy handler
    /// must lend it for the pager operation.
    fn delete_table_row(
        &mut self,
        source: BtreeSource,
        cursor: &mut BtCursor,
        flags: u8,
    ) -> DbResult<()> {
        let (tree, guard) = self.btree(source)?;
        mutation::delete(tree, guard, cursor, flags, None)
    }

    /// Access an index and its record callbacks in the current B-tree scope.
    fn column_index_access(&mut self, source: BtreeSource) -> DbResult<IndexAccess<'_>> {
        self.sorter_index_schema_host()?.index_access(source)
    }

    /// Dispose of a private tree if its first cursor could not be opened.
    fn close_transient_btree(&mut self, _tree: BtreeId) -> DbResult<()> {
        Err(missing("transient B-tree close"))
    }

    /// Takes ownership of the cursor even on error. The host also closes the
    /// transient tree when its last cursor closes.
    fn close_btree_cursor(&mut self, _source: BtreeSource, _cursor: BtCursor) -> DbResult<()> {
        Err(missing("B-tree cursor close"))
    }

    /// `None` selects all databases in attachment order. Keep the first selected
    /// database's frame counts (even when absent), continue past BUSY, and
    /// return the first hard error, if any, instead of a BUSY outcome.
    fn checkpoint_database(
        &mut self,
        _db: Option<DbId>,
        _mode: CheckpointMode,
    ) -> DbResult<CheckpointOutcome> {
        Err(missing("database checkpoint"))
    }

    fn vacuum_database(&mut self, _db: DbId, _destination: Option<&Mem<'static>>) -> DbResult<()> {
        Err(missing("database vacuum"))
    }

    /// Change both header version bytes using the admitted B-tree and the
    /// connection's normal begin-transaction options.
    fn set_journal_file_version(&mut self, _db: DbId, _version: u8) -> DbResult<()> {
        Err(missing("journal file version change"))
    }

    /// Whether shared-cache reads may bypass table read locks. Off by default.
    fn read_uncommitted(&self) -> bool {
        false
    }

    /// Expire the current statement or all prepared statements. Deferred
    /// expiry allows running statements to finish.
    fn expire_statements(&mut self, _current_only: bool, _deferred: bool) -> DbResult<()> {
        Err(missing("statement expiry"))
    }

    // Virtual-table methods may reenter the connection. Keep required
    // admission, but do not hold mutable connection-data guards in callbacks.
    fn virtual_create(&mut self, _db: DbId, _name: &[u8]) -> DbResult<()> {
        Err(missing("virtual table create"))
    }

    /// Reject an active schema parse and restore the destroy state on return.
    fn virtual_destroy(&mut self, _db: DbId, _name: &[u8]) -> DbResult<()> {
        Err(missing("virtual table destroy"))
    }

    /// Scope legacy-alter mode to xRename and clear the current statement's
    /// expiry after the callback, including when xRename fails.
    fn virtual_rename(&mut self, _table: VirtualTableId, _name: &[u8]) -> DbResult<()> {
        Err(missing("virtual table rename"))
    }

    /// Return the xIntegrity report, if any, separately from callback errors.
    fn virtual_integrity(
        &mut self,
        _db: DbId,
        _table: TableId,
        _flags: i32,
    ) -> DbResult<Option<Vec<u8>>> {
        Err(missing("virtual table integrity check"))
    }

    /// Scope the conflict action to xUpdate. Return constraint support and
    /// the callback's result separately from errors setting up the call.
    /// A code-only failure does not replace a pending statement message.
    fn virtual_update(
        &mut self,
        _table: VirtualTableId,
        _args: &mut [Mem<'static>],
        _conflict: ConflictAction,
    ) -> DbResult<(bool, Result<i64, AbortError>)> {
        Err(missing("virtual table update"))
    }

    fn open_virtual_cursor(&mut self, _table: VirtualTableId) -> DbResult<VirtualCursorId> {
        Err(missing("virtual cursor open"))
    }

    fn virtual_filter(
        &mut self,
        _cursor: VirtualCursorId,
        _index: i32,
        _plan: Option<&[u8]>,
        _args: &mut [Mem<'static>],
    ) -> DbResult<()> {
        Err(missing("virtual cursor filter"))
    }

    /// Run xFilter with scoped IN-list access. Invoke `in_value` with the
    /// current host scope and argument, `true` for first or `false` for next,
    /// and a result cell; `false` from the accessor means end of the list.
    fn virtual_filter_with_in(
        &mut self,
        _cursor: VirtualCursorId,
        _index: i32,
        _plan: Option<&[u8]>,
        _args: &mut [Mem<'static>],
        _in_value: &mut VirtualInRun<'_>,
    ) -> DbResult<()> {
        Err(missing("virtual cursor filter with IN-list access"))
    }

    /// Run xColumn with the requested no-change mode and write its SQL result.
    /// The VM has already prepared the output cell; do not clear it before
    /// entering xColumn, since doing so would discard the no-change marker.
    fn virtual_column(
        &mut self,
        _cursor: VirtualCursorId,
        _column: i32,
        _no_change: bool,
        _output: &mut Mem<'static>,
    ) -> DbResult<()> {
        Err(missing("virtual cursor column"))
    }

    fn virtual_next(&mut self, _cursor: VirtualCursorId) -> DbResult<()> {
        Err(missing("virtual cursor next"))
    }

    fn virtual_eof(&mut self, _cursor: VirtualCursorId) -> DbResult<bool> {
        Err(missing("virtual cursor EOF"))
    }

    fn virtual_rowid(&mut self, _cursor: VirtualCursorId) -> DbResult<i64> {
        Err(missing("virtual cursor rowid"))
    }

    fn close_virtual_cursor(&mut self, cursor: VirtualCursorId) -> DbResult<()> {
        self.close_virtual_cursor_with_status(cursor).map(drop)
    }

    /// Return `Ok(status)` once xClose consumes the cursor, even for a non-OK status.
    /// Return `Err` only if cleanup could not run and the cursor remains owned.
    /// VM cleanup always uses this method, not the legacy convenience method.
    fn close_virtual_cursor_with_status(
        &mut self,
        _cursor: VirtualCursorId,
    ) -> DbResult<ResultCode> {
        Err(missing("virtual cursor close with status"))
    }

    fn trigger_counters(&self) -> TriggerCounters;

    /// Set the connection's last change count and add to its total changes.
    /// A successful trigger publishes before its cursors close; restoring
    /// saved counters afterward must not undo the increase to the total.
    fn publish_trigger_changes(&mut self, changes: i64);

    fn restore_trigger_counters(&mut self, counters: TriggerCounters);

    /// Finalize connection effects after the VM has closed its cursors.
    /// Only a retryable commit lock failure returns a retry outcome.
    /// A saved BUSY in `halt.error` is an error to finalize, not a new commit.
    /// All outcomes except `Retry` consume the statement journal.
    fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome;

    /// Finalize after cursor cleanup, or suspend with a non-BUSY error such
    /// as a deferred foreign-key violation. On suspension the host must leave
    /// the statement journal open. Reset passes the saved error and action
    /// back for finalization; a step retries at the halt position.
    fn finalize_statement(
        &mut self,
        halt: HaltContext<'_>,
    ) -> Result<HaltOutcome, NonterminalError> {
        Ok(self.finish_statement(halt))
    }

    /// Always consumes the journal token, even when release fails.
    fn release_statement_journal(&mut self, _statement: NonZeroU32) -> DbResult<()> {
        Err(missing("statement journal release"))
    }

    fn schema(&self, _db: DbId) -> DbResult<&Schema> {
        Err(missing("schema lookup"))
    }

    fn reset_schema(&mut self, _db: DbId) -> DbResult<()> {
        Err(missing("schema reset"))
    }

    fn nested_sql(&mut self, _db: DbId, _sql: &[u8]) -> DbResult<()> {
        Err(missing("nested SQL"))
    }

    fn function_context(&mut self) -> DbResult<&mut dyn FunctionContext> {
        Err(missing("function context"))
    }

    fn random_bytes(&mut self, output: &mut [u8]) -> DbResult<()> {
        self.function_context()?.random_bytes(output)
    }

    /// Invoke an internal scalar in the VM's current admission scope.
    /// `Ok(None)` delegates to the registered callback; `Ok(Some(Value::Null))` returns SQL NULL.
    fn invoke_internal_scalar(
        &mut self,
        _function: &FuncDef,
        _args: &[FunctionValue<'_>],
    ) -> DbResult<Option<Value>> {
        Ok(None)
    }

    /// Lend the requested collation and any live function and VFS clock
    /// services together. The VM caches the clock value for this execution entry.
    fn function_services(
        &mut self,
        collation: Option<(&[u8], Encoding)>,
    ) -> DbResult<FunctionServices<'_>> {
        let collation = collation
            .map(|(name, encoding)| self.resolve_collation(name, encoding))
            .transpose()?;
        Ok((collation, None, None))
    }

    fn invoke_scoped_function(&mut self, _call: &mut dyn FnMut() -> DbResult<()>) -> DbResult<()> {
        Err(missing("scoped function invocation"))
    }

    fn invoke_load_extension(&mut self, _args: &[FunctionValue<'_>]) -> DbResult<()> {
        Err(missing("SQL extension loading"))
    }

    fn virtual_transaction(&mut self, _effect: VirtualTransaction) -> DbResult<()> {
        Err(missing("virtual-table transaction"))
    }

    fn trace(&mut self, _event: Trace<'_>) {}

    /// Deliver a statement trace. The connection supplies legacy SQL
    /// expansion and the nested-execution comment prefix when applicable.
    fn trace_statement(&mut self, _vm: &VmState, sql: &[u8]) -> DbResult<()> {
        self.trace(Trace::Statement(sql));
        Ok(())
    }

    fn report_abort(&mut self, _site: VmSite, _error: &DbError) {}
}

pub(super) fn with_ordered_btree_locks<T>(
    host: &mut (impl VmHost + ?Sized),
    mask: DbMask,
    run: impl FnOnce(&mut dyn VmHost) -> DbResult<T>,
) -> DbResult<T> {
    let mut run = Some(run);
    let mut outcome = None;
    host.with_btree_locks(mask, &mut |host| {
        outcome = Some(match run.take() {
            Some(run) => run(host),
            None => Err(invalid("VM host invoked its lock scope more than once")),
        });
    })?;
    outcome.ok_or_else(|| invalid("VM host did not enter its lock scope"))?
}

fn missing(service: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, format!("VM host lacks {service}"))
}
