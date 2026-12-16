//! Transactions and B-tree cursor instructions (`vdbe.c` lines 3976-6231).
//!
//! The `vdbe` spine dispatches opcodes selected by `handles` through `run`.
//! It owns each `BtreeExecution` alongside its physical cursor; the scoped
//! host supplies connection state through `TransactionCursorServices`.

use std::{
    borrow::Cow,
    cmp::Ordering,
    num::{NonZeroU16, NonZeroU32},
    sync::Arc,
};

use core::sqliteint::{
    Affinity, ChangeOp, ConflictAction, CursorId, DbError, DbId, DbMask, DbResult, InterruptFlag,
    KeyInfo, Pc, Register, ResultCode, Savepoint, SavepointOp, TableId, UnpackedRecord, Value,
    OPFLAG_APPEND, OPFLAG_AUXDELETE, OPFLAG_BULKCSR, OPFLAG_FORDELETE, OPFLAG_ISNOOP,
    OPFLAG_ISUPDATE, OPFLAG_LASTROWID, OPFLAG_NCHANGE, OPFLAG_P2ISREG, OPFLAG_PREFORMAT,
    OPFLAG_SAVEPOSITION, OPFLAG_SEEKEQ, OPFLAG_USESEEKRESULT, SQLITE_MAX_DB,
};
use core::util::stricmp;
use core::vdbemem::{real_to_i64, Mem};
use storage::btmutex::BtreeGuard;
use storage::btree::{
    cursor::open_cursor_locked,
    mutation::{self, InsertHint},
    page::sqlite3_btree_cursor_has_moved,
    BtCursor, Btree, BtreePayload, CursorPosition, TransactionRequest, BTREE_BLOBKEY,
    BTREE_FILE_FORMAT, BTREE_OMIT_JOURNAL, BTREE_SCHEMA_VERSION, BTREE_SEEK_EQ, BTREE_SINGLE,
    BTREE_UNORDERED, BTREE_WRCSR, SQLITE_N_BTREE_META,
};

use crate::opcodes::Opcode;
use crate::program::{invalid, Instruction, P4};
use crate::vdbeaux::part_02::{int_float_compare, record_unpack};

use super::sorter_index_schema::{with_index_ops, DeferredForeignKeys};
use crate::vdbe::{
    register_index, unsupported, BtreeSource, CursorExecution, CursorSlot, Flow, FrameView,
    HaltOutcome, VirtualTransaction, VmCursor, VmHost, VmState,
};

const ABORT_ROLLBACK: ResultCode = ResultCode(ResultCode::ABORT.0 | (2 << 8));
const ROWID_END: f64 = 9_223_372_036_854_775_808.0;

/// State belongs to the connection, including savepoints opened by earlier VMs.
pub struct TransactionState {
    pub autocommit: bool,
    pub transaction_savepoint: bool,
    pub savepoints: Vec<Savepoint>,
    pub statements: u32,
    pub active_readers: u32,
    pub active_writers: u32,
    pub foreign_keys: DeferredForeignKeys,
    pub query_only: bool,
    pub corrupt_readonly: bool,
    pub schema_changed: bool,
    pub databases: DbMask,
}

impl Default for TransactionState {
    fn default() -> Self {
        Self {
            autocommit: true,
            transaction_savepoint: false,
            savepoints: Vec::new(),
            statements: 0,
            active_readers: 0,
            active_writers: 0,
            foreign_keys: DeferredForeignKeys::default(),
            query_only: false,
            corrupt_readonly: false,
            schema_changed: false,
            databases: DbMask::default(),
        }
    }
}

impl TransactionState {
    fn named_count(&self) -> DbResult<u32> {
        self.savepoints
            .len()
            .checked_sub(usize::from(self.transaction_savepoint))
            .and_then(|n| u32::try_from(n).ok())
            .ok_or_else(|| invalid("invalid savepoint count"))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AutocommitChange {
    Set(bool),
    ReleaseTransactionSavepoint,
}

impl AutocommitChange {
    pub fn stage(self, state: &mut TransactionState) {
        state.autocommit = match self {
            Self::Set(desired) => desired,
            Self::ReleaseTransactionSavepoint => true,
        };
    }

    pub fn finish(self, state: &mut TransactionState, outcome: &HaltOutcome, has_error: bool) {
        match (self, outcome) {
            (Self::Set(desired), HaltOutcome::Retry(_) | HaltOutcome::RetryWithMessage(_)) => {
                state.autocommit = !desired;
            }
            (Self::ReleaseTransactionSavepoint, HaltOutcome::Complete) if !has_error => {
                state.savepoints.clear();
                state.transaction_savepoint = false;
            }
            (Self::ReleaseTransactionSavepoint, _) => state.autocommit = false,
            (Self::Set(_), _) => {
                state.savepoints.clear();
                state.transaction_savepoint = false;
            }
        }
    }
}

pub struct ChangeSite {
    pub operation: ChangeOp,
    pub database: DbId,
    pub table: TableId,
    /// Absent when there is no corresponding row, or for WITHOUT ROWID.
    pub old_rowid: Option<i64>,
    pub new_rowid: Option<i64>,
    pub trigger_depth: usize,
}

/// Borrow of the current row, valid only for the duration of a pre-update hook.
pub struct PreUpdateRecord<'a>(&'a mut BtCursor);

impl PreUpdateRecord<'_> {
    /// Read the old row on demand under the admission for `ChangeSite::database`.
    pub fn read(&mut self, (tree, guard): AdmittedTree<'_>) -> DbResult<Vec<u8>> {
        read_record(self.0, tree, guard)
    }
}

pub enum PreUpdateInput<'a> {
    Record(&'a [u8], usize),
    Columns(UpdatedColumns<'a>),
}

/// An INSERT into a rowid table described by the program, not the catalog.
pub struct PreUpdateInsert<'a> {
    pub database: DbId,
    pub table: &'a [u8],
    pub columns: u16,
    pub rowid: i64,
    pub trigger_depth: usize,
    /// Packed record prefix, followed by `zero_tail` implicit zero bytes.
    pub record: &'a [u8],
    pub zero_tail: usize,
}

/// Read-only, callback-scoped access to register-backed UPDATE columns.
pub struct UpdatedColumns<'a>(&'a [Mem<'static>]);

impl UpdatedColumns<'_> {
    pub fn column(&self, index: u16) -> DbResult<&Mem<'static>> {
        self.0
            .get(usize::from(index))
            .ok_or_else(|| invalid("pre-update register is outside the active frame"))
    }
}

pub type AdmittedTree<'a> = (&'a Btree, &'a BtreeGuard<'a>);

/// Additional connection capabilities for this opcode family. No method
/// transfers a register, cursor slot, or statement continuation to the host.
pub trait TransactionCursorServices {
    fn transaction_state(&mut self) -> &mut TransactionState;
    fn check_deferred_foreign_keys(&mut self) -> DbResult<()>;
    fn rollback_all(&mut self, reason: ResultCode);

    /// Call `change.stage` now and `change.finish` in the scoped VM's ensuing
    /// `finish_statement`, after commit/rollback has determined its outcome.
    fn stage_autocommit(&mut self, change: AutocommitChange);

    /// Begin on an attached database, with the connection's pager options,
    /// busy handler and existing savepoints. Return None for an unopened TEMP.
    fn begin_database(&mut self, db: DbId, mode: TransactionRequest) -> DbResult<Option<i32>>;
    fn uses_statement_journal(&self) -> bool;
    /// Save the deferred counters for restoration if this token rolls back.
    /// Finalization or early journal release also consumes the statement count.
    fn remember_statement_constraints(&mut self, token: NonZeroU32, deferred: (i64, i64));
    fn trip_savepoint_cursors(
        &mut self,
        db: DbId,
        code: ResultCode,
        write_only: bool,
    ) -> DbResult<()>;
    fn apply_savepoint(&mut self, db: DbId, op: SavepointOp, index: i32) -> DbResult<()>;
    fn expire_and_reset_schemas(&mut self) -> DbResult<()>;

    fn expired(&self) -> bool;
    /// Mark this VM expired and prevent its halt from publishing changes.
    fn expire_on_schema_mismatch(&mut self);
    fn schema_parse_active(&self) -> bool;
    /// Store the adjusted schema cookie and clear cached foreign-key triggers.
    fn schema_cookie_written(&mut self, db: DbId, cookie: i32);
    fn file_format_written(&mut self, db: DbId, format: u8);
    /// Expire prepared statements, but leave the executing statement unexpired.
    fn expire_for_temp_cookie(&mut self);
    fn btree_with_interrupt(
        &mut self,
        source: BtreeSource,
    ) -> DbResult<(AdmittedTree<'_>, &InterruptFlag)>;
    fn btree_pair(
        &mut self,
        destination: BtreeSource,
        source: BtreeSource,
    ) -> DbResult<(AdmittedTree<'_>, AdmittedTree<'_>)>;

    fn has_pre_update_hook(&self) -> bool;
    fn has_update_hook(&self) -> bool;
    /// Retained for host compatibility; hook events use the VM's frame depth.
    fn trigger_depth(&self) -> usize;
    /// Fetch the old row only when the callback requests it. The host resolves
    /// column defaults, rowid aliases and WITHOUT ROWID column mapping.
    fn pre_update(
        &mut self,
        site: &ChangeSite,
        old_record: Option<PreUpdateRecord<'_>>,
        new_record: Option<PreUpdateInput<'_>>,
    ) -> DbResult<()>;
    /// Deliver only the INSERT preupdate hook, before the write. Resolve the
    /// database name from `database`; the record columns are already in table
    /// order and have no rowid alias. Both callback keys are `rowid`. Hosts
    /// with a registered preupdate hook must implement this for named inserts.
    fn pre_update_insert(&mut self, _insert: &PreUpdateInsert<'_>) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::MISUSE,
            "VM host lacks named preupdate insert",
        ))
    }
    /// Suppress events for WITHOUT ROWID tables, and insert/update events for
    /// table descriptors with no columns.
    fn post_update(&mut self, site: &ChangeSite);
    fn set_last_insert_rowid(&mut self, rowid: i64);
}

#[derive(Default)]
pub struct BtreeExecution {
    root: u32,
    columns: u32,
    ordered: bool,
    seek_eq: bool,
    no_reuse: bool,
    moveto_target: i64,
    seek_hit: i32,
    random_rowids: bool,
}

impl BtreeExecution {
    fn new(root: u32, columns: u32, ordered: bool) -> Self {
        Self {
            root,
            columns,
            ordered,
            ..Self::default()
        }
    }

    pub fn moveto_target(&self) -> i64 {
        self.moveto_target
    }

    pub(crate) fn note_moveto_target(&mut self, rowid: i64) {
        self.moveto_target = rowid;
    }
}

impl CursorExecution {
    fn invalidate_position(&mut self) {
        self.deferred = None;
        self.invalidate_column_cache();
    }
}

fn services(host: &mut dyn VmHost) -> DbResult<&mut dyn TransactionCursorServices> {
    host.transaction_cursor_host()?
        .transaction_cursor_services()
}

pub(crate) fn handles(op: Opcode) -> bool {
    use Opcode::*;
    matches!(
        op,
        Count
            | Savepoint
            | AutoCommit
            | Transaction
            | ReadCookie
            | SetCookie
            | ReopenIdx
            | OpenRead
            | OpenWrite
            | OpenDup
            | OpenAutoindex
            | OpenEphemeral
            | SorterOpen
            | SequenceTest
            | OpenPseudo
            | Close
            | SeekLT
            | SeekLE
            | SeekGE
            | SeekGT
            | SeekScan
            | SeekHit
            | IfNoHope
            | NoConflict
            | NotFound
            | Found
            | SeekRowid
            | NotExists
            | Sequence
            | NewRowid
            | Insert
            | RowCell
            | Delete
            | ResetCount
    )
}

pub(crate) fn run(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let trigger_depth = vm.frame_depth();
    if op.opcode == Opcode::Insert {
        let columns = vm.active_program().preupdate_insert_columns(vm.active_pc());
        return vm.with_transaction_cursor(|mut frame, _, _, _| {
            insert(&mut frame, trigger_depth, op, columns, host)
        });
    }
    vm.with_transaction_cursor(|mut frame, root, next, journal| {
        run_instruction(&mut frame, root, next, journal, trigger_depth, op, host)
    })
}

fn run_instruction(
    frame: &mut FrameView<'_>,
    root: Option<&mut [Mem<'static>]>,
    next: Option<&Instruction>,
    journal: &mut Option<NonZeroU32>,
    trigger_depth: usize,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    use Opcode::*;
    match op.opcode {
        Count => count(frame, op, host),
        Savepoint => savepoint(op, host),
        AutoCommit => autocommit(op, host),
        Transaction => transaction(journal, op, host),
        ReadCookie | SetCookie => cookie(frame, op, host),
        OpenRead | OpenWrite | ReopenIdx => open_database(frame, op, host),
        OpenDup => open_dup(frame, op, host),
        OpenAutoindex | OpenEphemeral => open_ephemeral(frame, op, host),
        SorterOpen | OpenPseudo | Close => open_special(frame, op, host),
        Sequence | SequenceTest => sequence(frame, op),
        SeekLT | SeekLE | SeekGE | SeekGT => range_seek(frame, next, op, host),
        SeekScan => seek_scan(frame, next, op, host),
        SeekHit => {
            let lower = op.p2.as_i32()?;
            let upper = op.p3.as_i32()?;
            if lower > upper {
                return Err(invalid("reversed SeekHit bounds"));
            }
            let slot = slot(frame, op.p1.as_cursor()?)?;
            btree_cursor(&mut slot.cursor)?;
            let state = &mut slot.execution.btree;
            state.seek_hit = state.seek_hit.clamp(lower, upper);
            Ok(Flow::Next)
        }
        IfNoHope | NoConflict | NotFound | Found => find_index(frame, op, host),
        SeekRowid | NotExists => find_rowid(frame, op, host),
        NewRowid => new_rowid(frame, root, op, host),
        RowCell => row_cell(frame, next, op, host),
        Delete => delete(frame, trigger_depth, op, host),
        ResetCount => {
            host.publish_trigger_changes(*frame.changes);
            *frame.changes = 0;
            Ok(Flow::Next)
        }
        other => Err(unsupported(other)),
    }
}

fn busy(message: &'static str) -> DbError {
    DbError::new(ResultCode::BUSY, message)
}

fn corrupt(message: &'static str) -> DbError {
    DbError::new(ResultCode::CORRUPT, message)
}

fn counter_index(index: u32) -> DbResult<i32> {
    i32::try_from(index).map_err(|_| invalid("savepoint index overflow"))
}

fn virtual_savepoint(host: &mut dyn VmHost, operation: SavepointOp, index: i32) -> DbResult<()> {
    host.virtual_transaction(VirtualTransaction::Savepoint { operation, index })
}

fn halt_after_fk_check(host: &mut dyn TransactionCursorServices, change: AutocommitChange) -> Flow {
    match host.check_deferred_foreign_keys() {
        Err(error) => Flow::ReturnError {
            error,
            action: ConflictAction::Abort,
        },
        Ok(()) => {
            host.stage_autocommit(change);
            match change {
                // Like upstream OP_AutoCommit, retain OE_Abort for cleanup after BUSY.
                AutocommitChange::Set(_) => Flow::Halt {
                    error: None,
                    action: ConflictAction::Abort,
                },
                AutocommitChange::ReleaseTransactionSavepoint => Flow::HaltForSavepointRelease,
            }
        }
    }
}

fn autocommit(op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let (desired, rollback) = match (op.p1.as_i32()?, op.p2.as_i32()?) {
        (0, 0) => (false, false),
        (1, 0) => (true, false),
        (1, 1) => (true, true),
        _ => return Err(invalid("invalid AutoCommit operands")),
    };
    let service = services(host)?;
    let state = service.transaction_state();
    if desired == state.autocommit {
        let message = match (desired, rollback) {
            (false, _) => "cannot start a transaction within a transaction",
            (_, true) => "cannot rollback - no transaction is active",
            _ => "cannot commit - no transaction is active",
        };
        return Err(DbError::new(ResultCode::ERROR, message));
    }
    let change = AutocommitChange::Set(desired);
    if rollback {
        let mask = state.databases;
        with_transaction_trees(host, mask, |host| {
            let service = services(host)?;
            service.rollback_all(ABORT_ROLLBACK);
            service.stage_autocommit(change);
            Ok(())
        })?;
        return Ok(Flow::Halt {
            error: None,
            action: ConflictAction::Abort,
        });
    }
    if desired && state.active_writers != 0 {
        return Err(busy(
            "cannot commit transaction - SQL statements in progress",
        ));
    }
    Ok(halt_after_fk_check(service, change))
}

fn with_transaction_trees(
    host: &mut dyn VmHost,
    mask: DbMask,
    run: impl FnOnce(&mut dyn VmHost) -> DbResult<()>,
) -> DbResult<()> {
    if mask.is_empty() {
        return run(host);
    }
    let mut run = Some(run);
    host.transaction_cursor_host()?
        .with_transaction_btree_locks(mask, &mut |host| {
            let run = run
                .take()
                .ok_or_else(|| invalid("duplicate transaction B-tree admission"))?;
            run(host)
        })?;
    if run.is_some() {
        return Err(invalid("host did not admit the transaction B-trees"));
    }
    Ok(())
}

fn savepoint(op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let action = match op.p1.as_i32()? {
        0 => SavepointOp::Begin,
        1 => SavepointOp::Release,
        2 => SavepointOp::Rollback,
        _ => return Err(invalid("invalid Savepoint operation")),
    };
    let P4::Bytes(name) = &op.p4 else {
        return Err(invalid("Savepoint requires a name"));
    };
    let state = services(host)?.transaction_state();
    if action == SavepointOp::Begin {
        if state.active_writers != 0 {
            return Err(busy("cannot open savepoint - SQL statements in progress"));
        }
        let index = state
            .named_count()?
            .checked_add(state.statements)
            .ok_or_else(|| invalid("savepoint index overflow"))?;
        virtual_savepoint(host, action, counter_index(index)?)?;
        let state = services(host)?.transaction_state();
        state.savepoints.try_reserve(1)?;
        let mut owned = Vec::new();
        owned.try_reserve_exact(name.len())?;
        owned.extend_from_slice(name);
        state.savepoints.push(Savepoint {
            name: owned.into_boxed_slice(),
            deferred_constraints: state.foreign_keys.deferred,
            deferred_immediate_constraints: state.foreign_keys.deferred_immediate,
        });
        if state.autocommit {
            state.autocommit = false;
            state.transaction_savepoint = true;
        }
        return Ok(Flow::Next);
    }

    let Some(position) = state
        .savepoints
        .iter()
        .rposition(|entry| stricmp(Some(&entry.name), Some(name)) == 0)
    else {
        let prefix = b"no such savepoint: ";
        let mut message = Vec::new();
        message.try_reserve_exact(prefix.len().saturating_add(name.len()))?;
        message.extend_from_slice(prefix);
        message.extend_from_slice(name);
        return Err(DbError::from_bytes(ResultCode::ERROR, message));
    };
    if action == SavepointOp::Release && state.active_writers != 0 {
        return Err(busy(
            "cannot release savepoint - SQL statements in progress",
        ));
    }
    let outer = position == 0 && state.transaction_savepoint;
    if outer && action == SavepointOp::Release {
        return Ok(halt_after_fk_check(
            services(host)?,
            AutocommitChange::ReleaseTransactionSavepoint,
        ));
    }
    let index = i32::try_from(position).map_err(|_| invalid("savepoint index overflow"))?
        - i32::from(state.transaction_savepoint);
    let schema_changed = action == SavepointOp::Rollback && state.schema_changed;
    let mask = state.databases;
    let dbs = (0..SQLITE_MAX_DB as u8)
        .filter_map(DbId::new)
        .filter(|db| mask.test(*db));
    with_transaction_trees(host, mask, |host| {
        let service = services(host)?;
        if action == SavepointOp::Rollback {
            for db in dbs.clone() {
                service.trip_savepoint_cursors(db, ABORT_ROLLBACK, !schema_changed)?;
            }
        }
        for db in dbs {
            service.apply_savepoint(db, action, index)?;
        }
        if schema_changed {
            service.expire_and_reset_schemas()?;
            service.transaction_state().schema_changed = true;
        }
        let state = service.transaction_state();
        if action == SavepointOp::Rollback {
            let target = &state.savepoints[position];
            state.foreign_keys.set_counts((
                target.deferred_constraints,
                target.deferred_immediate_constraints,
            ));
            state.savepoints.truncate(position + 1);
        } else {
            state.savepoints.truncate(position);
        }
        virtual_savepoint(host, action, index)
    })?;
    Ok(Flow::Next)
}

fn transaction(
    journal: &mut Option<NonZeroU32>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let db = op.p1.as_database()?;
    let mode = match op.p2.as_i32()? {
        0 => TransactionRequest::Read,
        1 => TransactionRequest::Write,
        2 => TransactionRequest::Exclusive,
        _ => return Err(invalid("invalid Transaction mode")),
    };
    let write = mode != TransactionRequest::Read;
    let service = services(host)?;
    let state = service.transaction_state();
    let readonly =
        || DbError::new(ResultCode::READONLY, "attempt to write a readonly database");
    if write && state.query_only {
        return Err(readonly());
    }
    if write && state.corrupt_readonly {
        return Err(corrupt("database disk image is malformed"));
    }
    let actual = match service.begin_database(db, mode) {
        Err(error) if error.code == ResultCode::READONLY => return Err(readonly()),
        result => result?,
    };
    let needs_journal = write && actual.is_some() && service.uses_statement_journal() && {
        let state = service.transaction_state();
        !state.autocommit || state.active_readers > 1
    };
    if needs_journal {
        let state = service.transaction_state();
        let named = state.named_count()?;
        let token = if let Some(token) = *journal {
            token
        } else {
            let statements = state
                .statements
                .checked_add(1)
                .ok_or_else(|| invalid("statement count overflow"))?;
            let token = named
                .checked_add(statements)
                .and_then(NonZeroU32::new)
                .ok_or_else(|| invalid("statement savepoint overflow"))?;
            state.statements = statements;
            *journal = Some(token);
            token
        };
        let result = begin_statement_on_tree(host, db, token, named);
        let service = services(host)?;
        let deferred = service.transaction_state().foreign_keys.counts();
        service.remember_statement_constraints(token, deferred);
        result?;
    }
    if op.p5 != 0 {
        let actual = actual.unwrap_or_default();
        let generation = p4_int(op)? as u32;
        let schema = host.schema(db)?;
        if actual != op.p3.as_i32()? || schema.generation != generation {
            let reset = if schema.cookie != actual {
                host.reset_schema(db)
            } else {
                Ok(())
            };
            services(host)?.expire_on_schema_mismatch();
            reset?;
            return Err(DbError::new(
                ResultCode::SCHEMA,
                "database schema has changed",
            ));
        }
    }
    Ok(Flow::Next)
}

fn begin_statement_on_tree(
    host: &mut dyn VmHost,
    db: DbId,
    token: NonZeroU32,
    named: u32,
) -> DbResult<()> {
    virtual_savepoint(host, SavepointOp::Begin, counter_index(token.get() - 1)?)?;
    let (tree, guard) = host.btree(BtreeSource::Database(db))?;
    storage::btree::transaction::begin_statement(tree, guard, token.get() as usize, named as usize)
}

fn cookie(frame: &mut FrameView<'_>, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let db = op.p1.as_database()?;
    let source = BtreeSource::Database(db);
    let index = if op.opcode == Opcode::ReadCookie {
        op.p3
    } else {
        op.p2
    };
    let index = usize::try_from(index.as_i32()?)
        .ok()
        .filter(|&n| n < SQLITE_N_BTREE_META)
        .ok_or_else(|| invalid("invalid B-tree cookie index"))?;
    if op.opcode == Opcode::ReadCookie {
        let (tree, guard) = host.btree(source)?;
        let value = mutation::get_meta(tree, guard, index)? as i32;
        register_mut(frame, op.p2.as_register()?)?.set_int64(i64::from(value));
    } else {
        if index == BTREE_SCHEMA_VERSION && services(host)?.schema_parse_active() {
            return Err(DbError::new(
                ResultCode::ERROR,
                "cannot change the schema while another statement is being prepared",
            ));
        }
        let value = op.p3.as_i32()?;
        let (tree, guard) = host.btree(source)?;
        let result = mutation::update_meta(tree, guard, index, value as u32);
        let services = services(host)?;
        match index {
            BTREE_SCHEMA_VERSION => {
                services.schema_cookie_written(db, value.wrapping_sub(i32::from(op.p5)));
                services.transaction_state().schema_changed = true;
            }
            BTREE_FILE_FORMAT => services.file_format_written(db, value as u8),
            _ => {}
        }
        if db == DbId::TEMP {
            services.expire_for_temp_cookie();
        }
        result?;
    }
    Ok(Flow::Next)
}

fn p4_int(op: &Instruction) -> DbResult<i32> {
    match op.p4 {
        P4::Int32(value) => Ok(value),
        _ => Err(invalid("expected integer in P4")),
    }
}

fn unsigned(value: i32) -> DbResult<u32> {
    u32::try_from(value).map_err(|_| invalid("expected a non-negative operand"))
}

fn register<'a>(frame: &'a FrameView<'_>, id: Register) -> DbResult<&'a Mem<'static>> {
    Ok(&frame.registers[register_index(id, frame.registers.len())?])
}

fn register_mut<'a>(frame: &'a mut FrameView<'_>, id: Register) -> DbResult<&'a mut Mem<'static>> {
    let index = register_index(id, frame.registers.len())?;
    Ok(&mut frame.registers[index])
}

fn slot<'a>(frame: &'a mut FrameView<'_>, id: CursorId) -> DbResult<&'a mut CursorSlot> {
    frame
        .cursor_slot(id)?
        .as_mut()
        .ok_or_else(|| invalid("cursor is not open"))
}

fn btree_cursor(cursor: &mut VmCursor) -> DbResult<(BtreeSource, &mut BtCursor)> {
    match cursor {
        VmCursor::Btree { source, cursor } => Ok((*source, cursor)),
        _ => Err(invalid("operation requires a B-tree cursor")),
    }
}

fn close_slot(frame: &mut FrameView<'_>, id: CursorId, host: &mut dyn VmHost) -> DbResult<()> {
    CursorSlot::close(frame.cursor_slot(id)?, host).map(drop)
}

fn new_slot(cursor: VmCursor, execution: CursorExecution) -> CursorSlot {
    CursorSlot {
        cursor,
        null_row: true,
        sequence: 0,
        execution,
    }
}

fn install_btree(
    frame: &mut FrameView<'_>,
    id: CursorId,
    source: BtreeSource,
    cursor: BtCursor,
    btree: BtreeExecution,
    key: Option<Arc<KeyInfo>>,
) -> DbResult<Flow> {
    *frame.cursor_slot(id)? = Some(new_slot(
        VmCursor::Btree { source, cursor },
        CursorExecution {
            btree,
            key,
            ..CursorExecution::default()
        },
    ));
    Ok(Flow::Next)
}

fn with_source<T>(
    host: &mut dyn VmHost,
    source: BtreeSource,
    run: impl FnOnce(&mut dyn VmHost) -> DbResult<T>,
) -> DbResult<T> {
    if matches!(source, BtreeSource::Database(_)) {
        return run(host);
    }
    let mut run = Some(run);
    let mut result = None;
    host.with_btree_source(source, &mut |host| {
        result = Some(match run.take() {
            Some(run) => run(host),
            None => Err(invalid("duplicate B-tree admission")),
        });
    })?;
    result.ok_or_else(|| invalid("host did not admit the transient B-tree"))?
}

fn open_database(
    frame: &mut FrameView<'_>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    let db = op.p3.as_database()?;
    let source = BtreeSource::Database(db);
    let write = op.opcode == Opcode::OpenWrite;
    let flags = u8::try_from(op.p5).map_err(|_| invalid("invalid Open cursor flags"))?;
    let allowed = OPFLAG_SEEKEQ
        | if write {
            OPFLAG_BULKCSR | OPFLAG_FORDELETE | OPFLAG_P2ISREG
        } else {
            0
        };
    if flags & !allowed != 0 {
        return Err(invalid("invalid Open cursor flags"));
    }
    let hints = flags & (OPFLAG_BULKCSR | OPFLAG_SEEKEQ);
    let root = if flags & OPFLAG_P2ISREG != 0 {
        register(frame, op.p2.as_register()?)?
            .as_integer()
            .and_then(|n| u32::try_from(n).ok())
            .filter(|&n| n >= 2)
            .ok_or_else(|| corrupt("invalid B-tree root register"))?
    } else {
        op.p2.as_i32()? as u32
    };
    let (columns, key) = match &op.p4 {
        P4::KeyInfo(key) => (index_fields(key)?.len() as u32, Some(Arc::clone(key))),
        _ if op.opcode == Opcode::ReopenIdx => {
            return Err(invalid("ReopenIdx needs index KeyInfo"))
        }
        P4::Int32(count) => (unsigned(*count)?, None),
        P4::None => (0, None),
        _ => return Err(invalid("invalid Open cursor P4")),
    };
    if hints & OPFLAG_SEEKEQ != 0 && key.is_none() {
        return Err(invalid("equality-only hint on a table cursor"));
    }
    if op.opcode == Opcode::ReopenIdx {
        if let Some(slot) = frame.cursor_slot(id)?.as_mut() {
            if slot.execution.btree.root == root && slot.execution.key.is_some() {
                let (actual, cursor) = btree_cursor(&mut slot.cursor)?;
                if actual != source {
                    return Err(invalid("ReopenIdx changed the database for a cursor"));
                }
                let (tree, guard) = host.btree(source)?;
                cursor.configure(tree, guard, true, hints)?;
                slot.execution.btree.seek_eq = hints & OPFLAG_SEEKEQ != 0;
                slot.execution.invalidate_position();
                return Ok(Flow::Next);
            }
        }
    }
    if services(host)?.expired() {
        return Err(DbError::new(ABORT_ROLLBACK, "abort due to ROLLBACK"));
    }
    close_slot(frame, id, host)?;
    let (tree, guard) = host.btree(source)?;
    let write_flags = if write {
        BTREE_WRCSR | (flags & OPFLAG_FORDELETE)
    } else {
        0
    };
    let mut cursor =
        open_cursor_locked(tree, guard, root, write_flags, key.clone()).map_err(|error| {
            if root == 0 && error.code == ResultCode::CORRUPT {
                corrupt(super::exit::default_error_message(error.code))
            } else {
                error
            }
        })?;
    let configured = cursor.configure(tree, guard, false, hints);
    let mut state = BtreeExecution::new(root, columns, true);
    state.seek_eq = hints & OPFLAG_SEEKEQ != 0;
    install_btree(frame, id, source, cursor, state, key)?;
    configured?;
    Ok(Flow::Next)
}

fn open_dup(frame: &mut FrameView<'_>, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    let source_id = op.p2.as_cursor()?;
    if id == source_id {
        return Err(invalid("OpenDup requires distinct cursor slots"));
    }
    let original = slot(frame, source_id)?;
    let (source, _) = btree_cursor(&mut original.cursor)?;
    if !matches!(source, BtreeSource::Transient(_)) {
        return Err(invalid("OpenDup requires a transient B-tree"));
    }
    let key = original.execution.key.clone();
    let original = &mut original.execution.btree;
    original.no_reuse = true;
    let mut state = BtreeExecution::new(original.root, original.columns, original.ordered);
    state.no_reuse = true;
    close_slot(frame, id, host)?;
    let cursor = with_source(host, source, |host| {
        let (tree, guard) = host.btree(source)?;
        open_cursor_locked(tree, guard, state.root, BTREE_WRCSR, key.clone())
    })?;
    install_btree(frame, id, source, cursor, state, key)
}

fn open_ephemeral(
    frame: &mut FrameView<'_>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    let columns = unsigned(op.p2.as_i32()?)?;
    let flags = u8::try_from(op.p5).map_err(|_| invalid("invalid ephemeral B-tree flags"))?;
    let key = match &op.p4 {
        P4::None => None,
        P4::KeyInfo(key) => {
            index_fields(key)?;
            Some(Arc::clone(key))
        }
        _ => return Err(invalid("invalid ephemeral index KeyInfo")),
    };
    if op.p3.as_i32()? > 0
        && (op.opcode != Opcode::OpenEphemeral
            || columns != 0
            || !register(frame, op.p3.as_register()?)?.is_null())
    {
        return Err(invalid(
            "OpenEphemeral empty payload register must contain NULL",
        ));
    }
    // The register stays SQL NULL. Insert represents that payload as zero bytes.
    if let Some(slot) = frame.cursor_slot(id)?.as_mut() {
        if let VmCursor::Btree {
            source: source @ BtreeSource::Transient(_),
            ..
        } = slot.cursor
        {
            let state = &slot.execution.btree;
            if !state.no_reuse && columns <= state.columns {
                let root = state.root;
                slot.sequence = 0;
                slot.execution.invalidate_position();
                with_source(host, source, |host| {
                    let (tree, guard) = host.btree(source)?;
                    mutation::clear_table(tree, guard, root, None)
                })?;
                slot.null_row = true;
                return Ok(Flow::Next);
            }
        }
    }
    close_slot(frame, id, host)?;
    let tree_id = host.open_transient_btree(BTREE_OMIT_JOURNAL | BTREE_SINGLE | flags)?;
    let source = BtreeSource::Transient(tree_id);
    let opened = with_source(host, source, |host| {
        let (tree, guard) = host.btree(source)?;
        let root = if key.is_some() {
            mutation::create_table(tree, guard, BTREE_BLOBKEY | flags)?
        } else {
            1
        };
        let cursor = open_cursor_locked(tree, guard, root, BTREE_WRCSR, key.clone())?;
        Ok((root, cursor))
    });
    let (root, cursor) = match opened {
        Ok(opened) => opened,
        Err(error) => {
            return Err(match host.close_transient_btree(tree_id) {
                Ok(()) => error,
                Err(cleanup) => DbError::new(
                    error.code,
                    format!("{error}; transient B-tree close: {cleanup}"),
                ),
            })
        }
    };
    install_btree(
        frame,
        id,
        source,
        cursor,
        BtreeExecution::new(root, columns, flags != BTREE_UNORDERED),
        key,
    )?;
    if op.opcode == Opcode::OpenAutoindex {
        let slot = slot(frame, id)?;
        let (_, cursor) = btree_cursor(&mut slot.cursor)?;
        with_source(host, source, |host| {
            let (tree, guard) = host.btree(source)?;
            cursor.configure(tree, guard, false, BTREE_SEEK_EQ)
        })?;
        slot.execution.btree.seek_eq = true;
    }
    Ok(Flow::Next)
}

fn open_special(
    frame: &mut FrameView<'_>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    use super::helpers::allocate_cursor;

    match op.opcode {
        Opcode::Close => {
            close_slot(frame, id, host)?;
            return Ok(Flow::Next);
        }
        Opcode::OpenPseudo => {
            let record = if op.p2.as_i32()? > 0 {
                let record = op.p2.as_register()?;
                register(frame, record)?;
                Some(record)
            } else {
                None
            };
            let columns = unsigned(op.p3.as_i32()?)?;
            allocate_cursor(frame, id, columns, host, |_| {
                Ok(VmCursor::Pseudo { record, columns })
            })?
            .null_row = true;
        }
        Opcode::SorterOpen => {
            let P4::KeyInfo(key) = &op.p4 else {
                return Err(invalid("SorterOpen requires KeyInfo"));
            };
            let columns = unsigned(op.p2.as_i32()?)?;
            let stable_prefix = u16::try_from(unsigned(op.p3.as_i32()?)?)
                .map_err(|_| invalid("sorter prefix exceeds its column count"))?;
            // P2 sizes the cursor; the sort key can have fields even when P2 is zero.
            let key_width = index_fields(key)?.len();
            if usize::from(stable_prefix) > key_width {
                return Err(invalid("sorter prefix exceeds its column count"));
            }
            let slot = allocate_cursor(frame, id, columns, host, |host| {
                host.sorter_host()?
                    .open_sorter(Arc::clone(key), NonZeroU16::new(stable_prefix))
                    .map(VmCursor::Sorter)
            })?;
            slot.execution.key = Some(Arc::clone(key));
            slot.null_row = true;
        }
        _ => return Err(unsupported(op.opcode)),
    }
    Ok(Flow::Next)
}

fn sequence(frame: &mut FrameView<'_>, op: &Instruction) -> DbResult<Flow> {
    let slot = slot(frame, op.p1.as_cursor()?)?;
    let test = op.opcode == Opcode::SequenceTest;
    if (test && !super::helpers::is_sorter(&slot.cursor))
        || matches!(slot.cursor, VmCursor::Virtual { .. })
    {
        return Err(invalid("invalid cursor type for sequence operation"));
    }
    let value = slot.sequence;
    slot.sequence = value.wrapping_add(1);
    if test {
        if value == 0 {
            return Ok(Flow::Jump(op.p2.as_address()?));
        }
    } else {
        register_mut(frame, op.p2.as_register()?)?.set_int64(value);
    }
    Ok(Flow::Next)
}

fn count(frame: &mut FrameView<'_>, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let (source, cursor) = btree_cursor(&mut slot(frame, op.p1.as_cursor()?)?.cursor)?;
    let count = with_source(host, source, |host| {
        if op.p3.as_i32()? != 0 {
            let (tree, guard) = host.btree(source)?;
            cursor.row_count_estimate(tree, guard)
        } else {
            let ((tree, guard), interrupt) = services(host)?.btree_with_interrupt(source)?;
            mutation::count(tree, guard, cursor, interrupt)
        }
    })?;
    register_mut(frame, op.p2.as_register()?)?.set_int64(count);
    Ok(Flow::JumpWithInterrupt(Pc(frame.pc.0 + 1)))
}

fn snapshot(mem: &Mem<'_>) -> DbResult<Value> {
    mem.callback_value().copy_cell()?.into_value()
}

fn numeric_seek_value(mem: &Mem<'_>) -> DbResult<Value> {
    let mut value = mem.callback_value().copy_cell()?;
    if mem.callback_value().is_text() {
        value.apply_affinity(Affinity::Numeric, mem.encoding())?;
    }
    value.into_value()
}

fn exact_rowid(value: Value) -> Option<i64> {
    match value {
        Value::Integer(rowid) | Value::IntReal(rowid) => Some(rowid),
        Value::Real(real) if (-ROWID_END..ROWID_END).contains(&real) => {
            let rowid = real_to_i64(real);
            (rowid as f64 == real).then_some(rowid)
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum TableBoundary {
    Miss,
    Last,
    Key(i64, Opcode),
}

fn table_boundary(value: Value, opcode: Opcode) -> TableBoundary {
    match value {
        Value::Integer(key) | Value::IntReal(key) => TableBoundary::Key(key, opcode),
        Value::Real(value) => {
            let key = real_to_i64(value);
            let opcode = match (opcode, int_float_compare(key, value)) {
                (Opcode::SeekGT, Ordering::Greater) => Opcode::SeekGE,
                (Opcode::SeekLE, Ordering::Greater) => Opcode::SeekLT,
                (Opcode::SeekLT, Ordering::Less) => Opcode::SeekLE,
                (Opcode::SeekGE, Ordering::Less) => Opcode::SeekGT,
                _ => opcode,
            };
            TableBoundary::Key(key, opcode)
        }
        value if value.is_null() || matches!(opcode, Opcode::SeekGE | Opcode::SeekGT) => {
            TableBoundary::Miss
        }
        _ => TableBoundary::Last,
    }
}

fn find_rowid(
    frame: &mut FrameView<'_>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let input = register(frame, op.p3.as_register()?)?;
    let miss = || match op.p2.as_address()? {
        Pc(0) => Err(corrupt("missing or invalid rowid")),
        pc => Ok(Flow::Jump(pc)),
    };
    let rowid = if op.opcode == Opcode::NotExists {
        input
            .as_integer()
            .ok_or_else(|| invalid("NotExists requires an integer rowid"))?
    } else if let Some(rowid) = input.as_integer() {
        rowid
    } else if let Some(rowid) = exact_rowid(numeric_seek_value(input)?) {
        rowid
    } else {
        return miss();
    };
    let slot = slot(frame, op.p1.as_cursor()?)?;
    if slot.execution.key.is_some() {
        return Err(invalid("rowid probe requires a table cursor"));
    }
    let (source, cursor) = btree_cursor(&mut slot.cursor)?;
    let order = with_source(host, source, |host| {
        let (tree, guard) = host.btree(source)?;
        cursor.seek_table(tree, guard, rowid, false)
    })?;
    slot.execution.btree.note_moveto_target(rowid);
    slot.execution.seek_result = order;
    slot.execution.invalidate_position();
    slot.null_row = false;
    if order == Ordering::Equal {
        Ok(Flow::Next)
    } else {
        miss()
    }
}

fn index_fields(key: &KeyInfo) -> DbResult<&[core::sqliteint::KeyField]> {
    match key {
        KeyInfo::Index { fields, .. } => Ok(fields),
        KeyInfo::PreUpdate { .. } => Err(invalid("expected index KeyInfo")),
    }
}

fn unpacked<'a>(
    key: &'a KeyInfo,
    fields: &'a [Value],
    default_order: Ordering,
) -> UnpackedRecord<'a> {
    UnpackedRecord {
        info: key,
        fields,
        cached_prefix: None,
        default_order,
        less: Ordering::Less,
        greater: Ordering::Greater,
        error: None,
        equality_seen: false,
    }
}

fn register_key(registers: &[Mem<'static>], first: Register, count: usize) -> DbResult<Vec<Value>> {
    let start = register_index(first, registers.len())?;
    let stop = start
        .checked_add(count)
        .ok_or_else(|| invalid("index key span overflow"))?;
    let registers = registers
        .get(start..stop)
        .ok_or_else(|| invalid("index key exceeds register layout"))?;
    let mut values = Vec::new();
    values.try_reserve_exact(count)?;
    for register in registers {
        values.push(snapshot(register)?);
    }
    Ok(values)
}

fn advance_seek(
    cursor: &mut BtCursor,
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    opcode: Opcode,
    order: Ordering,
) -> DbResult<bool> {
    use Opcode::*;
    match (opcode, order) {
        (SeekGE | SeekGT, Ordering::Less) | (SeekGT, Ordering::Equal) => {
            Ok(cursor.next(tree, guard, 0, None)? == CursorPosition::Row)
        }
        (SeekLT | SeekLE, Ordering::Greater) | (SeekLT, Ordering::Equal) => {
            Ok(cursor.previous(tree, guard, 0, None)? == CursorPosition::Row)
        }
        _ => Ok(!cursor.eof(tree, guard)?),
    }
}

fn range_seek(
    frame: &mut FrameView<'_>,
    next: Option<&Instruction>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    let first = op.p3.as_register()?;
    let miss = op.p2.as_address()?;
    let (key, eq_only) = {
        let slot = slot(frame, id)?;
        btree_cursor(&mut slot.cursor)?;
        let state = &slot.execution.btree;
        if !state.ordered {
            return Err(invalid("range seek on an unordered B-tree"));
        }
        let key = slot.execution.key.clone();
        let eq_only = state.seek_eq;
        slot.execution.invalidate_position();
        slot.null_row = false;
        (key, eq_only)
    };
    if eq_only {
        let expected = match op.opcode {
            Opcode::SeekGE => Opcode::IdxGT,
            Opcode::SeekLE => Opcode::IdxLT,
            _ => return Err(invalid("invalid seek on an equality-only cursor")),
        };
        let next = next.ok_or_else(|| invalid("equality-only seek is missing its index limit"))?;
        if next.opcode != expected
            || next.p1.as_cursor()? != id
            || next.p3.as_register()? != first
            || p4_int(next)? != p4_int(op)?
            || next.p2.as_address()?.0 > miss.0
        {
            return Err(invalid("equality-only seek does not match its index limit"));
        }
    }
    let row = if let Some(key) = key {
        let count = unsigned(p4_int(op)?)? as usize;
        if count == 0 || count > index_fields(&key)?.len() {
            return Err(invalid("invalid range seek key width"));
        }
        let fields = register_key(frame.registers, first, count)?;
        let default_order = if matches!(op.opcode, Opcode::SeekGT | Opcode::SeekLE) {
            Ordering::Less
        } else {
            Ordering::Greater
        };
        let mut unpacked = unpacked(&key, &fields, default_order);
        let (source, cursor) = btree_cursor(&mut slot(frame, id)?.cursor)?;
        with_source(host, source, |host| {
            let access = host.column_index_access(source)?;
            let order = cursor.seek_index(
                access.tree,
                access.guard,
                &mut unpacked,
                &mut |bytes, key| access.records.compare(bytes, key),
            )?;
            if eq_only && !unpacked.equality_seen {
                return Ok(false);
            }
            advance_seek(cursor, access.tree, access.guard, op.opcode, order)
        })?
    } else {
        let boundary = table_boundary(numeric_seek_value(register(frame, first)?)?, op.opcode);
        let slot = slot(frame, id)?;
        if let TableBoundary::Key(rowid, _) = boundary {
            slot.execution.btree.note_moveto_target(rowid);
        }
        let (source, cursor) = btree_cursor(&mut slot.cursor)?;
        with_source(host, source, |host| {
            let (tree, guard) = host.btree(source)?;
            match boundary {
                TableBoundary::Miss => Ok(false),
                TableBoundary::Last => Ok(cursor.last(tree, guard)? == CursorPosition::Row),
                TableBoundary::Key(rowid, opcode) => {
                    let order = cursor.seek_table(tree, guard, rowid, false)?;
                    advance_seek(cursor, tree, guard, opcode, order)
                }
            }
        })?
    };
    Ok(if !row {
        Flow::Jump(miss)
    } else if eq_only {
        Flow::Jump(Pc(frame.pc.0 + 2))
    } else {
        Flow::Next
    })
}

fn find_index(
    frame: &mut FrameView<'_>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    let count = p4_int(op)?;
    let execution = &slot(frame, id)?.execution;
    if op.opcode == Opcode::IfNoHope && execution.btree.seek_hit >= count {
        return Ok(Flow::Next);
    }
    let info = execution
        .key
        .clone()
        .ok_or_else(|| invalid("index probe on a table cursor"))?;
    let first = op.p3.as_register()?;
    let fields = if count == 0 {
        if op.opcode == Opcode::NoConflict {
            return Err(invalid("NoConflict requires unpacked key registers"));
        }
        let register = register_mut(frame, first)?;
        register.expand_blob()?;
        let bytes = register
            .callback_value()
            .borrowed_blob()
            .ok_or_else(|| invalid("packed index key must be a record blob"))?;
        let mut values = Vec::new();
        record_unpack(&info, bytes, &mut values)?;
        if values.is_empty() || values.len() > index_fields(&info)?.len() {
            return Err(corrupt("invalid packed index key width"));
        }
        values
    } else {
        let count = unsigned(count)? as usize;
        if count > index_fields(&info)?.len() {
            return Err(invalid("invalid index probe key width"));
        }
        register_key(frame.registers, first, count)?
    };
    let slot = slot(frame, id)?;
    let (source, cursor) = btree_cursor(&mut slot.cursor)?;
    let mut key = unpacked(&info, &fields, Ordering::Equal);
    let order = with_source(host, source, |host| {
        let access = host.column_index_access(source)?;
        cursor.seek_index(
            access.tree,
            access.guard,
            &mut key,
            &mut |bytes, key| access.records.compare(bytes, key),
        )
    })?;
    let found = order == Ordering::Equal;
    slot.null_row = !found;
    slot.execution.seek_result = order;
    slot.execution.invalidate_position();
    let branch = match op.opcode {
        Opcode::Found => found,
        Opcode::NoConflict => !found || fields.iter().any(Value::is_null),
        Opcode::IfNoHope if found => {
            slot.execution.btree.seek_hit = count;
            false
        }
        _ => !found,
    };
    Ok(if branch {
        Flow::Jump(op.p2.as_address()?)
    } else {
        Flow::Next
    })
}

fn read_record(cursor: &mut BtCursor, tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<Vec<u8>> {
    let size = cursor.payload_size(tree, guard)?;
    if i64::from(size) > cursor.max_record_size(tree, guard)? {
        return Err(corrupt("invalid B-tree record size"));
    }
    let size = size as usize;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(size)?;
    bytes.resize(size, 0);
    cursor.read_payload(tree, guard, 0, &mut bytes)?;
    Ok(bytes)
}

fn seek_scan(
    frame: &mut FrameView<'_>,
    next: Option<&Instruction>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let seek = next
        .filter(|seek| seek.opcode == Opcode::SeekGE)
        .ok_or_else(|| invalid("SeekScan must be followed by SeekGE"))?;
    let id = seek.p1.as_cursor()?;
    let first = seek.p3.as_register()?;
    let count = unsigned(p4_int(seek)?)? as usize;
    let miss = seek.p2.as_address()?;
    let hit = op.p2.as_address()?;
    let mut steps = unsigned(op.p1.as_i32()?)?;
    let registers = &*frame.registers;
    let slot = frame
        .cursors
        .get_mut(id.0 as usize)
        .and_then(Option::as_mut)
        .ok_or_else(|| invalid("SeekScan cursor is not open"))?;
    let info = slot
        .execution
        .key
        .clone()
        .ok_or_else(|| invalid("SeekScan requires an index cursor"))?;
    if count == 0 || count > index_fields(&info)?.len() || steps == 0 {
        return Err(invalid("invalid SeekScan key width or step count"));
    }
    let (source, cursor) = btree_cursor(&mut slot.cursor)?;
    if sqlite3_btree_cursor_has_moved(Some(cursor)) {
        return Ok(Flow::Next);
    }
    let fields = register_key(registers, first, count)?;
    with_source(host, source, |host| {
        let access = host.column_index_access(source)?;
        let mut key = unpacked(&info, &fields, Ordering::Equal);
        loop {
            let bytes = read_record(cursor, access.tree, access.guard)?;
            let order = access.records.compare(&bytes, &mut key)?;
            if let Some(code) = key.error {
                return Err(DbError::new(code, "index record comparison failed"));
            }
            match order {
                Ordering::Equal => return Ok(Flow::Jump(hit)),
                Ordering::Greater => return Ok(Flow::Jump(if op.p5 == 0 { miss } else { hit })),
                Ordering::Less if steps == 0 => return Ok(Flow::Next),
                Ordering::Less => {}
            }
            steps -= 1;
            slot.execution.invalidate_column_cache();
            if with_index_ops(access.records, |ops| {
                cursor.next(access.tree, access.guard, 0, Some(ops))
            })? == CursorPosition::End
            {
                return Ok(Flow::Jump(miss));
            }
        }
    })
}

fn new_rowid(
    frame: &mut FrameView<'_>,
    root: Option<&mut [Mem<'static>]>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let counter = match op.p3.as_i32()? {
        0 => None,
        _ => Some(op.p3.as_register()?),
    };
    let slot = frame
        .cursors
        .get_mut(op.p1.as_cursor()?.0 as usize)
        .and_then(Option::as_mut)
        .ok_or_else(|| invalid("NewRowid cursor is not open"))?;
    if slot.execution.key.is_some() {
        return Err(invalid("NewRowid requires a table cursor"));
    }
    let state = &mut slot.execution.btree;
    let (source, cursor) = btree_cursor(&mut slot.cursor)?;
    let mut rowid = 0;
    if !state.random_rowids {
        with_source(host, source, |host| {
            let (tree, guard) = host.btree(source)?;
            if cursor.last(tree, guard)? == CursorPosition::End {
                rowid = 1;
            } else {
                let largest = cursor.integer_key(tree, guard)?;
                if let Some(next) = largest.checked_add(1) {
                    rowid = next;
                } else {
                    state.random_rowids = true;
                }
            }
            Ok(())
        })?;
    }
    let random = state.random_rowids;
    if random && counter.is_none() {
        rowid = with_source(host, source, |host| {
            for _ in 0..100 {
                let mut bytes = [0; 8];
                host.random_bytes(&mut bytes)?;
                let candidate = (i64::from_ne_bytes(bytes) & (i64::MAX >> 1)) + 1;
                let (tree, guard) = host.btree(source)?;
                if cursor.seek_table(tree, guard, candidate, false)? != Ordering::Equal {
                    return Ok(candidate);
                }
            }
            Err(rowid_full())
        })?;
    }
    if let Some(counter) = counter {
        let registers = root.unwrap_or(frame.registers);
        let cell = &mut registers[register_index(counter, registers.len())?];
        cell.integerify();
        let next = cell
            .int_value()
            .checked_add(1)
            .filter(|_| !random)
            .ok_or_else(rowid_full)?;
        rowid = rowid.max(next);
        cell.set_int64(rowid);
    }
    slot.execution.invalidate_position();
    slot.execution.seek_result = Ordering::Equal;
    register_mut(frame, op.p2.as_register()?)?.set_int64(rowid);
    Ok(Flow::Next)
}

fn rowid_full() -> DbError {
    DbError::new(ResultCode::FULL, "database or disk is full")
}

struct InsertRecord<'a> {
    bytes: Cow<'a, [u8]>,
    zero_tail: usize,
}

impl<'a> InsertRecord<'a> {
    fn new(mem: &'a Mem<'_>) -> DbResult<Self> {
        if let Some(bytes) = mem.callback_value().borrowed_blob() {
            return Ok(Self {
                bytes: Cow::Borrowed(bytes),
                zero_tail: 0,
            });
        }
        let (bytes, tail) = match snapshot(mem)? {
            Value::Null | Value::NoChange => (Vec::new(), 0),
            Value::Text { bytes, .. } | Value::Blob(bytes) => (bytes, 0),
            Value::ZeroBlob(tail) => (Vec::new(), tail),
            Value::BlobWithZeros { prefix, tail } => (prefix, tail),
            _ => return Err(invalid("Insert needs a blob or empty record payload")),
        };
        Ok(Self {
            bytes: Cow::Owned(bytes),
            zero_tail: usize::try_from(tail)
                .map_err(|_| DbError::new(ResultCode::TOOBIG, "record zero tail is too large"))?,
        })
    }
}

fn change_site(
    host: &mut dyn VmHost,
    op: &Instruction,
    source: BtreeSource,
    operation: ChangeOp,
    trigger_depth: usize,
) -> DbResult<Option<(ChangeSite, bool, bool)>> {
    let P4::Table(table) = op.p4 else {
        return Ok(None);
    };
    let host = services(host)?;
    let Some((pre, post)) = super::helpers::update_hook_flags(host) else {
        return Ok(None);
    };
    let database = hook_database(host, source)?;
    Ok(Some((
        ChangeSite {
            operation,
            database,
            table,
            old_rowid: None,
            new_rowid: None,
            trigger_depth,
        },
        pre,
        post,
    )))
}

fn hook_database(host: &dyn TransactionCursorServices, source: BtreeSource) -> DbResult<DbId> {
    if host.expired() {
        return Err(DbError::new(
            ResultCode::SCHEMA,
            "database schema has changed",
        ));
    }
    let BtreeSource::Database(database) = source else {
        return Err(invalid("update hook requires a persistent table"));
    };
    Ok(database)
}

fn insert(
    frame: &mut FrameView<'_>,
    trigger_depth: usize,
    op: &Instruction,
    preupdate_columns: Option<NonZeroU16>,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let flags = u8::try_from(op.p5).map_err(|_| invalid("invalid Insert flags"))?;
    let id = op.p1.as_cursor()?;
    let rowid = register(frame, op.p3.as_register()?)?
        .as_integer()
        .ok_or_else(|| invalid("Insert rowid must be an integer"))?;
    let slot = slot(frame, id)?;
    let (source, _) = btree_cursor(&mut slot.cursor)?;
    let rowid_table = slot.execution.key.is_none();
    if slot.execution.deferred.is_some() || (flags & OPFLAG_ISNOOP == 0 && !rowid_table) {
        return Err(invalid("Insert requires a positioned table cursor"));
    }
    let operation = if flags & OPFLAG_ISUPDATE == 0 {
        ChangeOp::Insert
    } else {
        ChangeOp::Update
    };
    let data = op.p2.as_register()?;
    let mut post_update = None;
    if let Some(columns) = preupdate_columns {
        let P4::Bytes(table) = &op.p4 else {
            return Err(invalid("named preupdate insert requires a table name"));
        };
        let host = services(host)?;
        if host.has_pre_update_hook() {
            let database = hook_database(host, source)?;
            if operation == ChangeOp::Insert {
                if !rowid_table {
                    return Err(invalid("named preupdate insert requires a rowid table"));
                }
                let record = InsertRecord::new(register(frame, data)?)?;
                host.pre_update_insert(&PreUpdateInsert {
                    database,
                    table,
                    columns: columns.get(),
                    rowid,
                    trigger_depth,
                    record: &record.bytes,
                    zero_tail: record.zero_tail,
                })?;
            }
        }
    } else if let Some((mut site, pre, post)) =
        change_site(host, op, source, operation, trigger_depth)?
    {
        site.new_rowid = rowid_table.then_some(rowid);
        if pre && operation == ChangeOp::Insert {
            let record = InsertRecord::new(register(frame, data)?)?;
            services(host)?.pre_update(
                &site,
                None,
                Some(PreUpdateInput::Record(&record.bytes, record.zero_tail)),
            )?;
        }
        post_update = post.then_some(site);
    }
    if flags & OPFLAG_ISNOOP != 0 {
        return Ok(Flow::Next);
    }
    if flags & OPFLAG_NCHANGE != 0 {
        *frame.changes = frame.changes.wrapping_add(1);
        if flags & OPFLAG_LASTROWID != 0 {
            services(host)?.set_last_insert_rowid(rowid);
        }
    }
    // Borrow the input register and destination cursor independently.
    let register = &frame.registers[register_index(data, frame.registers.len())?];
    let record = InsertRecord::new(register)?;
    let slot = frame
        .cursors
        .get_mut(id.0 as usize)
        .and_then(Option::as_mut)
        .ok_or_else(|| invalid("Insert cursor is not open"))?;
    let (_, cursor) = btree_cursor(&mut slot.cursor)?;
    let payload = BtreePayload::Table {
        rowid,
        data: &record.bytes,
        zero_tail: record.zero_tail,
    };
    let hint = InsertHint {
        flags: flags & (OPFLAG_APPEND | OPFLAG_SAVEPOSITION | OPFLAG_PREFORMAT),
        seek: if flags & OPFLAG_USESEEKRESULT != 0 {
            slot.execution.seek_result
        } else {
            Ordering::Equal
        },
    };
    let result = with_source(host, source, |host| {
        host.insert_table_row(source, cursor, &payload, hint)
    });
    slot.execution.invalidate_position();
    result?;
    if let Some(site) = post_update {
        services(host)?.post_update(&site);
    }
    Ok(Flow::Next)
}

fn row_cell(
    frame: &FrameView<'_>,
    next: Option<&Instruction>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let destination = op.p1.as_cursor()?;
    let origin = op.p2.as_cursor()?;
    let next = next.ok_or_else(|| invalid("missing RowCell insert"))?;
    if !matches!(next.opcode, Opcode::Insert | Opcode::IdxInsert)
        || next.p1.as_cursor()? != destination
        || next.p5 & u16::from(OPFLAG_PREFORMAT) == 0
        || (op.p3.as_i32()? > 0) != (next.opcode == Opcode::Insert)
    {
        return Err(invalid(
            "RowCell must prefix a matching preformatted insert",
        ));
    }
    let rowid = if op.p3.as_i32()? == 0 {
        0
    } else {
        register(frame, op.p3.as_register()?)?
            .as_integer()
            .ok_or_else(|| invalid("RowCell rowid must be an integer"))?
    };
    let get = |id: CursorId| match &frame
        .cursors
        .get(id.0 as usize)
        .and_then(Option::as_ref)
        .ok_or_else(|| invalid("RowCell cursor is not open"))?
        .cursor
    {
        VmCursor::Btree { source, cursor } => Ok((*source, cursor)),
        _ => Err(invalid("RowCell requires B-tree cursors")),
    };
    let (dest_source, dest) = get(destination)?;
    let (src_source, src) = get(origin)?;
    let transfer = |host: &mut dyn VmHost| {
        if dest_source == src_source {
            let (tree, guard) = host.btree(dest_source)?;
            mutation::transfer_row(tree, guard, dest, tree, guard, src, rowid)
        } else {
            let ((dest_tree, dg), (src_tree, sg)) =
                services(host)?.btree_pair(dest_source, src_source)?;
            mutation::transfer_row(dest_tree, dg, dest, src_tree, sg, src, rowid)
        }
    };
    with_source(host, dest_source, |host| {
        if src_source == dest_source {
            transfer(host)
        } else {
            with_source(host, src_source, transfer)
        }
    })?;
    Ok(Flow::Next)
}

fn delete(
    frame: &mut FrameView<'_>,
    trigger_depth: usize,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let flags = op.p2.as_i32()?;
    let mutate = u8::try_from(op.p5)
        .ok()
        .filter(|flags| flags & !(OPFLAG_SAVEPOSITION | OPFLAG_AUXDELETE) == 0)
        .ok_or_else(|| invalid("invalid Delete flags"))?;
    let id = op.p1.as_cursor()?;
    let registers = &*frame.registers;
    let slot = frame
        .cursors
        .get_mut(id.0 as usize)
        .and_then(Option::as_mut)
        .ok_or_else(|| invalid("Delete cursor is not open"))?;
    let (source, cursor) = btree_cursor(&mut slot.cursor)?;
    if slot.execution.deferred.is_some() {
        return Err(invalid("Delete requires a positioned cursor"));
    }
    let operation = if flags & i32::from(OPFLAG_ISUPDATE) != 0 {
        ChangeOp::Update
    } else {
        ChangeOp::Delete
    };
    let mut hook = change_site(host, op, source, operation, trigger_depth)?;
    if let Some((site, pre, _)) = &mut hook {
        let table = slot.execution.key.is_none();
        let state = &mut slot.execution.btree;
        if table && mutate & OPFLAG_SAVEPOSITION != 0 {
            let (tree, guard) = host.btree(source)?;
            state.moveto_target = cursor.integer_key(tree, guard)?;
        }
        site.old_rowid = table.then_some(state.moveto_target);
        if *pre {
            pre_update_delete(op, host, site, PreUpdateRecord(cursor), registers)?;
        }
    }
    if flags & i32::from(OPFLAG_ISNOOP) != 0 {
        return Ok(Flow::Next);
    }
    delete_record(slot, source, mutate, host)?;
    if flags & i32::from(OPFLAG_NCHANGE) != 0 {
        *frame.changes = frame.changes.wrapping_add(1);
        if let Some((mut site, _, true)) = hook {
            if site.old_rowid.is_some() {
                site.operation = ChangeOp::Delete;
                site.new_rowid = None;
                services(host)?.post_update(&site);
            }
        }
    }
    Ok(Flow::Next)
}

fn pre_update_delete(
    op: &Instruction,
    host: &mut dyn VmHost,
    site: &mut ChangeSite,
    old_record: PreUpdateRecord<'_>,
    registers: &[Mem<'static>],
) -> DbResult<()> {
    let host = services(host)?;
    if site.operation != ChangeOp::Update {
        return host.pre_update(site, Some(old_record), None);
    }
    let key = register_index(op.p3.as_register()?, registers.len())?;
    let get = |index| {
        registers
            .get(index)
            .ok_or_else(|| invalid("pre-update register is outside the active frame"))
    };
    if site.old_rowid.is_some() {
        site.new_rowid = Some(
            get(key)?
                .as_integer()
                .ok_or_else(|| invalid("new UPDATE rowid must be an integer"))?,
        );
    }
    host.pre_update(
        site,
        Some(old_record),
        Some(PreUpdateInput::Columns(UpdatedColumns(
            &registers[key + 1..],
        ))),
    )
}

fn delete_record(
    slot: &mut CursorSlot,
    source: BtreeSource,
    mutate: u8,
    host: &mut dyn VmHost,
) -> DbResult<()> {
    let (_, cursor) = btree_cursor(&mut slot.cursor)?;
    let result = with_source(host, source, |host| {
        if slot.execution.key.is_some() {
            let (access, busy) = host.sorter_index_schema_host()?.index_insert_access(source)?;
            with_index_ops(access.records, |ops| {
                mutation::delete_with_busy(access.tree, access.guard, cursor, mutate, Some(ops), busy)
            })
        } else {
            host.delete_table_row(source, cursor, mutate)
        }
    });
    slot.execution.invalidate_column_cache();
    slot.execution.seek_result = Ordering::Equal;
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{Operand, ProgramBuilder, ProgramLayout};
    use crate::vdbe::{
        FinalizationRun, HaltContext, LockedRun, SorterCursor, Step, TransactionCursorHost,
        TriggerCounters, VirtualCursorId, VmFinalizationHost, VmSite,
    };
    use crate::vdbeapi::{Statement, StatementHost};
    use crate::vdbeaux::{
        part_01::PreparedCode,
        part_02::{ReprepareInput, StatementMetadata},
    };
    use crate::vdbeint::{ExplainMode, IndexSorterCursor, SorterHost, PREPARE_SAVESQL};
    use core::sqliteint::{
        ConnectionId, Encoding, KeyCollation, KeyField, PrepareFlags, Schema, SortFlags,
        StatementId,
    };
    use core::vdbemem::ValueSettings;
    use storage::btmutex::BtreeLocks;
    use storage::btree::{
        cursor::close_cursor,
        transaction::{begin_transaction, open, BeginOptions},
        BTREE_INTKEY, BTREE_MEMORY,
    };
    use vfs::{os::OpenFlags, os_unix::part_02::UnixVfs};

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Event {
        Virtual(SavepointOp, i32),
        Trip(DbId, bool),
        Savepoint(DbId, SavepointOp, i32),
        ResetAll,
        ResetOne(DbId),
        Expire,
        Rollback,
        StatementConstraints(NonZeroU32, (i64, i64)),
        SorterOpen(Option<NonZeroU16>),
        SorterClose,
        NamedPreUpdate {
            database: DbId,
            table: Vec<u8>,
            columns: u16,
            rowid: i64,
            depth: usize,
            record: Vec<u8>,
        },
    }

    #[derive(Default)]
    struct Host<'a> {
        state: TransactionState,
        interrupt: InterruptFlag,
        counters: TriggerCounters,
        events: Vec<Event>,
        lock_masks: Vec<DbMask>,
        deferred_error: Option<DbError>,
        virtual_error: Option<DbError>,
        pending: Option<AutocommitChange>,
        finish_once: Option<HaltOutcome>,
        begin_once: Option<DbError>,
        begins: Vec<(DbId, TransactionRequest)>,
        halted_with: Vec<Option<ResultCode>>,
        abort_logs: Vec<ResultCode>,
        api_code: Option<ResultCode>,
        use_statement_journal: bool,
        finished_journal: Option<NonZeroU32>,
        cookie: Option<i32>,
        schema: Schema,
        sorter_events: Arc<std::sync::Mutex<Vec<Event>>>,
        tree: Option<(&'a mut Btree, &'a BtreeGuard<'a>)>,
        inspect_preupdate: bool,
        preupdate_seen: bool,
        named_preupdate_table: Option<(DbId, u32)>,
    }

    struct TestSorter(Arc<std::sync::Mutex<Vec<Event>>>);

    impl SorterCursor for TestSorter {
        fn write(&mut self, _: &Mem<'_>) -> DbResult<()> {
            Err(invalid("unexpected sorter write"))
        }

        fn rewind(&mut self) -> DbResult<bool> {
            Err(invalid("unexpected sorter rewind"))
        }

        fn next(&mut self) -> DbResult<bool> {
            Err(invalid("unexpected sorter next"))
        }

        fn row_key(&mut self, _: &mut Mem<'_>) -> DbResult<()> {
            Err(invalid("unexpected sorter row key"))
        }

        fn reset(&mut self) {
            panic!("unexpected sorter reset");
        }

        fn close(self: Box<Self>) -> DbResult<()> {
            self.0.lock().unwrap().push(Event::SorterClose);
            Ok(())
        }
    }

    impl IndexSorterCursor for TestSorter {
        fn compare_prefix(&mut self, _: &Mem<'_>, _: NonZeroU16) -> DbResult<Ordering> {
            Err(invalid("unexpected sorter comparison"))
        }
    }

    impl VmHost for Host<'_> {
        fn transaction_cursor_host(&mut self) -> DbResult<&mut dyn TransactionCursorHost> {
            Ok(self)
        }

        fn with_btree_locks(&mut self, mask: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
            self.lock_masks.push(mask);
            run(self);
            Ok(())
        }

        fn sorter_host(&mut self) -> DbResult<&mut dyn SorterHost> {
            Ok(self)
        }

        fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
            let db = self.named_preupdate_table.map_or(DbId::MAIN, |(db, _)| db);
            assert_eq!(source, BtreeSource::Database(db));
            let (tree, guard) = self.tree.as_mut().expect("unexpected B-tree access");
            Ok((tree, guard))
        }

        fn close_btree_cursor(&mut self, source: BtreeSource, cursor: BtCursor) -> DbResult<()> {
            let (tree, guard) = self.btree(source)?;
            close_cursor(tree, guard, cursor).map(drop)
        }

        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn trigger_counters(&self) -> TriggerCounters {
            self.counters
        }

        fn publish_trigger_changes(&mut self, changes: i64) {
            self.counters.changes = changes;
        }

        fn restore_trigger_counters(&mut self, counters: TriggerCounters) {
            self.counters = counters;
        }

        fn finish_statement(&mut self, context: HaltContext<'_>) -> HaltOutcome {
            self.finished_journal = context.statement_journal;
            self.halted_with.push(context.error.map(|error| error.code));
            let outcome = self.finish_once.take().unwrap_or(HaltOutcome::Complete);
            if let Some(change) = self.pending.take() {
                change.finish(&mut self.state, &outcome, context.error.is_some());
            }
            outcome
        }

        fn report_abort(&mut self, _: VmSite, error: &DbError) {
            self.abort_logs.push(error.code);
        }

        fn protect_corrupt_transaction(&mut self) {
            self.state.corrupt_readonly |= !self.state.autocommit;
        }

        fn virtual_transaction(&mut self, transaction: VirtualTransaction) -> DbResult<()> {
            let VirtualTransaction::Savepoint { operation, index } = transaction else {
                return Err(invalid("expected a virtual-table savepoint"));
            };
            self.events.push(Event::Virtual(operation, index));
            self.virtual_error.take().map_or(Ok(()), Err)
        }

        fn schema(&self, _db: DbId) -> DbResult<&Schema> {
            Ok(&self.schema)
        }

        fn reset_schema(&mut self, db: DbId) -> DbResult<()> {
            self.events.push(Event::ResetOne(db));
            self.schema.cookie = self.cookie.unwrap_or_default();
            Ok(())
        }
    }

    impl VmFinalizationHost for Host<'_> {
        fn with_finalization_locks(&mut self, _: DbMask, _: &mut FinalizationRun<'_>) {
            panic!("test does not force terminal cleanup");
        }
        fn dispose_virtual_cursor(&mut self, _: VirtualCursorId) {
            panic!("test does not open virtual cursors");
        }
        fn discard_statement(&mut self, _: HaltContext<'_>) -> DbResult<()> {
            panic!("test does not force terminal cleanup");
        }
    }

    impl StatementHost for Host<'_> {
        fn set_api_result(&mut self, code: ResultCode, _: Option<&DbError>) {
            self.api_code = Some(code);
        }
        fn set_api_code(&mut self, code: ResultCode) {
            self.api_code = Some(code);
        }
        fn trigger_eqp(&self) -> bool {
            false
        }
        fn log_misuse(&mut self, error: &DbError, _: Option<&[u8]>) {
            panic!("unexpected misuse: {error:?}");
        }
        fn active_statement_count(&self) -> usize {
            0
        }
        fn enter_execution(&mut self) {}
        fn leave_execution(&mut self) {}
        fn profile_enabled(&self) -> bool {
            false
        }
        fn profile_clock(&mut self) -> Option<i64> {
            None
        }
        fn legacy_profile(&mut self, _: &[u8], _: i64) {}
        fn trace_profile(&mut self, _: StatementId, _: i64) {}
        fn autocommit(&self) -> bool {
            self.state.autocommit
        }
        fn wal_database_count(&self) -> usize {
            0
        }
        fn take_wal_frames(&mut self, _: usize) -> u32 {
            unreachable!()
        }
        fn wal_callback(&mut self, _: usize, _: u32) -> DbResult<()> {
            unreachable!()
        }
        fn reprepare(
            &mut self,
            _: ReprepareInput<'_>,
            _: &[Mem<'static>],
            _: Option<ExplainMode>,
        ) -> DbResult<PreparedCode> {
            unreachable!()
        }
        fn display_p4(&mut self, _: &P4) -> DbResult<Option<Vec<u8>>> {
            unreachable!()
        }
        fn column_malloc_failure(&mut self) {
            unreachable!()
        }
    }

    impl TransactionCursorHost for Host<'_> {
        fn transaction_cursor_services(&mut self) -> DbResult<&mut dyn TransactionCursorServices> {
            Ok(self)
        }
    }

    impl SorterHost for Host<'_> {
        fn open_sorter(
            &mut self,
            _key: Arc<KeyInfo>,
            stable_prefix: Option<NonZeroU16>,
        ) -> DbResult<Box<dyn IndexSorterCursor>> {
            self.sorter_events
                .lock()
                .unwrap()
                .push(Event::SorterOpen(stable_prefix));
            Ok(Box::new(TestSorter(self.sorter_events.clone())))
        }
    }

    impl TransactionCursorServices for Host<'_> {
        fn transaction_state(&mut self) -> &mut TransactionState {
            &mut self.state
        }

        fn check_deferred_foreign_keys(&mut self) -> DbResult<()> {
            self.deferred_error.take().map_or(Ok(()), Err)
        }

        fn rollback_all(&mut self, code: ResultCode) {
            assert_eq!(code, ABORT_ROLLBACK);
            self.events.push(Event::Rollback);
        }

        fn stage_autocommit(&mut self, change: AutocommitChange) {
            assert!(self.pending.replace(change).is_none());
            change.stage(&mut self.state);
        }

        fn begin_database(&mut self, db: DbId, mode: TransactionRequest) -> DbResult<Option<i32>> {
            self.begins.push((db, mode));
            self.begin_once.take().map_or(Ok(self.cookie), Err)
        }

        fn uses_statement_journal(&self) -> bool {
            self.use_statement_journal
        }

        fn remember_statement_constraints(&mut self, token: NonZeroU32, deferred: (i64, i64)) {
            self.events
                .push(Event::StatementConstraints(token, deferred));
        }

        fn trip_savepoint_cursors(
            &mut self,
            db: DbId,
            code: ResultCode,
            write_only: bool,
        ) -> DbResult<()> {
            assert_eq!(code, ABORT_ROLLBACK);
            self.events.push(Event::Trip(db, write_only));
            Ok(())
        }

        fn apply_savepoint(&mut self, db: DbId, op: SavepointOp, index: i32) -> DbResult<()> {
            self.events.push(Event::Savepoint(db, op, index));
            Ok(())
        }

        fn expire_and_reset_schemas(&mut self) -> DbResult<()> {
            self.events.push(Event::ResetAll);
            self.state.schema_changed = false;
            Ok(())
        }

        fn expired(&self) -> bool {
            self.events.contains(&Event::Expire)
        }

        fn expire_on_schema_mismatch(&mut self) {
            self.events.push(Event::Expire);
        }

        fn schema_parse_active(&self) -> bool {
            false
        }

        fn schema_cookie_written(&mut self, _db: DbId, cookie: i32) {
            self.schema.cookie = cookie;
        }

        fn file_format_written(&mut self, _db: DbId, format: u8) {
            self.schema.file_format = format;
        }

        fn expire_for_temp_cookie(&mut self) {
            self.events.push(Event::Expire);
        }

        fn btree_with_interrupt(
            &mut self,
            source: BtreeSource,
        ) -> DbResult<(AdmittedTree<'_>, &InterruptFlag)> {
            assert_eq!(source, BtreeSource::Database(DbId::MAIN));
            let (tree, guard) = self.tree.as_ref().expect("unexpected B-tree access");
            Ok(((tree, guard), &self.interrupt))
        }

        fn btree_pair(
            &mut self,
            _destination: BtreeSource,
            _source: BtreeSource,
        ) -> DbResult<(AdmittedTree<'_>, AdmittedTree<'_>)> {
            Err(invalid("the fixture has no physical B-tree"))
        }

        fn has_pre_update_hook(&self) -> bool {
            self.inspect_preupdate
        }

        fn has_update_hook(&self) -> bool {
            self.named_preupdate_table.is_some()
        }

        fn trigger_depth(&self) -> usize {
            0
        }

        fn pre_update(
            &mut self,
            site: &ChangeSite,
            old_record: Option<PreUpdateRecord<'_>>,
            new_record: Option<PreUpdateInput<'_>>,
        ) -> DbResult<()> {
            use crate::vdbeapi::{PreUpdateColumn, PreUpdateRow, PreUpdateRows, PreUpdateSide};
            assert!(self.inspect_preupdate);
            assert!(old_record.is_some());
            assert_eq!(
                (site.operation, site.old_rowid, site.new_rowid),
                (ChangeOp::Update, Some(3), Some(3))
            );
            let Some(PreUpdateInput::Columns(registers)) = new_record else {
                panic!("expected register-backed UPDATE");
            };
            let info = KeyInfo::PreUpdate {
                encoding: Encoding::Utf8,
                key_fields: 1,
            };
            let rows = PreUpdateRows {
                columns: &[PreUpdateColumn {
                    old_slot: Some(0),
                    new_slot: Some(0),
                    real_affinity: false,
                    old_default: None,
                }],
                rowid_alias: None,
                old: None,
                new: Some(PreUpdateSide::new(
                    PreUpdateRow::UpdatedColumns(registers),
                    &info,
                    1,
                    Some(3),
                    1,
                )),
            };
            let event = core::sqliteint::PreUpdate {
                op: site.operation,
                database: b"main",
                table: b"source",
                old_rowid: site.old_rowid,
                new_rowid: site.new_rowid,
                column_count: 1,
                trigger_depth: 0,
                blob_write_column: None,
                values: &rows,
            };
            let mut cell = crate::vdbeapi::preupdate_new(Some(&event), 0)?;
            assert!(crate::vdbeapi::value_frombind(&cell));
            assert_eq!(
                crate::vdbeapi::value_numeric_type(&mut cell)?,
                crate::vdbeapi::ValueType::Integer
            );
            self.preupdate_seen = true;
            Ok(())
        }

        fn pre_update_insert(&mut self, insert: &PreUpdateInsert<'_>) -> DbResult<()> {
            assert!(self.inspect_preupdate);
            let (_, root) = self
                .named_preupdate_table
                .expect("unexpected named preupdate");
            let (tree, guard) = self.btree(BtreeSource::Database(insert.database))?;
            let mut reader = open_cursor_locked(tree, guard, root, 0, None)?;
            let found = reader.seek_table(tree, guard, insert.rowid, false)?;
            close_cursor(tree, guard, reader)?;
            assert_ne!(found, Ordering::Equal, "preupdate must precede the write");

            let mut record = insert.record.to_vec();
            record.resize(record.len() + insert.zero_tail, 0);
            self.events.push(Event::NamedPreUpdate {
                database: insert.database,
                table: insert.table.to_vec(),
                columns: insert.columns,
                rowid: insert.rowid,
                depth: insert.trigger_depth,
                record,
            });
            Ok(())
        }

        fn post_update(&mut self, _site: &ChangeSite) {
            panic!("unexpected update hook");
        }

        fn set_last_insert_rowid(&mut self, rowid: i64) {
            self.counters.last_rowid = rowid;
        }
    }

    fn savepoint_op(operation: SavepointOp, name: &[u8]) -> Instruction {
        let mut op = Instruction::new(Opcode::Savepoint, operation as i32, 0, 0);
        op.p4 = P4::Bytes(name.into());
        op
    }

    fn vm(host: &Host<'_>, operations: impl IntoIterator<Item = Instruction>) -> VmState {
        let mut program = ProgramBuilder::new(ProgramLayout::default());
        for op in operations {
            program.emit(op).unwrap();
        }
        VmState::new(Arc::new(program.finish().unwrap()), host).unwrap()
    }

    #[test]
    fn named_insert_reports_preupdate_before_write_without_catalog_or_update_hook() {
        use Opcode::*;
        let mut locks = BtreeLocks::default();
        let mut tree = open(
            &mut locks,
            Arc::new(UnixVfs::default()),
            None,
            BTREE_MEMORY,
            OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        begin_transaction(
            &mut tree,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        let root = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let db = DbId::new(2).unwrap();
        let mut host = Host {
            tree: Some((&mut tree, &guard)),
            inspect_preupdate: true,
            named_preupdate_table: Some((db, root)),
            ..Default::default()
        };
        let mut builder = ProgramBuilder::new(ProgramLayout {
            registers: 5,
            cursors: 1,
            result_columns: 1,
            ..Default::default()
        });
        let string = |register, bytes: &[u8]| {
            let mut op = Instruction::new(String8, 0, register, 0);
            op.p4 = P4::Bytes(bytes.into());
            op
        };
        let mut open = Instruction::new(OpenWrite, 0, root.try_into().unwrap(), 0);
        open.p3 = Operand::Database(db);
        for op in [
            open,
            string(1, b"items"),
            Instruction::new(Null, 0, 2, 0),
            string(3, b"19"),
            Instruction::new(MakeRecord, 1, 3, 4),
        ] {
            builder.emit(op).unwrap();
        }
        for rowid in [11, 12] {
            builder
                .emit(Instruction::new(Integer, rowid, 5, 0))
                .unwrap();
            builder
                .emit_preupdate_insert(
                    Instruction::new(Insert, 0, 4, 5),
                    b"sqlite_stat1"[..].into(),
                    NonZeroU16::new(3).unwrap(),
                )
                .unwrap();
            builder.emit(Instruction::new(ResultRow, 5, 1, 0)).unwrap();
        }
        builder.emit(Instruction::new(Halt, 0, 0, 0)).unwrap();
        let mut vm = VmState::new(Arc::new(builder.finish().unwrap()), &host).unwrap();

        assert!(matches!(vm.step(&mut host).unwrap(), Step::Row(_)));
        let [Event::NamedPreUpdate {
            database,
            table,
            columns,
            rowid,
            depth,
            record,
        }] = host.events.as_slice()
        else {
            panic!("expected exactly one named preupdate event");
        };
        assert_eq!(
            (*database, table.as_slice(), *columns, *rowid, *depth),
            (db, b"sqlite_stat1".as_slice(), 3, 11, 0)
        );
        let values = crate::vdbeapi::unpack_preupdate_record(
            &KeyInfo::PreUpdate {
                encoding: Encoding::Utf8,
                key_fields: *columns,
            },
            record,
        )
        .unwrap();
        assert_eq!(
            values,
            [
                Value::Text {
                    bytes: b"items".to_vec(),
                    encoding: Encoding::Utf8
                },
                Value::Null,
                Value::Text {
                    bytes: b"19".to_vec(),
                    encoding: Encoding::Utf8
                },
            ]
        );
        host.inspect_preupdate = false;
        assert!(matches!(vm.step(&mut host).unwrap(), Step::Row(_)));
        assert_eq!(host.events.len(), 1);
        assert!(matches!(vm.step(&mut host).unwrap(), Step::Done));
        let (tree, guard) = host.tree.as_mut().unwrap();
        let mut reader = open_cursor_locked(tree, guard, root, 0, None).unwrap();
        for rowid in [11, 12] {
            assert_eq!(
                reader.seek_table(tree, guard, rowid, false).unwrap(),
                Ordering::Equal
            );
        }
        close_cursor(tree, guard, reader).unwrap();
    }

    #[test]
    fn incremental_blob_reseeks_with_live_cursor_and_finalizes_with_io_status() {
        use Opcode::*;
        let mut locks = BtreeLocks::default();
        let mut tree = open(
            &mut locks,
            Arc::new(UnixVfs::default()),
            None,
            BTREE_MEMORY,
            OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        begin_transaction(
            &mut tree,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        let root = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let mut writer = open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
        for (rowid, data) in [
            (-7, b"\x03\x01\x12\x09abc".as_slice()),
            (i64::MAX, b"\x03\x15\x11prefok"),
            (8, b"\x02\x01\x09"),
        ] {
            mutation::insert(
                &mut tree,
                &guard,
                &mut writer,
                &BtreePayload::Table {
                    rowid,
                    data,
                    zero_tail: 0,
                },
                InsertHint {
                    flags: 0,
                    seek: Ordering::Equal,
                },
                None,
            )
            .unwrap();
        }
        close_cursor(&tree, &guard, writer).unwrap();
        let mut host = Host {
            tree: Some((&mut tree, &guard)),
            ..Default::default()
        };

        let mut program = ProgramBuilder::new(ProgramLayout {
            registers: 1,
            cursors: 1,
            ..Default::default()
        });
        let miss = program.new_label().unwrap();
        let entry = program.emit_op2(Transaction, 0, 1).unwrap();
        let mut open = Instruction::new(OpenWrite, 0, i32::try_from(root).unwrap(), 0);
        open.p4 = P4::Int32(3);
        program.emit(open).unwrap();
        let mut seek = Instruction::new(NotExists, 0, 0, 1);
        seek.p2 = Operand::Label(miss);
        let seek_pc = program.emit(seek).unwrap();
        program.emit_op3(Column, 0, 2, 1).unwrap();
        program.emit_op2(ResultRow, 1, 0).unwrap();
        program.resolve_label(miss).unwrap();
        program.emit(Instruction::new(Halt, 0, 0, 0)).unwrap();
        let program = Arc::new(program.finish().unwrap());
        let statement = |host: &Host<'_>| {
            let code = PreparedCode {
                program: Arc::clone(&program),
                columns: Default::default(),
                variable_names: Default::default(),
                metadata: StatementMetadata::new(PrepareFlags(0)),
                reprepare_on_bind: Default::default(),
                uses_statement_journal: false,
                max_arguments: 0,
                explain: None,
            };
            Statement::new(
                StatementId(1),
                ConnectionId(1),
                code.into_ready(host).unwrap(),
            )
        };
        let mut stmt = statement(&host);
        assert!(matches!(stmt.seek_blob_row(&mut host, entry, -7),
            Err(error) if error.code == ResultCode::MISUSE));
        assert!(host.begins.is_empty());
        assert!(matches!(
            stmt.seek_blob_row(&mut host, seek_pc, -7),
            Ok(Step::Row(row)) if row.is_empty()
        ));
        stmt.with_blob_cursor(1, |source, cursor, serial, offset| {
            assert_eq!((serial, offset), (18, 4));
            let (tree, guard) = host.btree(source)?;
            mutation::mark_incremental_blob(tree, guard, cursor)?;
            mutation::write_payload(tree, guard, cursor, offset, b"A")?;
            let mut actual = [0; 3];
            cursor.read_payload(tree, guard, offset, &mut actual)?;
            assert_eq!(&actual, b"Abc");
            Ok(())
        })
        .unwrap();
        let io_error = DbError::new(
            ResultCode(ResultCode::IOERR.0 | (3 << 8)),
            "blob write failed",
        );
        stmt.set_blob_io_error(Some(io_error.clone())).unwrap();
        assert!(matches!(
            stmt.seek_blob_row(&mut host, seek_pc, i64::MAX),
            Ok(Step::Row(_))
        ));
        stmt.with_blob_cursor(1, |source, cursor, serial, offset| {
            assert_eq!((serial, offset), (17, 7));
            let (tree, guard) = host.btree(source)?;
            mutation::write_payload(tree, guard, cursor, offset, b"O")?;
            let mut actual = [0; 2];
            cursor.read_payload(tree, guard, offset, &mut actual)?;
            assert_eq!(&actual, b"Ok");
            Ok(())
        })
        .unwrap();
        assert!(matches!(
            stmt.seek_blob_row(&mut host, seek_pc, 8),
            Ok(Step::Row(_))
        ));
        assert_eq!(
            stmt.with_blob_cursor(1, |_, _, serial, offset| Ok((serial, offset))),
            Ok((0, 0))
        );
        assert_eq!(host.begins, [(DbId::MAIN, TransactionRequest::Write)]);
        assert!(host.halted_with.is_empty());

        assert!(matches!(
            stmt.seek_blob_row(&mut host, seek_pc, 100),
            Ok(Step::Done)
        ));
        assert!(matches!(
            stmt.with_blob_cursor(1, |_, _, _, _| unreachable!()),
            Err::<(), _>(error) if error.code == ResultCode::MISUSE
        ));
        stmt.finalize(&mut host).unwrap();

        for clear_error in [true, false] {
            let mut stmt = statement(&host);
            assert!(matches!(
                stmt.seek_blob_row(&mut host, seek_pc, -7),
                Ok(Step::Row(_))
            ));
            stmt.set_blob_io_error(Some(io_error.clone())).unwrap();
            if clear_error {
                stmt.set_blob_io_error(None).unwrap();
                stmt.finalize(&mut host).unwrap();
            } else {
                assert_eq!(stmt.finalize(&mut host), Err(io_error.clone()));
                assert_eq!(host.api_code, Some(io_error.code));
            }
        }
        assert_eq!(host.halted_with, [None, None, Some(io_error.code)]);
    }

    #[test]
    fn physical_seek_preupdate_delete_and_preformatted_insert_share_real_cursor_state() {
        use Opcode::*;
        let mut locks = BtreeLocks::default();
        let mut tree = open(
            &mut locks,
            Arc::new(UnixVfs::default()),
            None,
            BTREE_MEMORY,
            OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        begin_transaction(
            &mut tree,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        let src = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let dest = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let mut source = open_cursor_locked(&tree, &guard, src, BTREE_WRCSR, None).unwrap();
        for (rowid, payload) in [(1, &[2, 1, 21][..]), (3, &[2, 1, 23]), (5, &[2, 1, 25])] {
            mutation::insert(
                &mut tree,
                &guard,
                &mut source,
                &BtreePayload::Table {
                    rowid,
                    data: payload,
                    zero_tail: 0,
                },
                InsertHint {
                    flags: 0,
                    seek: Ordering::Equal,
                },
                None,
            )
            .unwrap();
        }
        let destination = open_cursor_locked(&tree, &guard, dest, BTREE_WRCSR, None).unwrap();
        let mut host = Host {
            tree: Some((&mut tree, &guard)),
            inspect_preupdate: true,
            ..Default::default()
        };
        let mut code = ProgramBuilder::new(ProgramLayout {
            registers: 6,
            cursors: 2,
            parameters: 1,
            result_columns: 3,
        });
        let mut seek = Instruction::new(SeekGT, 0, 14, 1);
        seek.p4 = P4::Int32(1);
        let mut update = Instruction::new(Delete, 0, i32::from(OPFLAG_ISUPDATE | OPFLAG_ISNOOP), 2);
        update.p4 = P4::Table(TableId(0));
        update.p5 = u16::from(OPFLAG_SAVEPOSITION);
        let mut delete = Instruction::new(Delete, 0, 0, 0);
        delete.p5 = u16::from(OPFLAG_SAVEPOSITION);
        let mut insert = Instruction::new(Insert, 1, 6, 4);
        insert.p5 = u16::from(OPFLAG_PREFORMAT | OPFLAG_USESEEKRESULT);
        for op in [
            Instruction::new(Integer, 1, 1, 0),
            seek,
            Instruction::new(Rowid, 0, 2, 0),
            Instruction::new(Variable, 1, 3, 0),
            update,
            delete,
            Instruction::new(ResultRow, 3, 3, 0),
            Instruction::new(Rowid, 0, 5, 0),
            Instruction::new(Integer, 11, 4, 0),
            Instruction::new(NotExists, 1, 10, 4),
            Instruction::new(RowCell, 1, 0, 4),
            insert.clone(),
            Instruction::new(ResultRow, 3, 3, 0),
            Instruction::new(Halt, 0, 0, 0),
            Instruction::new(Halt, ResultCode::ERROR.0, 2, 0),
        ] {
            code.emit(op).unwrap();
        }
        let mut vm = VmState::new(Arc::new(code.finish().unwrap()), &host).unwrap();
        vm.bind(
            1,
            Mem::from_value(
                Value::Text {
                    bytes: b"42".to_vec(),
                    encoding: Encoding::Utf8,
                },
                ValueSettings::default(),
            ),
        )
        .unwrap();
        for (index, root, cursor) in [(0, src, source), (1, dest, destination)] {
            *vm.cursor_slot(CursorId(index)).unwrap() = Some(CursorSlot {
                cursor: VmCursor::Btree {
                    source: BtreeSource::Database(DbId::MAIN),
                    cursor,
                },
                null_row: false,
                sequence: 0,
                execution: CursorExecution {
                    btree: BtreeExecution::new(root, 1, true),
                    ..Default::default()
                },
            });
        }
        let Step::Row(row) = vm.step(&mut host).unwrap() else {
            panic!("expected the update input after deletion");
        };
        assert_eq!(row[0].cached_text().unwrap().0, b"42");
        assert!(row[0].is_from_bind());
        assert!(host.preupdate_seen);
        {
            let (tree, guard) = host.tree.as_mut().unwrap();
            let mut reader = open_cursor_locked(tree, guard, src, 0, None).unwrap();
            assert_ne!(
                reader.seek_table(tree, guard, 3, false).unwrap(),
                Ordering::Equal
            );
            close_cursor(tree, guard, reader).unwrap();
            let slot = vm.cursor_slot(CursorId(0)).unwrap().as_mut().unwrap();
            let (_, cursor) = btree_cursor(&mut slot.cursor).unwrap();
            assert_eq!(
                cursor.next(tree, guard, 0, None).unwrap(),
                CursorPosition::Row
            );
            assert_eq!(cursor.integer_key(tree, guard).unwrap(), 5);
        }
        let Step::Row(row) = vm.step(&mut host).unwrap() else {
            panic!("expected continued scan and copy");
        };
        assert_eq!(row[2].as_integer(), Some(5));
        let (tree, guard) = host.tree.as_mut().unwrap();
        let mut reader = open_cursor_locked(tree, guard, dest, 0, None).unwrap();
        assert_eq!(
            reader.seek_table(tree, guard, 11, false).unwrap(),
            Ordering::Equal
        );
        let mut bytes = [0; 3];
        reader.read_payload(tree, guard, 0, &mut bytes).unwrap();
        assert_eq!(bytes, [2, 1, 25]);
        close_cursor(tree, guard, reader).unwrap();
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
        let mut invalid_code = ProgramBuilder::new(ProgramLayout {
            registers: 6,
            cursors: 2,
            ..Default::default()
        });
        invalid_code.emit_op2(Integer, 12, 4).unwrap();
        invalid_code.emit_op3(RowCell, 1, 0, 4).unwrap();
        invalid_code.emit(insert).unwrap();
        let mut invalid = VmState::new(Arc::new(invalid_code.finish().unwrap()), &host).unwrap();
        assert!(
            matches!(invalid.step(&mut host), Err(error) if error.message_bytes() == b"RowCell cursor is not open")
        );
    }
    #[test]
    fn rollback_to_outer_savepoint_trips_every_cursor_before_rollback_and_restores_constraints() {
        let mut host = Host::default();
        host.state.databases.set(DbId::MAIN);
        host.state.databases.set(DbId::TEMP);
        host.state.foreign_keys.set_counts((4, 7));
        let outer = savepoint_op(SavepointOp::Begin, b"Outer");
        assert!(matches!(vm(&host, [outer]).step(&mut host), Ok(Step::Done)));
        assert!(!host.state.autocommit);
        host.state.foreign_keys.set_counts((10, 11));
        let inner = savepoint_op(SavepointOp::Begin, b"inner");
        assert!(matches!(vm(&host, [inner]).step(&mut host), Ok(Step::Done)));
        host.state.schema_changed = true;
        let rollback = savepoint_op(SavepointOp::Rollback, b"oUTER");
        assert!(matches!(
            vm(&host, [rollback]).step(&mut host),
            Ok(Step::Done)
        ));
        assert_eq!(host.state.savepoints.len(), 1);
        assert_eq!(host.state.foreign_keys.counts(), (4, 7));
        assert!(host.state.schema_changed);
        assert_eq!(host.lock_masks, [host.state.databases]);
        assert_eq!(
            host.events,
            [
                Event::Virtual(SavepointOp::Begin, 0),
                Event::Virtual(SavepointOp::Begin, 0),
                Event::Trip(DbId::MAIN, false),
                Event::Trip(DbId::TEMP, false),
                Event::Savepoint(DbId::MAIN, SavepointOp::Rollback, -1),
                Event::Savepoint(DbId::TEMP, SavepointOp::Rollback, -1),
                Event::ResetAll,
                Event::Virtual(SavepointOp::Rollback, -1),
            ]
        );
    }

    #[test]
    fn release_removes_only_the_innermost_matching_savepoint_and_its_descendants() {
        let mut host = Host::default();
        host.state.databases.set(DbId::MAIN);
        for name in [b"same".as_slice(), b"SAME", b"nested"] {
            let begin = savepoint_op(SavepointOp::Begin, name);
            assert!(matches!(vm(&host, [begin]).step(&mut host), Ok(Step::Done)));
        }
        host.events.clear();
        let release = savepoint_op(SavepointOp::Release, b"SaMe");
        assert!(matches!(
            vm(&host, [release]).step(&mut host),
            Ok(Step::Done)
        ));
        assert!(!host.state.autocommit);
        assert_eq!(host.state.savepoints.len(), 1);
        assert_eq!(&*host.state.savepoints[0].name, b"same");
        assert_eq!(
            host.events,
            [
                Event::Savepoint(DbId::MAIN, SavepointOp::Release, 0),
                Event::Virtual(SavepointOp::Release, 0),
            ]
        );
    }

    #[test]
    fn releasing_transaction_savepoint_preserves_it_on_commit_busy() {
        let mut host = Host::default();
        savepoint(&savepoint_op(SavepointOp::Begin, b"outer"), &mut host).unwrap();
        let mut release = vm(&host, [savepoint_op(SavepointOp::Release, b"outer")]);
        host.finish_once = Some(HaltOutcome::Retry(busy("commit busy")));
        assert!(matches!(release.step(&mut host), Ok(Step::Busy(_))));
        assert!(!host.state.autocommit);
        assert_eq!(host.state.savepoints.len(), 1);
        assert!(matches!(release.step(&mut host), Ok(Step::Done)));
        assert!(host.state.autocommit);
        assert!(host.state.savepoints.is_empty());
        assert!(!host.state.transaction_savepoint);
    }

    #[test]
    fn release_restores_transaction_savepoint_after_failed_halt() {
        let mut host = Host::default();
        savepoint(&savepoint_op(SavepointOp::Begin, b"outer"), &mut host).unwrap();
        let release = savepoint_op(SavepointOp::Release, b"outer");
        let error = DbError::new(ResultCode::IOERR, "commit failed");
        host.finish_once = Some(HaltOutcome::ReplaceError(error.clone()));

        assert!(matches!(vm(&host, [release]).step(&mut host), Err(returned) if returned == error));
        assert!(!host.state.autocommit);
        assert!(host.state.transaction_savepoint);
        assert_eq!(&*host.state.savepoints[0].name, b"outer");
    }

    #[test]
    fn corrupt_outer_release_logs_one_statement_abort() {
        use core::global::SQLITE3_CONFIG;

        // The global log sink is used by other tests in this binary.
        const WORKER: &str = "SQLITE_VM_CORRUPT_RELEASE_LOG_TEST";
        let (_, module) = module_path!().split_once("::").unwrap();
        let test = format!("{module}::corrupt_outer_release_logs_one_statement_abort");
        if std::env::var_os(WORKER).as_deref() != Some(test.as_ref()) {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", &test])
                .env(WORKER, &test)
                .output()
                .unwrap();
            let stdout = String::from_utf8_lossy(&output.stdout);
            assert!(
                output.status.success() && stdout.contains("1 passed"),
                "{stdout}\n{}",
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }

        let events = Arc::new(std::sync::Mutex::new(Vec::new()));
        let received = Arc::clone(&events);
        SQLITE3_CONFIG.write().unwrap().log = Some(Arc::new(move |code, message| {
            received.lock().unwrap().push((code, message.to_vec()));
        }));
        let error = corrupt("database disk image is malformed");
        for outcome in [
            HaltOutcome::ReplaceError(error.clone()),
            HaltOutcome::ReplaceErrorPreservingMessage(error.clone()),
        ] {
            let mut host = Host::default();
            savepoint(&savepoint_op(SavepointOp::Begin, b"outer"), &mut host).unwrap();
            host.finish_once = Some(outcome);
            let mut program = ProgramBuilder::new(ProgramLayout::default());
            program.metadata.sql = Some(Arc::from(&b"RELEASE outer"[..]));
            program
                .emit(savepoint_op(SavepointOp::Release, b"outer"))
                .unwrap();
            let mut release = VmState::new(Arc::new(program.finish().unwrap()), &host).unwrap();

            assert!(matches!(release.step(&mut host), Err(returned) if returned == error));
            assert_eq!(host.halted_with, [None]);
            assert!(!host.state.autocommit);
            assert!(host.state.corrupt_readonly);
            assert!(host.abort_logs.is_empty(), "unexpected raw log events");
            assert_eq!(
                std::mem::take(&mut *events.lock().unwrap()),
                [(
                    ResultCode::CORRUPT,
                    b"statement aborts at 0: database disk image is malformed; [RELEASE outer]"
                        .to_vec(),
                )]
            );
        }
    }

    #[test]
    fn autocommit_rejects_active_writers_and_defers_the_fk_error_without_halting() {
        let mut host = Host::default();
        host.state.autocommit = false;
        host.state.active_writers = 1;
        let op = Instruction::new(Opcode::AutoCommit, 1, 0, 0);
        assert!(matches!(autocommit(&op, &mut host), Err(error) if error.code == ResultCode::BUSY));
        assert!(!host.state.autocommit);
        host.state.active_writers = 0;
        let error = DbError::new(ResultCode(787), "FOREIGN KEY constraint failed");
        host.deferred_error = Some(error.clone());
        let mut commit = vm(&host, [op]);
        assert!(matches!(commit.step(&mut host), Err(returned) if returned == error));
        assert!(commit.is_active());
        assert!(!host.state.autocommit);
        assert!(matches!(commit.step(&mut host), Ok(Step::Done)));
        assert!(host.state.autocommit);
    }

    #[test]
    fn transaction_only_resets_a_stale_cookie() {
        let mut host = Host {
            cookie: Some(5),
            ..Host::default()
        };
        host.schema.cookie = 5;
        host.schema.generation = 3;
        let mut op = Instruction::new(Opcode::Transaction, 0, 0, 5);
        op.p4 = P4::Int32(2);
        op.p5 = 1;
        let mut statement = vm(&host, [op.clone()]);
        assert!(matches!(statement.step(&mut host), Ok(Step::Reprepare(_))));
        assert_eq!(host.begins, [(DbId::MAIN, TransactionRequest::Read)]);
        assert_eq!(host.events, [Event::Expire]);

        host.cookie = Some(6);
        host.events.clear();
        assert!(matches!(
            vm(&host, [op]).step(&mut host),
            Ok(Step::Reprepare(_))
        ));
        assert_eq!(host.events, [Event::ResetOne(DbId::MAIN), Event::Expire]);
    }

    #[test]
    fn transaction_busy_aborts_then_statement_step_restarts_from_the_beginning() {
        let failure = DbError::new(ResultCode(517), "busy snapshot");
        let mut host = Host {
            begin_once: Some(failure.clone()),
            ..Host::default()
        };
        let mut program = ProgramBuilder::new(ProgramLayout {
            cursors: 1,
            ..ProgramLayout::default()
        });
        program.metadata.sql = Some(Arc::from(&b"SELECT 1"[..]));
        program.metadata.databases.set(DbId::MAIN);
        program.metadata.lock_mask.set(DbId::MAIN);
        program.emit(sorter_op(0)).unwrap();
        program
            .emit(Instruction::new(Opcode::Transaction, 0, 0, 0))
            .unwrap();
        let compiled = PreparedCode {
            program: Arc::new(program.finish().unwrap()),
            columns: Default::default(),
            variable_names: Default::default(),
            metadata: StatementMetadata::new(PrepareFlags(u32::from(PREPARE_SAVESQL))),
            reprepare_on_bind: Default::default(),
            uses_statement_journal: false,
            max_arguments: 0,
            explain: None,
        };
        let mut stmt = Statement::new(
            StatementId(1),
            ConnectionId(5),
            compiled.into_ready(&host).unwrap(),
        );

        assert!(matches!(stmt.step(&mut host), Ok(Step::Busy(error)) if error == failure));
        assert!(!stmt.busy());
        assert_eq!(
            *host.sorter_events.lock().unwrap(),
            [Event::SorterOpen(None), Event::SorterClose]
        );
        assert_eq!(host.halted_with, [Some(failure.code)]);
        assert_eq!(host.api_code, Some(failure.code));
        assert!(host.abort_logs.is_empty());

        assert!(matches!(stmt.step(&mut host), Ok(Step::Done)));
        assert_eq!(
            *host.sorter_events.lock().unwrap(),
            [
                Event::SorterOpen(None),
                Event::SorterClose,
                Event::SorterOpen(None),
                Event::SorterClose
            ]
        );
        assert_eq!(host.halted_with, [Some(failure.code), None]);
        assert_eq!(host.begins, [(DbId::MAIN, TransactionRequest::Read); 2]);
    }

    #[test]
    fn transaction_write_guards_precede_pager_admission() {
        let mut host = Host::default();
        host.state.corrupt_readonly = true;
        host.state.query_only = true;
        let exclusive = Instruction::new(Opcode::Transaction, 0, 2, 0);
        assert!(matches!(
            vm(&host, [exclusive.clone()]).step(&mut host),
            Err(error) if error.code == ResultCode::READONLY
        ));
        host.state.query_only = false;
        assert!(matches!(
            vm(&host, [exclusive]).step(&mut host),
            Err(error) if error.code == ResultCode::CORRUPT
        ));
        assert!(host.begins.is_empty());

        let read = Instruction::new(Opcode::Transaction, 0, 0, 0);
        assert!(matches!(vm(&host, [read]).step(&mut host), Ok(Step::Done)));
        assert_eq!(host.begins, [(DbId::MAIN, TransactionRequest::Read)]);
    }

    #[test]
    fn failing_virtual_statement_savepoint_still_passes_its_journal_to_halt() {
        let error = DbError::new(ResultCode::LOCKED, "virtual savepoint rejected");
        let mut host = Host {
            cookie: Some(5),
            use_statement_journal: true,
            virtual_error: Some(error.clone()),
            ..Host::default()
        };
        host.state.autocommit = false;
        host.state.foreign_keys.set_counts((3, 9));
        host.state.savepoints.push(Savepoint {
            name: b"existing".as_slice().into(),
            deferred_constraints: 0,
            deferred_immediate_constraints: 0,
        });

        let mut statement = vm(&host, [Instruction::new(Opcode::Transaction, 0, 1, 0)]);
        assert!(matches!(statement.step(&mut host), Err(returned) if returned == error));
        let token = NonZeroU32::new(2).unwrap();
        assert_eq!(host.finished_journal, Some(token));
        assert_eq!(
            host.events,
            [
                Event::Virtual(SavepointOp::Begin, 1),
                Event::StatementConstraints(token, (3, 9)),
            ]
        );
    }

    #[test]
    fn rowid_conversion_distinguishes_fractional_and_overflow_bounds() {
        use Opcode::*;
        assert!(matches!(
            table_boundary(Value::Real(4.9), SeekGE),
            TableBoundary::Key(4, SeekGT)
        ));
        assert!(matches!(
            table_boundary(Value::Real(-4.9), SeekGT),
            TableBoundary::Key(-4, SeekGE)
        ));
        assert!(matches!(
            table_boundary(Value::Real(ROWID_END), SeekLT),
            TableBoundary::Key(i64::MAX, SeekLE)
        ));
        assert!(matches!(
            table_boundary(Value::Real(f64::NEG_INFINITY), SeekLE),
            TableBoundary::Key(i64::MIN, SeekLT)
        ));
        assert_eq!(exact_rowid(Value::Real(-ROWID_END)), Some(i64::MIN));
        assert_eq!(exact_rowid(Value::Real(ROWID_END)), None);
        assert_eq!(exact_rowid(Value::Real(4.5)), None);
        let text = Mem::from_value(
            Value::Text {
                bytes: b"9223372036854775807".to_vec(),
                encoding: Encoding::Utf8,
            },
            ValueSettings::default(),
        );
        assert_eq!(
            exact_rowid(numeric_seek_value(&text).unwrap()),
            Some(i64::MAX)
        );
        assert!(text.callback_value().is_text());
    }

    fn sorter_op(prefix: i32) -> Instruction {
        let mut op = Instruction::new(Opcode::SorterOpen, 0, 2, prefix);
        op.p4 = P4::KeyInfo(Arc::new(KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 1,
            fields: vec![KeyField {
                collation: KeyCollation::IntrinsicBinary,
                sort: SortFlags::default(),
            }],
        }));
        op
    }

    #[test]
    fn sorter_sequence_counts_both_tests_and_explicit_close_consumes_the_cursor() {
        use Opcode::*;
        let mut host = Host::default();
        let mut program = ProgramBuilder::new(ProgramLayout {
            cursors: 1,
            registers: 1,
            result_columns: 1,
            ..ProgramLayout::default()
        });
        for op in [
            sorter_op(1),
            Instruction::new(SequenceTest, 0, 3, 0),
            Instruction::new(Halt, ResultCode::ERROR.0, 0, 0),
            Instruction::new(SequenceTest, 0, 2, 0),
            Instruction::new(Sequence, 0, 1, 0),
            Instruction::new(Close, 0, 0, 0),
            Instruction::new(Close, 0, 0, 0),
            Instruction::new(ResultRow, 1, 1, 0),
        ] {
            program.emit(op).unwrap();
        }
        let mut statement = VmState::new(Arc::new(program.finish().unwrap()), &host).unwrap();
        assert!(matches!(statement.step(&mut host), Ok(Step::Row(row)) if row[0].int_value() == 2));
        assert!(matches!(statement.step(&mut host), Ok(Step::Done)));
        assert!(host.lock_masks.is_empty());
        assert_eq!(
            *host.sorter_events.lock().unwrap(),
            [Event::SorterOpen(NonZeroU16::new(1)), Event::SorterClose]
        );
    }

    #[test]
    fn sorter_open_rejects_a_stable_prefix_beyond_the_key_fields() {
        let mut host = Host::default();
        let expected = invalid("sorter prefix exceeds its column count");
        for prefix in [2, i32::from(u16::MAX) + 2] {
            let mut program = ProgramBuilder::new(ProgramLayout {
                cursors: 1,
                ..ProgramLayout::default()
            });
            program.emit(sorter_op(prefix)).unwrap();
            let mut statement = VmState::new(Arc::new(program.finish().unwrap()), &host).unwrap();
            assert!(matches!(statement.step(&mut host), Err(error) if error == expected));
        }
        assert!(host.sorter_events.lock().unwrap().is_empty());
    }

    #[test]
    fn insert_preserves_a_record_zero_tail_and_reset_count_publishes_frame_changes() {
        let data = Mem::from_value(
            Value::BlobWithZeros {
                prefix: vec![2, 14],
                tail: 1_000_000,
            },
            ValueSettings::default(),
        );
        let record = InsertRecord::new(&data).unwrap();
        assert_eq!(&*record.bytes, &[2, 14]);
        assert_eq!(record.zero_tail, 1_000_000);

        let mut host = Host::default();
        host.counters.changes = 42;
        let op = Instruction::new(Opcode::ResetCount, 0, 0, 0);
        let mut state = vm(&host, [op]);
        state.with_transaction_cursor(|frame, _, _, _| *frame.changes = 5);
        assert!(matches!(state.step(&mut host), Ok(Step::Done)));
        assert_eq!(host.counters.changes, 5);
        state.with_transaction_cursor(|frame, _, _, _| assert_eq!(*frame.changes, 0));
    }
}
