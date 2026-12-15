//! Sorter, index scan, schema and trigger opcodes (vdbe.c:6232-8121).
//!
//! The execution spine lends the active frame for one instruction and owns
//! dispatch, frame transitions, statement finalization and interrupt checks.

use std::{cell::RefCell, cmp::Ordering, num::NonZeroU16, sync::Arc};

use core::sqliteint::{
    CursorId, DbError, DbId, DbResult, Encoding, IndexId, KeyInfo, Pc, Register, ResultCode,
    UnpackedRecord, Value, OPFLAG_NCHANGE, OPFLAG_USESEEKRESULT,
};
use core::util::log_est;
use core::vdbemem::{ByteLength, ByteSource, Mem, PayloadReader};
use storage::btmutex::BtreeGuard;
use storage::btree::{
    cursor::seek_index,
    mutation::{self, InsertHint, IntegrityOptions},
    page::{
        get_and_init_page, sqlite3_btree_cursor_has_moved, sqlite3_btree_cursor_restore,
        IndexRecordOps,
    },
    BtCursor, Btree, BtreePayload, CursorPosition, BTREE_APPEND, BTREE_AUXDELETE, BTREE_BLOBKEY,
    BTREE_INTKEY, BTREE_PREFORMAT, BTREE_SAVEPOSITION,
};

use crate::opcodes::Opcode;
use crate::program::{invalid, row_range, Instruction, Operand, Program, P4};
use crate::vdbe::{BtreeSource, Flow, IndexSorterCursor, VmCursor, VmHost};
pub use crate::vdbe::{CursorExecution, CursorSlot, DeferredSeek, FrameView};
use crate::vdbeaux::part_02::{index_rowid, matching_index_fields};

const CORRUPT_INDEX: ResultCode = ResultCode(ResultCode::CORRUPT.0 | (3 << 8));
const SORT_COUNT: usize = 2;
const INDEX_SEARCH_RADIUS: usize = 10;

#[derive(Default)]
pub struct StatementExecution {
    pub counters: [u32; 9],
    pub immediate_fk: i64,
}

pub struct ParentFrameView<'a> {
    pub program: &'a Program,
    pub call: &'a Instruction,
    pub registers: &'a [Mem<'static>],
}

/// An ordered view of the suspended frames, starting at the statement root.
pub trait ParentFrames {
    fn depth(&self) -> usize;
    fn frame(&self, index: usize) -> Option<ParentFrameView<'_>>;
    fn root_registers_mut(&mut self) -> Option<&mut [Mem<'static>]>;
}

pub struct Execution<'a> {
    pub frame: FrameView<'a>,
    pub parents: &'a mut dyn ParentFrames,
    pub statement: &'a mut StatementExecution,
    pub reset_schema_on_fault: &'a mut Option<DbId>,
}

impl Execution<'_> {
    fn register(&self, register: Register) -> DbResult<&Mem<'static>> {
        let index = register_index(self.frame.registers, Operand::Register(register))?;
        Ok(&self.frame.registers[index])
    }

    fn register_mut(&mut self, register: Register) -> DbResult<&mut Mem<'static>> {
        let index = register_index(self.frame.registers, Operand::Register(register))?;
        Ok(&mut self.frame.registers[index])
    }

    fn cursor_slot(&mut self, cursor: CursorId) -> DbResult<&mut Option<CursorSlot>> {
        self.frame.cursor_slot(cursor)
    }
}

/// Frame buffers are cached in their caller, keyed by Program's P3 register.
/// The spine prepares a reused frame for entry and owns all frame cleanup.
pub struct TriggerFrames<F>(Vec<(Register, Pc, Option<F>)>);

impl<F> Default for TriggerFrames<F> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<F> TriggerFrames<F> {
    pub fn take_child(
        &mut self,
        register: Register,
        pc: Pc,
        allocate: impl FnOnce() -> DbResult<F>,
    ) -> DbResult<F> {
        if let Some(entry) = self.0.iter_mut().find(|entry| entry.0 == register) {
            if entry.1 == pc {
                if let Some(child) = entry.2.take() {
                    return Ok(child);
                }
            }
            let child = allocate()?;
            *entry = (register, pc, None);
            return Ok(child);
        }
        self.0.try_reserve(1)?;
        let child = allocate()?;
        self.0.push((register, pc, None));
        Ok(child)
    }

    /// Cache a child after the spine closes its cursors, releases its auxdata
    /// under the restored counters, and clears its per-invocation Once state.
    pub fn recycle_child(&mut self, pc: Pc, child: F) {
        if let Some(entry) = self.0.iter_mut().find(|entry| entry.1 == pc) {
            entry.2 = Some(child);
        }
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }
}

/// A borrowed record codec and collation capability, supplied at B-tree
/// admission time. Its callbacks run without storage data guards.
pub trait IndexRecords {
    /// Append at most `limit` fields from `record`.
    fn unpack(
        &self,
        key: &KeyInfo,
        record: &[u8],
        limit: usize,
        out: &mut Vec<Value>,
    ) -> DbResult<()>;

    /// Compare the packed record against a prefix, honoring `default_order`
    /// and recording a prefix match in `equality_seen`.
    fn compare(&self, record: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering>;

    /// SQLite value comparison with the specified index field's collation.
    /// Sort direction is immaterial to this equality check.
    fn equal_field(&self, key: &KeyInfo, field: usize, lhs: &Value, rhs: &Value) -> DbResult<bool>;
}

pub struct IndexAccess<'a> {
    pub tree: &'a mut Btree,
    pub guard: &'a BtreeGuard<'a>,
    pub records: &'a dyn IndexRecords,
}

pub struct IntegrityAccess<'a> {
    pub tree: &'a Btree,
    pub guard: &'a BtreeGuard<'a>,
    pub options: IntegrityOptions<'a>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SchemaObject {
    Table,
    Index,
    Trigger,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SqlExecOptions {
    pub suppress_authorizer_and_trace: bool,
    pub analysis_limit: Option<i32>,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct DdlActivity {
    pub preparing: bool,
    pub readers: usize,
    pub destroy_exemptions: usize,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct DeferredForeignKeys {
    pub defer_immediate: bool,
    pub deferred: i64,
    pub deferred_immediate: i64,
}

impl DeferredForeignKeys {
    pub fn counts(&self) -> (i64, i64) {
        (self.deferred, self.deferred_immediate)
    }

    pub fn set_counts(&mut self, counts: (i64, i64)) {
        (self.deferred, self.deferred_immediate) = counts;
    }
}

pub struct IndexFallback {
    pub columns: usize,
    /// Bits mark indexed expressions and VIRTUAL generated columns (not STORED).
    pub approximate: u64,
}

pub type IndexSourceRun<'a> = dyn FnMut(&mut dyn SorterIndexSchemaHost) + 'a;

/// Connection services for this family. The host provides the same capabilities
/// inside a transient index's admission as it does at the statement level.
pub trait SorterIndexSchemaHost: VmHost {
    /// Invoke `run` once after admitting the transient tree, without holding
    /// storage data guards across record comparison callbacks.
    fn with_index_source(
        &mut self,
        source: BtreeSource,
        run: &mut IndexSourceRun<'_>,
    ) -> DbResult<()>;
    fn index_access(&mut self, source: BtreeSource) -> DbResult<IndexAccess<'_>>;
    fn integrity_access(&mut self, db: DbId, max_errors: i32) -> DbResult<IntegrityAccess<'_>>;
    fn index_fallback(&self, id: IndexId) -> DbResult<IndexFallback>;
    fn ddl_activity(&self) -> DdlActivity;
    fn other_writer(&self, db: DbId, root: u32) -> DbResult<bool>;
    fn root_page_moved(&mut self, db: DbId, old: u32, new: u32) -> DbResult<()>;
    /// Scope option changes to this nested execution, including on error.
    fn sql_exec(&mut self, sql: &[u8], options: SqlExecOptions) -> DbResult<()>;
    /// With a filter, return the number of schema rows initialized in rowid
    /// order. Without one, expire other schema users and clear/re-init this db.
    fn parse_schema(
        &mut self,
        db: DbId,
        filter: Option<&[u8]>,
        flags: u16,
        max_page: Option<u32>,
    ) -> DbResult<usize>;
    fn reset_all_schemas_and_expire(&mut self);
    fn load_analysis(&mut self, db: DbId) -> DbResult<()>;
    fn unlink_schema_object(&mut self, db: DbId, kind: SchemaObject, name: &[u8]) -> DbResult<()>;
    /// Whether schema expiry prevents the current execution from continuing.
    fn statement_expired(&self) -> bool;
    fn writable_schema(&self) -> bool;
    fn fk_counters(&mut self) -> &mut DeferredForeignKeys;
    fn trigger_depth_limit(&self) -> usize;
    fn length_limit(&self) -> usize;
    fn result_encoding(&self) -> Encoding;
}

pub const fn handles(opcode: Opcode) -> bool {
    use Opcode::*;
    matches!(
        opcode,
        SorterCompare
            | SorterData
            | RowData
            | Rowid
            | Stale
            | NullRow
            | SeekEnd
            | Last
            | IfSizeBetween
            | SorterSort
            | Sort
            | Rewind
            | IfEmpty
            | SorterNext
            | Prev
            | Next
            | IdxInsert
            | SorterInsert
            | IdxDelete
            | DeferredSeek
            | IdxRowid
            | FinishSeek
            | IdxLE
            | IdxGT
            | IdxLT
            | IdxGE
            | Destroy
            | DbLock
            | NoWriter
            | Clear
            | ResetSorter
            | CreateBtree
            | SqlExec
            | ParseSchema
            | LoadAnalysis
            | DropTable
            | DropIndex
            | DropTrigger
            | IntegrityCk
            | IFindKey
            | RowSetAdd
            | RowSetRead
            | RowSetTest
            | Program
            | Param
            | FkCounter
            | FkIfZero
            | MemMax
            | IfPos
            | OffsetLimit
            | IfNotZero
            | DecrJumpZero
    )
}

pub fn run(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: &mut dyn SorterIndexSchemaHost,
) -> DbResult<Flow> {
    if let Some(result) = run_local(vm, op, host) {
        return result;
    }
    use Opcode::*;
    match op.opcode {
        SeekEnd | Last | IfSizeBetween | Sort | Rewind | IfEmpty | Prev | Next => {
            iterate(vm, op, host)
        }
        IdxInsert | IdxDelete | IdxLE | IdxGT | IdxLT | IdxGE | IFindKey => index(vm, op, host),
        DeferredSeek | IdxRowid => deferred(vm, op, host),
        Destroy | DbLock | NoWriter | Clear | CreateBtree | SqlExec | ParseSchema
        | LoadAnalysis | DropTable | DropIndex | DropTrigger | IntegrityCk => schema(vm, op, host),
        Program => trigger(vm, op, Some(host)),
        FkCounter | FkIfZero => foreign_keys(vm, op, host),
        _ => Err(invalid("opcode is not in the sorter/index/schema family")),
    }
}

pub(crate) fn run_local(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> Option<DbResult<Flow>> {
    use Opcode::*;
    Some(match op.opcode {
        RowSetAdd | RowSetRead | RowSetTest => rowset(vm, op),
        Param | MemMax => trigger(vm, op, None),
        IfPos | OffsetLimit | IfNotZero | DecrJumpZero => limit(vm, op),
        SorterCompare => sorter_compare(vm, op),
        SorterData | SorterInsert | ResetSorter => sorter(vm, op, host),
        SorterSort | SorterNext => sorter_iterate(vm, op),
        Stale | NullRow => cursor_null_state(vm, op, host),
        RowData | Rowid => cursor_value(vm, op, host),
        FinishSeek => {
            (|| finish_seek(open_cursor(vm, op.p1.as_cursor()?)?, host).map(|()| Flow::Next))()
        }
        _ => return None,
    })
}

fn open_slot(slot: &mut Option<CursorSlot>) -> DbResult<&mut CursorSlot> {
    slot.as_mut()
        .ok_or_else(|| invalid("expected an open cursor"))
}

fn open_cursor<'a>(vm: &'a mut Execution<'_>, id: CursorId) -> DbResult<&'a mut CursorSlot> {
    open_slot(vm.cursor_slot(id)?)
}

fn btree_cursor(cursor: &mut VmCursor) -> DbResult<(BtreeSource, &mut BtCursor)> {
    match cursor {
        VmCursor::Btree { source, cursor } => Ok((*source, cursor)),
        _ => Err(invalid("expected a B-tree cursor")),
    }
}

fn sorter_cursor(cursor: &mut VmCursor) -> DbResult<&mut dyn IndexSorterCursor> {
    match cursor {
        VmCursor::Sorter(sorter) => Ok(sorter.as_mut()),
        _ => Err(invalid("expected a sorter cursor")),
    }
}

fn with_source<T>(
    host: &mut dyn VmHost,
    source: BtreeSource,
    access: impl FnOnce(&mut dyn VmHost) -> DbResult<T>,
) -> DbResult<T> {
    if matches!(source, BtreeSource::Database(_)) {
        return access(host);
    }
    let mut access = Some(access);
    let mut result = None;
    host.with_btree_source(source, &mut |host| {
        result = Some(match access.take() {
            Some(access) => access(host),
            None => Err(invalid("B-tree source admitted more than once")),
        });
    })?;
    result.ok_or_else(|| invalid("B-tree source was not admitted"))?
}

fn with_index_source<T>(
    host: &mut dyn SorterIndexSchemaHost,
    source: BtreeSource,
    access: impl FnOnce(&mut dyn SorterIndexSchemaHost) -> DbResult<T>,
) -> DbResult<T> {
    if matches!(source, BtreeSource::Database(_)) {
        return access(host);
    }
    let mut access = Some(access);
    let mut result = None;
    host.with_index_source(source, &mut |host| {
        result = Some(match access.take() {
            Some(access) => access(host),
            None => Err(invalid("index B-tree source admitted more than once")),
        });
    })?;
    result.ok_or_else(|| invalid("index B-tree source was not admitted"))?
}

fn register_index(registers: &[Mem<'_>], operand: Operand) -> DbResult<usize> {
    let index = (operand.as_register()?.0 - 1) as usize;
    if index >= registers.len() {
        return Err(invalid("register is outside the active frame"));
    }
    Ok(index)
}

fn integer(cell: &Mem<'_>) -> DbResult<i64> {
    cell.as_integer()
        .ok_or_else(|| invalid("expected an integer register"))
}

fn int4(op: &Instruction) -> DbResult<i32> {
    match op.p4 {
        P4::Int32(value) => Ok(value),
        _ => Err(invalid("expected an integer in P4")),
    }
}

fn count(value: i32) -> DbResult<usize> {
    usize::try_from(value).map_err(|_| invalid("negative field count"))
}

fn bytes4(op: &Instruction) -> DbResult<&[u8]> {
    match &op.p4 {
        P4::Bytes(bytes) => Ok(bytes),
        _ => Err(invalid("expected bytes in P4")),
    }
}

fn branch(op: &Instruction, taken: bool) -> DbResult<Flow> {
    if taken {
        Ok(Flow::Jump(op.p2.as_address()?))
    } else {
        Ok(Flow::Next)
    }
}

fn check_next(vm: &Execution<'_>) -> Flow {
    Flow::JumpWithInterrupt(Pc(vm.frame.pc.0 + 1))
}

fn corrupt(message: &'static str) -> DbError {
    DbError::new(ResultCode::CORRUPT, message)
}

fn sorter_compare(vm: &mut Execution<'_>, op: &Instruction) -> DbResult<Flow> {
    let FrameView {
        cursors, registers, ..
    } = &mut vm.frame;
    let input = &registers[register_index(registers, op.p3)?];
    if input.callback_value().borrowed_blob().is_none() {
        return Err(invalid("SorterCompare requires a packed BLOB key"));
    }
    let slot = open_slot(
        cursors
            .get_mut(op.p1.as_cursor()?.0 as usize)
            .ok_or_else(|| invalid("invalid sorter cursor"))?,
    )?;
    let fields = u16::try_from(int4(op)?)
        .ok()
        .and_then(NonZeroU16::new)
        .ok_or_else(|| invalid("invalid SorterCompare prefix width"))?;
    branch(
        op,
        !sorter_cursor(&mut slot.cursor)?
            .compare_prefix(input, fields)?
            .is_eq(),
    )
}

fn sorter(vm: &mut Execution<'_>, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    match op.opcode {
        Opcode::SorterData => {
            let FrameView {
                cursors, registers, ..
            } = &mut vm.frame;
            let output = register_index(registers, op.p2)?;
            let slot = cursors
                .get_mut(id.0 as usize)
                .ok_or_else(|| invalid("invalid sorter cursor"))?;
            sorter_cursor(&mut open_slot(slot)?.cursor)?.row_key(&mut registers[output])?;
            open_cursor(vm, op.p3.as_cursor()?)?
                .execution
                .invalidate_column_cache();
            Ok(Flow::Next)
        }
        Opcode::SorterInsert => {
            let FrameView {
                cursors, registers, ..
            } = &mut vm.frame;
            let input = register_index(registers, op.p2)?;
            registers[input].expand_blob()?;
            if registers[input].callback_value().borrowed_blob().is_none() {
                return Err(invalid("SorterInsert requires a packed BLOB key"));
            }
            let slot = cursors
                .get_mut(id.0 as usize)
                .ok_or_else(|| invalid("invalid sorter cursor"))?;
            sorter_cursor(&mut open_slot(slot)?.cursor)?.write(&registers[input])?;
            Ok(Flow::Next)
        }
        Opcode::ResetSorter => {
            let slot = open_cursor(vm, id)?;
            slot.execution.invalidate_column_cache();
            match &mut slot.cursor {
                VmCursor::Sorter(sorter) => sorter.reset(),
                VmCursor::Btree {
                    source: source @ BtreeSource::Transient(_),
                    cursor,
                } => {
                    with_source(host, *source, |host| {
                        let (tree, guard) = host.btree(*source)?;
                        mutation::clear_table_of_cursor(tree, guard, cursor)
                    })?;
                }
                _ => return Err(invalid("ResetSorter requires a sorter or ephemeral B-tree")),
            }
            Ok(Flow::Next)
        }
        _ => unreachable!(),
    }
}

/// Read the payload into an owned Mem, even for RowData P3!=0. A Rust VM
/// register cannot borrow a pager buffer across cursor moves or a yielded row.
struct RowPayload<'a, 'guard> {
    tree: &'a Btree,
    guard: &'a BtreeGuard<'guard>,
    cursor: RefCell<&'a mut BtCursor>,
    bound: u64,
}

impl PayloadReader for RowPayload<'_, '_> {
    fn max_record_size(&self) -> u64 {
        self.bound
    }

    fn local_payload(&self) -> &[u8] {
        &[]
    }

    fn read_payload(&self, offset: u32, output: &mut [u8]) -> DbResult<()> {
        self.cursor
            .borrow_mut()
            .read_payload(self.tree, self.guard, offset, output)
    }
}

fn cursor_value(vm: &mut Execution<'_>, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    match op.opcode {
        Opcode::RowData => {
            let FrameView {
                cursors, registers, ..
            } = &mut vm.frame;
            let output = register_index(registers, op.p2)?;
            let length_limit = registers[output].length_limit();
            registers[output].set_int64(0);
            let slot = open_slot(
                cursors
                    .get_mut(id.0 as usize)
                    .ok_or_else(|| invalid("invalid B-tree cursor"))?,
            )?;
            if slot.null_row || slot.execution.deferred.is_some() {
                return Err(invalid("RowData requires a positioned B-tree cursor"));
            }
            let (source, cursor) = btree_cursor(&mut slot.cursor)?;
            with_source(host, source, |host| {
                let (tree, guard) = host.btree(source)?;
                let amount = cursor.payload_size(tree, guard)?;
                if amount as usize > length_limit {
                    return Err(DbError::new(ResultCode::TOOBIG, "string or blob too big"));
                }
                let bound = cursor.max_record_size(tree, guard)? as u64;
                let reader = RowPayload {
                    tree,
                    guard,
                    cursor: RefCell::new(cursor),
                    bound,
                };
                registers[output].from_btree(&reader, 0, amount)
            })?;
        }
        Opcode::Rowid => {
            let out = op.p2.as_register()?;
            vm.register_mut(out)?.set_int64(0);
            let slot = open_cursor(vm, id)?;
            let rowid = if slot.null_row {
                None
            } else if let Some(seek) = &slot.execution.deferred {
                Some(seek.rowid)
            } else if let VmCursor::Virtual { cursor, .. } = slot.cursor {
                Some(host.virtual_rowid(cursor)?)
            } else {
                let (source, cursor) = btree_cursor(&mut slot.cursor)?;
                with_source(host, source, |host| {
                    let (tree, guard) = host.btree(source)?;
                    if sqlite3_btree_cursor_has_moved(Some(cursor)) {
                        slot.execution.invalidate_column_cache();
                        slot.null_row = sqlite3_btree_cursor_restore(
                            tree,
                            guard,
                            cursor,
                            get_and_init_page,
                            None,
                            None,
                        )?;
                    }
                    if slot.null_row {
                        Ok(None)
                    } else {
                        cursor.integer_key(tree, guard).map(Some)
                    }
                })?
            };
            let out = vm.register_mut(out)?;
            match rowid {
                Some(rowid) => out.set_int64(rowid),
                None => out.set_null(),
            }
        }
        _ => unreachable!(),
    }
    Ok(Flow::Next)
}

fn cursor_null_state(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: &mut dyn VmHost,
) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    match op.opcode {
        Opcode::Stale => {
            let slot = open_cursor(vm, id)?;
            if !matches!(slot.cursor, VmCursor::Pseudo { .. }) {
                return Err(invalid("Stale requires a pseudo-cursor"));
            }
            slot.execution.invalidate_column_cache();
        }
        Opcode::NullRow => {
            let slot = vm.cursor_slot(id)?.get_or_insert_with(|| CursorSlot {
                cursor: VmCursor::Pseudo {
                    record: None,
                    columns: 1,
                },
                null_row: true,
                sequence: 0,
                execution: CursorExecution::default(),
            });
            slot.null_row = op.p2.as_i32()? == 0;
            slot.execution.invalidate_column_cache();
            match &mut slot.cursor {
                VmCursor::Btree { source, cursor } => with_source(host, *source, |host| {
                    let (tree, guard) = host.btree(*source)?;
                    cursor.clear_position(tree, guard)
                })?,
                VmCursor::Pseudo {
                    record: Some(record),
                    ..
                } => {
                    slot.null_row = true;
                    let record = *record;
                    vm.register_mut(record)?.set_str(
                        Some(ByteSource::Static(&[2, 0])),
                        ByteLength::Exact(2),
                        None,
                        false,
                    )?;
                }
                _ => {}
            }
        }
        _ => unreachable!(),
    }
    Ok(Flow::Next)
}

fn iterate(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: &mut dyn SorterIndexSchemaHost,
) -> DbResult<Flow> {
    use Opcode::*;
    if op.opcode == Sort {
        let counter = &mut vm.statement.counters[SORT_COUNT];
        *counter = counter.wrapping_add(1);
    }
    let slot = open_cursor(vm, op.p1.as_cursor()?)?;
    match op.opcode {
        IfEmpty | IfSizeBetween => {
            if op.opcode == IfSizeBetween {
                slot.execution.invalidate_column_cache();
            }
            let (source, cursor) = btree_cursor(&mut slot.cursor)?;
            let take = with_source(host, source, |host| {
                let (tree, guard) = host.btree(source)?;
                if op.opcode == IfEmpty {
                    return cursor.is_empty(tree, guard);
                }
                let estimate = if cursor.first(tree, guard)? == CursorPosition::End {
                    -1
                } else {
                    let rows = cursor.row_count_estimate(tree, guard)?;
                    if rows <= 0 {
                        return Err(corrupt("invalid B-tree row-count estimate"));
                    }
                    i32::from(log_est(rows as u64))
                };
                Ok(estimate >= op.p3.as_i32()? && estimate <= int4(op)?)
            })?;
            branch(op, take)
        }
        SeekEnd | Last | Rewind | Sort => {
            let (source, cursor) = btree_cursor(&mut slot.cursor)?;
            if op.opcode == SeekEnd {
                slot.execution.seek_result = Ordering::Less;
                if !sqlite3_btree_cursor_has_moved(Some(cursor)) {
                    return Ok(Flow::Next);
                }
            }
            let positioned = with_source(host, source, |host| {
                let (tree, guard) = host.btree(source)?;
                if matches!(op.opcode, Last | SeekEnd) {
                    cursor.last(tree, guard)
                } else {
                    cursor.first(tree, guard)
                }
            });
            slot.execution.deferred = None;
            slot.execution.invalidate_column_cache();
            let empty = positioned? == CursorPosition::End;
            slot.null_row = empty;
            branch(op, empty && op.p2.as_i32()? > 0)
        }
        Prev | Next => {
            if slot.execution.deferred.is_some() {
                return Err(invalid("cannot advance a deferred cursor"));
            }
            let (source, cursor) = btree_cursor(&mut slot.cursor)?;
            let flags =
                u8::try_from(op.p3.as_i32()?).map_err(|_| invalid("invalid cursor step flags"))?;
            let next = if slot.execution.key.is_some() {
                with_index_source(host, source, |host| {
                    let IndexAccess {
                        tree,
                        guard,
                        records,
                    } = host.index_access(source)?;
                    with_index_ops(records, |ops| {
                        step_btree(op.opcode, tree, guard, cursor, flags, Some(ops))
                    })
                })
            } else {
                with_source(host, source, |host| {
                    let (tree, guard) = host.btree(source)?;
                    step_btree(op.opcode, tree, guard, cursor, flags, None)
                })
            };
            slot.execution.invalidate_column_cache();
            let has_row = next? == CursorPosition::Row;
            slot.null_row = !has_row;
            finish_iteration(vm, op, has_row)
        }
        _ => unreachable!(),
    }
}

fn sorter_iterate(vm: &mut Execution<'_>, op: &Instruction) -> DbResult<Flow> {
    if op.opcode == Opcode::SorterSort {
        let counter = &mut vm.statement.counters[SORT_COUNT];
        *counter = counter.wrapping_add(1);
        let slot = open_cursor(vm, op.p1.as_cursor()?)?;
        slot.execution.invalidate_column_cache();
        slot.null_row = !sorter_cursor(&mut slot.cursor)?.rewind()?;
        return branch(op, slot.null_row && op.p2.as_i32()? > 0);
    }
    let slot = open_cursor(vm, op.p1.as_cursor()?)?;
    let next = sorter_cursor(&mut slot.cursor)?.next();
    slot.execution.invalidate_column_cache();
    slot.null_row = !next?;
    let has_row = !slot.null_row;
    finish_iteration(vm, op, has_row)
}

fn finish_iteration(vm: &mut Execution<'_>, op: &Instruction, has_row: bool) -> DbResult<Flow> {
    if !has_row {
        return Ok(check_next(vm));
    }
    let counter = vm
        .statement
        .counters
        .get_mut(usize::from(op.p5))
        .ok_or_else(|| invalid("invalid statement event counter"))?;
    *counter = counter.wrapping_add(1);
    Ok(Flow::JumpWithInterrupt(op.p2.as_address()?))
}

fn step_btree(
    opcode: Opcode,
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    flags: u8,
    ops: Option<IndexRecordOps<'_>>,
) -> DbResult<CursorPosition> {
    if opcode == Opcode::Prev {
        cursor.previous(tree, guard, flags, ops)
    } else {
        cursor.next(tree, guard, flags, ops)
    }
}

pub(crate) fn with_index_ops<T>(
    records: &dyn IndexRecords,
    run: impl FnOnce(IndexRecordOps<'_>) -> DbResult<T>,
) -> DbResult<T> {
    let mut unpack = |key: &KeyInfo, packed: &[u8], out: &mut Vec<Value>| {
        let KeyInfo::Index {
            key_fields, fields, ..
        } = key
        else {
            return Err(invalid("expected index key info"));
        };
        records.unpack(
            key,
            packed,
            (usize::from(*key_fields) + 1).min(fields.len()),
            out,
        )
    };
    let mut compare = |packed: &[u8], key: &mut UnpackedRecord<'_>| records.compare(packed, key);
    run(IndexRecordOps {
        unpack: &mut unpack,
        compare: &mut compare,
    })
}

fn key_info(slot: &CursorSlot) -> DbResult<&KeyInfo> {
    slot.execution
        .key
        .as_deref()
        .ok_or_else(|| invalid("expected an index cursor"))
}

fn unpacked<'a>(
    info: &'a KeyInfo,
    fields: &'a [Value],
    default_order: Ordering,
) -> UnpackedRecord<'a> {
    UnpackedRecord {
        info,
        fields,
        cached_prefix: None,
        default_order,
        less: Ordering::Less,
        greater: Ordering::Greater,
        error: None,
        equality_seen: false,
    }
}

fn register_values(registers: &[Mem<'_>], first: Operand, count: usize) -> DbResult<Vec<Value>> {
    let span = if count == 0 {
        &[]
    } else {
        let start = register_index(registers, first)?;
        registers
            .get(
                start
                    ..start
                        .checked_add(count)
                        .ok_or_else(|| invalid("register span overflow"))?,
            )
            .ok_or_else(|| invalid("register span is outside the active frame"))?
    };
    let mut values = Vec::new();
    values.try_reserve_exact(span.len())?;
    for register in span {
        values.push(register.callback_value().copy_cell()?.into_value()?);
    }
    Ok(values)
}

fn read_index_key(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
) -> DbResult<Vec<u8>> {
    let size = cursor.payload_size(tree, guard)?;
    if size == 0
        || size > i32::MAX as u32
        || i64::from(size) > cursor.max_record_size(tree, guard)?
    {
        return Err(corrupt("invalid index record size"));
    }
    let mut record = Vec::new();
    record.try_reserve_exact(size as usize)?;
    record.resize(size as usize, 0);
    cursor.read_payload(tree, guard, 0, &mut record)?;
    Ok(record)
}

fn index_bound(
    opcode: Opcode,
    records: &dyn IndexRecords,
    info: &KeyInfo,
    record: &[u8],
    fields: &[Value],
) -> DbResult<bool> {
    use Opcode::*;
    let default = if matches!(opcode, IdxLE | IdxGT) {
        Ordering::Less
    } else {
        Ordering::Equal
    };
    let order = compare_record(records, record, &mut unpacked(info, fields, default))?;
    Ok(if matches!(opcode, IdxLE | IdxLT) {
        order.is_lt()
    } else {
        !order.is_lt()
    })
}

fn compare_record(
    records: &dyn IndexRecords,
    packed: &[u8],
    key: &mut UnpackedRecord<'_>,
) -> DbResult<Ordering> {
    let order = records.compare(packed, key)?;
    if let Some(code) = key.error {
        return Err(DbError::new(code, "index record comparison failed"));
    }
    Ok(order)
}

fn fallback_info(op: &Instruction, host: &dyn SorterIndexSchemaHost) -> DbResult<IndexFallback> {
    match op.p4 {
        P4::Index(id) => host.index_fallback(id),
        _ => Err(invalid("expected an index ID in P4")),
    }
}

fn expired() -> DbError {
    DbError::new(ResultCode::SCHEMA, "database schema has changed")
}

fn nearby_index_key(
    access: &IndexAccess<'_>,
    cursor: &mut BtCursor,
    key: &UnpackedRecord<'_>,
    mask: u64,
    integrity: bool,
) -> DbResult<bool> {
    if mask == 0 || cursor.eof(access.tree, access.guard)? {
        return Ok(false);
    }
    let IndexAccess {
        tree,
        guard,
        records,
    } = access;
    let mut remaining = Some(INDEX_SEARCH_RADIUS * 2);
    for _ in 0..INDEX_SEARCH_RADIUS {
        if cursor.eof(tree, guard)? {
            break;
        }
        if cursor.previous(tree, guard, 0, None)? == CursorPosition::End {
            cursor.first(tree, guard)?;
            remaining = None;
            break;
        }
    }
    loop {
        while !cursor.eof(tree, guard)? && remaining != Some(0) {
            let record = read_index_key(tree, guard, cursor)?;
            if matching_index_fields(&record, mask, key, integrity, |i, actual, expected| {
                records.equal_field(key.info, i, &actual.to_value()?, expected)
            })? {
                return Ok(true);
            }
            if let Some(left) = &mut remaining {
                *left -= 1;
            }
            if cursor.next(tree, guard, 0, None)? == CursorPosition::End {
                break;
            }
        }
        if integrity || remaining.is_none() || cursor.first(tree, guard)? == CursorPosition::End {
            return Ok(false);
        }
        remaining = None;
    }
}

fn index(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: &mut dyn SorterIndexSchemaHost,
) -> DbResult<Flow> {
    use Opcode::*;
    let id = op.p1.as_cursor()?;
    let FrameView {
        cursors,
        registers,
        changes,
        ..
    } = &mut vm.frame;
    let slot = open_slot(
        cursors
            .get_mut(id.0 as usize)
            .ok_or_else(|| invalid("invalid index cursor"))?,
    )?;
    let info = slot
        .execution
        .key
        .clone()
        .ok_or_else(|| invalid("expected an index cursor"))?;
    if slot.execution.deferred.is_some() {
        return Err(invalid("index cursor has a deferred table seek"));
    }
    let (source, cursor) = btree_cursor(&mut slot.cursor)?;
    match op.opcode {
        IdxLE | IdxGT | IdxLT | IdxGE => {
            let values = register_values(registers, op.p3, count(int4(op)?)?)?;
            let taken = with_index_source(host, source, |host| {
                let IndexAccess {
                    tree,
                    guard,
                    records,
                } = host.index_access(source)?;
                let packed = read_index_key(tree, guard, cursor)?;
                index_bound(op.opcode, records, &info, &packed, &values)
            })?;
            branch(op, taken)
        }
        IdxInsert => {
            if op.p5 & u16::from(OPFLAG_NCHANGE) != 0 {
                **changes = changes.wrapping_add(1);
            }
            let input = register_index(registers, op.p2)?;
            registers[input].expand_blob()?;
            let values = register_values(
                registers,
                op.p3,
                match op.p4 {
                    P4::None => 0,
                    _ => count(int4(op)?)?,
                },
            )?;
            let flags = (op.p5 as u8) & (BTREE_APPEND | BTREE_SAVEPOSITION | BTREE_PREFORMAT);
            let encoded_key = match registers[input].callback_value().borrowed_blob() {
                Some(key) => key,
                None if flags & BTREE_PREFORMAT != 0 => &[],
                None => return Err(invalid("IdxInsert requires a packed BLOB key")),
            };
            let seek = if op.p5 & u16::from(OPFLAG_USESEEKRESULT) != 0 {
                slot.execution.seek_result
            } else {
                Ordering::Equal
            };
            let result = with_index_source(host, source, |host| {
                let IndexAccess {
                    tree,
                    guard,
                    records,
                } = host.index_access(source)?;
                with_index_ops(records, |ops| {
                    mutation::insert(
                        tree,
                        guard,
                        cursor,
                        &BtreePayload::Index {
                            encoded_key,
                            unpacked_key: &values,
                        },
                        InsertHint { flags, seek },
                        Some(ops),
                    )
                })
            });
            slot.execution.invalidate_column_cache();
            result?;
            Ok(Flow::Next)
        }
        IdxDelete => {
            if op.p5 == 0 {
                return Err(invalid("IdxDelete requires an unpacked key"));
            }
            let values = register_values(registers, op.p2, usize::from(op.p5))?;
            let mut key = unpacked(&info, &values, Ordering::Equal);
            let new_key = if op.p3.as_i32()? != 0 {
                Some(register_index(registers, op.p3)?)
            } else {
                None
            };
            slot.execution.invalidate_column_cache();
            let selected = with_index_source(host, source, |host| {
                let access = host.index_access(source)?;
                let order = seek_index(
                    access.tree,
                    access.guard,
                    cursor,
                    &mut key,
                    get_and_init_page,
                    &mut |packed, key| compare_record(access.records, packed, key),
                )?;
                Ok(order == Ordering::Equal)
            })?;
            if !selected {
                if host.statement_expired() {
                    return Err(expired());
                }
                let fallback = fallback_info(op, host)?;
                let matched = if fallback.approximate == 0 {
                    false
                } else {
                    // Even if the seek used a prefix, the fallback must also
                    // match the primary key columns, including the rowid.
                    let values = register_values(registers, op.p2, fallback.columns)?;
                    let key = unpacked(&info, &values, Ordering::Equal);
                    with_index_source(host, source, |host| {
                        let access = host.index_access(source)?;
                        nearby_index_key(&access, cursor, &key, fallback.approximate, false)
                    })?
                };
                if !matched {
                    if !host.writable_schema() {
                        return Err(DbError::new(CORRUPT_INDEX, "index corruption"));
                    }
                    slot.execution.seek_result = Ordering::Equal;
                    return Ok(Flow::Next);
                }
            }
            let skip_delete = with_index_source(host, source, |host| {
                let IndexAccess {
                    tree,
                    guard,
                    records,
                } = host.index_access(source)?;
                if let Some(index) = new_key {
                    if !registers[index].is_null() {
                        let size = cursor.payload_size(tree, guard)?;
                        let bound = cursor.max_record_size(tree, guard)? as u64;
                        let reader = RowPayload {
                            tree,
                            guard,
                            cursor: RefCell::new(cursor),
                            bound,
                        };
                        if super::helpers::vdbe_index_key_compare(
                            &reader,
                            size,
                            &mut registers[index],
                        )? {
                            return Ok(true);
                        }
                    }
                }
                with_index_ops(records, |ops| {
                    mutation::delete(tree, guard, cursor, BTREE_AUXDELETE, Some(ops))
                })?;
                Ok(false)
            })?;
            if !skip_delete {
                slot.execution.seek_result = Ordering::Equal;
            }
            Ok(Flow::Next)
        }
        IFindKey => {
            if host.statement_expired() {
                return Err(expired());
            }
            let fallback = fallback_info(op, host)?;
            let values = register_values(registers, op.p3, fallback.columns)?;
            let key = unpacked(&info, &values, Ordering::Equal);
            slot.execution.invalidate_column_cache();
            let matched = with_index_source(host, source, |host| {
                Ok(nearby_index_key(
                    &host.index_access(source)?,
                    cursor,
                    &key,
                    fallback.approximate,
                    true,
                ))
            })?;
            // The integrity pragma reports a missing entry even when the
            // optional proximity search itself returns an error.
            if matches!(matched, Ok(true)) {
                slot.null_row = false;
                Ok(Flow::Next)
            } else {
                branch(op, true)
            }
        }
        _ => unreachable!(),
    }
}

pub fn finish_seek(slot: &mut CursorSlot, host: &mut dyn VmHost) -> DbResult<()> {
    if let Some(seek) = &slot.execution.deferred {
        let rowid = seek.rowid;
        let (source, cursor) = btree_cursor(&mut slot.cursor)?;
        with_source(host, source, |host| {
            let (tree, guard) = host.btree(source)?;
            if cursor.seek_table(tree, guard, rowid, false)? != Ordering::Equal {
                return Err(corrupt("deferred seek did not find the table row"));
            }
            Ok(())
        })?;
        slot.execution.deferred = None;
        slot.execution.invalidate_column_cache();
    }
    Ok(())
}

fn deferred(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: &mut dyn SorterIndexSchemaHost,
) -> DbResult<Flow> {
    let id = op.p1.as_cursor()?;
    let slot = open_cursor(vm, id)?;
    let mut key_columns = 0;
    let rowid = if matches!(slot.cursor, VmCursor::Pseudo { record: None, .. }) && slot.null_row {
        None
    } else {
        let KeyInfo::Index { fields, .. } = key_info(slot)? else {
            return Err(invalid("expected an index key descriptor"));
        };
        key_columns = fields.len();
        let (source, cursor) = btree_cursor(&mut slot.cursor)?;
        with_index_source(host, source, |host| {
            if sqlite3_btree_cursor_has_moved(Some(cursor)) {
                slot.execution.invalidate_column_cache();
                let IndexAccess {
                    tree,
                    guard,
                    records,
                } = host.index_access(source)?;
                if with_index_ops(records, |ops| {
                    sqlite3_btree_cursor_restore(
                        tree,
                        guard,
                        cursor,
                        get_and_init_page,
                        Some(ops),
                        None,
                    )
                })? {
                    slot.null_row = true;
                }
            }
            if slot.null_row {
                Ok(None)
            } else {
                let (tree, guard) = host.btree(source)?;
                read_index_key(tree, guard, cursor)
                    .and_then(|record| {
                        index_rowid(&record).map_err(|_| corrupt("invalid index rowid"))
                    })
                    .map(Some)
            }
        })?
    };
    if op.opcode == Opcode::IdxRowid {
        let out = vm.register_mut(op.p2.as_register()?)?;
        match rowid {
            Some(rowid) => out.set_int64(rowid),
            None => out.set_null(),
        }
    } else if let Some(rowid) = rowid {
        let map = match &op.p4 {
            P4::IntArray(map) => Some(Arc::clone(map)),
            P4::None => None,
            _ => return Err(invalid("expected a covering-column map in P4")),
        };
        let target = op.p3.as_cursor()?;
        let seek = DeferredSeek {
            rowid,
            index: id,
            map,
        };
        seek.validate(target, key_columns)?;
        let table = open_cursor(vm, target)?;
        if !matches!(table.cursor, VmCursor::Btree { .. }) || table.execution.key.is_some() {
            return Err(invalid("DeferredSeek target must be a table cursor"));
        }
        table.null_row = false;
        table.execution.record_deferred_seek(seek);
    } else {
        return Err(corrupt("deferred seek has no index row"));
    }
    Ok(Flow::Next)
}

fn require_schema_idle(activity: DdlActivity) -> DbResult<()> {
    if activity.preparing {
        Err(DbError::new(
            ResultCode::ERROR,
            "cannot change the schema while another statement is being prepared",
        ))
    } else {
        Ok(())
    }
}

fn locked() -> DbError {
    DbError::new(ResultCode::LOCKED, "database table is locked")
}

fn root_page(operand: Operand) -> DbResult<u32> {
    let page = operand.as_i32()? as u32;
    if page == 0 {
        return Err(invalid("expected a positive B-tree root page"));
    }
    Ok(page)
}

fn schema(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: &mut dyn SorterIndexSchemaHost,
) -> DbResult<Flow> {
    use Opcode::*;
    match op.opcode {
        Destroy => {
            let activity = host.ddl_activity();
            require_schema_idle(activity)?;
            let out = vm.register_mut(op.p2.as_register()?)?;
            out.set_null();
            if activity.readers.saturating_sub(activity.destroy_exemptions) > 1 {
                return Err(locked());
            }
            let root = root_page(op.p1)?;
            if root == 1 {
                return Err(invalid("cannot destroy the schema root"));
            }
            let db = op.p3.as_database()?;
            let (tree, guard) = host.btree(BtreeSource::Database(db))?;
            let moved = mutation::drop_table(tree, guard, root);
            out.set_int64(0);
            if let Some(old) = moved? {
                out.set_int64(i64::from(old));
                *vm.reset_schema_on_fault = Some(db);
                host.root_page_moved(db, old, root)?;
            }
        }
        DbLock => {
            if host.ddl_activity().readers > 1 {
                return Err(locked());
            }
        }
        NoWriter => {
            if host.other_writer(op.p2.as_database()?, root_page(op.p1)?)? {
                return Err(locked());
            }
        }
        Clear => {
            let db = op.p2.as_database()?;
            let root = op.p1.as_i32()? as u32;
            let count_register = op.p3.as_i32()?;
            let mut changes = 0;
            let (tree, guard) = host.btree(BtreeSource::Database(db))?;
            let clear = mutation::clear_table(tree, guard, root, Some(&mut changes));
            if count_register != 0 {
                *vm.frame.changes = vm.frame.changes.wrapping_add(changes);
                if count_register > 0 {
                    let out = vm.register_mut(op.p3.as_register()?)?;
                    out.set_int64(integer(out)?.wrapping_add(changes));
                }
            }
            clear.map_err(|error| {
                if root == 0 && error.code == ResultCode::CORRUPT {
                    corrupt(super::exit::default_error_message(error.code))
                } else {
                    error
                }
            })?;
        }
        CreateBtree => {
            let db = op.p1.as_database()?;
            let flags = u8::try_from(op.p3.as_i32()?)
                .ok()
                .filter(|flags| matches!(*flags, BTREE_INTKEY | BTREE_BLOBKEY))
                .ok_or_else(|| invalid("invalid B-tree creation flags"))?;
            let out = vm.register_mut(op.p2.as_register()?)?;
            out.set_int64(0);
            let (tree, guard) = host.btree(BtreeSource::Database(db))?;
            out.set_int64(i64::from(mutation::create_table(tree, guard, flags)?));
        }
        SqlExec => {
            let flags = op.p1.as_i32()?;
            let options = SqlExecOptions {
                suppress_authorizer_and_trace: flags & 1 != 0,
                analysis_limit: if flags & 2 != 0 {
                    Some(op.p2.as_i32()?)
                } else {
                    None
                },
            };
            host.sql_exec(bytes4(op)?, options)?;
        }
        ParseSchema => {
            require_schema_idle(host.ddl_activity())?;
            let db = op.p1.as_database()?;
            let filter = if matches!(&op.p4, P4::None) {
                None
            } else {
                Some(bytes4(op)?)
            };
            let max_page = (|| {
                if filter.is_some() {
                    let (tree, guard) = host.btree(BtreeSource::Database(db))?;
                    Ok(Some(tree.read_view(guard)?.page_count))
                } else {
                    Ok(None)
                }
            })();
            let parse = max_page.and_then(|max_page| {
                let initialized = host.parse_schema(db, filter, op.p5, max_page)?;
                if filter.is_some() && initialized == 0 {
                    return Err(corrupt("schema reparse matched no rows"));
                }
                Ok(())
            });
            if parse.is_err() {
                host.reset_all_schemas_and_expire();
            }
            parse?;
        }
        LoadAnalysis => {
            require_schema_idle(host.ddl_activity())?;
            host.load_analysis(op.p1.as_database()?)?;
        }
        DropTable | DropIndex | DropTrigger => {
            require_schema_idle(host.ddl_activity())?;
            let kind = match op.opcode {
                DropTable => SchemaObject::Table,
                DropIndex => SchemaObject::Index,
                DropTrigger => SchemaObject::Trigger,
                _ => unreachable!(),
            };
            host.unlink_schema_object(op.p1.as_database()?, kind, bytes4(op)?)?;
        }
        IntegrityCk => return integrity_check(vm, op, host),
        _ => unreachable!(),
    }
    Ok(Flow::Next)
}

fn integrity_check(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: &mut dyn SorterIndexSchemaHost,
) -> DbResult<Flow> {
    let n_root = count(op.p2.as_i32()?)?;
    let P4::IntArray(roots) = &op.p4 else {
        return Err(invalid("expected an integrity-check root page array in P4"));
    };
    let roots = roots
        .split_first()
        .filter(|(length, roots)| {
            **length as usize == n_root && n_root != 0 && roots.len() >= n_root
        })
        .map(|(_, roots)| &roots[..n_root])
        .ok_or_else(|| invalid("invalid integrity-check root count"))?;
    let budget = op.p1.as_register()?;
    let budget_value = integer(vm.register(budget)?)?;
    let max_errors = i32::try_from(budget_value)
        .ok()
        .and_then(|n| n.checked_add(1))
        .filter(|n| *n >= 0)
        .ok_or_else(|| invalid("invalid integrity-check error budget"))?;
    let output = Register(
        budget
            .0
            .checked_add(1)
            .ok_or_else(|| invalid("register index overflow"))?,
    );
    vm.register(output)?;
    let width = u32::try_from(n_root).map_err(|_| invalid("invalid integrity-check root count"))?;
    let range = row_range(vm.frame.program.layout(), op.p3.as_register()?, width)?;
    let db = Operand::Int(i32::from(op.p5)).as_database()?;
    let mut counts = Vec::new();
    counts.try_reserve_exact(n_root)?;
    counts.resize(n_root, Value::Null);
    let mut message = Vec::new();
    let result = {
        let IntegrityAccess {
            tree,
            guard,
            options,
        } = host.integrity_access(db, max_errors)?;
        mutation::integrity_check(tree, guard, roots, &mut counts, options, &mut message)
    };
    for (register, count) in vm.frame.registers[range].iter_mut().zip(counts) {
        if let Value::Integer(count) = count {
            register.set_int64(count);
        }
    }
    vm.register_mut(output)?.set_null();
    let errors = result?;
    if errors != 0 {
        vm.register_mut(budget)?
            .set_int64(budget_value - i64::from(errors - 1));
        let len = message.len();
        let out = vm.register_mut(output)?;
        out.set_str(
            Some(ByteSource::Owned(message)),
            ByteLength::Exact(len),
            Some(Encoding::Utf8),
            false,
        )?;
        out.change_encoding(host.result_encoding())?;
    }
    Ok(check_next(vm))
}

fn rowset(vm: &mut Execution<'_>, op: &Instruction) -> DbResult<Flow> {
    let set = op.p1.as_register()?;
    match op.opcode {
        Opcode::RowSetRead => {
            let cell = vm.register_mut(set)?;
            if let Some(value) = cell.rowset_mut().and_then(|set| set.next_rowid()) {
                vm.register_mut(op.p3.as_register()?)?.set_int64(value);
                Ok(check_next(vm))
            } else {
                cell.set_null();
                Ok(Flow::JumpWithInterrupt(op.p2.as_address()?))
            }
        }
        Opcode::RowSetAdd | Opcode::RowSetTest => {
            let (operand, batch) = if op.opcode == Opcode::RowSetTest {
                let batch = int4(op)?;
                if batch < -1 {
                    return Err(invalid("invalid RowSet batch"));
                }
                (op.p3, batch)
            } else {
                (op.p2, 0)
            };
            let rowid = integer(vm.register(operand.as_register()?)?)?;
            let cell = vm.register_mut(set)?;
            let set = if cell.rowset_mut().is_some() {
                cell.rowset_mut().expect("checked RowSet register")
            } else {
                cell.set_rowset()?
            };
            if batch != 0 && set.test(batch, rowid) {
                return branch(op, true);
            }
            if batch >= 0 {
                set.insert(rowid)?;
            }
            Ok(Flow::Next)
        }
        _ => unreachable!(),
    }
}

fn trigger(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: Option<&dyn SorterIndexSchemaHost>,
) -> DbResult<Flow> {
    match op.opcode {
        Opcode::Program => {
            let P4::SubProgram(id) = op.p4 else {
                return Err(invalid("expected a subprogram ID in P4"));
            };
            vm.register(op.p3.as_register()?)?;
            let root = vm
                .parents
                .frame(0)
                .map_or(vm.frame.program, |parent| parent.program);
            let child = root
                .subprogram(id)
                .ok_or_else(|| invalid("unknown trigger subprogram"))?;
            if let Some(trigger) = child.trigger.filter(|_| op.p5 != 0) {
                for index in 0..vm.parents.depth() {
                    let caller = vm
                        .parents
                        .frame(index)
                        .ok_or_else(|| invalid("missing suspended trigger frame"))?;
                    let active = match caller.call.p4 {
                        P4::SubProgram(id) if caller.call.opcode == Opcode::Program => {
                            root.subprogram(id).and_then(|program| program.trigger)
                        }
                        _ => None,
                    };
                    if active == Some(trigger) {
                        return Ok(Flow::Next);
                    }
                }
            }
            let host = host.ok_or_else(|| invalid("Program requires trigger services"))?;
            if vm.parents.depth() >= host.trigger_depth_limit() {
                return Err(DbError::new(ResultCode::ERROR, "triggers nested too deep"));
            }
            let ignore = op.p2.as_address()?;
            Ok(Flow::EnterFrame {
                program: Arc::clone(&child.program),
                ignore: (ignore != Pc(0)).then_some(ignore),
            })
        }
        Opcode::Param => {
            let parent_index = vm
                .parents
                .depth()
                .checked_sub(1)
                .ok_or_else(|| invalid("Param outside a trigger"))?;
            let parent = vm
                .parents
                .frame(parent_index)
                .filter(|parent| parent.call.opcode == Opcode::Program)
                .ok_or_else(|| invalid("missing parent Program opcode"))?;
            let source = parent
                .call
                .p1
                .as_i32()?
                .checked_add(op.p1.as_i32()?)
                .ok_or_else(|| invalid("trigger parameter index overflow"))?;
            let source = register_index(parent.registers, Operand::Int(source))?;
            let out = register_index(vm.frame.registers, op.p2)?;
            // Both frames outlive this instruction, but a Mem cannot borrow
            // its parent across a yield or another frame switch.
            vm.frame.registers[out].copy_from(&parent.registers[source])?;
            Ok(Flow::Next)
        }
        Opcode::MemMax => {
            let input = op.p2.as_register()?;
            let output = vm
                .parents
                .root_registers_mut()
                .unwrap_or(vm.frame.registers);
            let index = register_index(output, op.p1)?;
            output[index].integerify();
            let source = vm.register_mut(input)?;
            source.integerify();
            let value = source.int_value();
            let root = vm
                .parents
                .root_registers_mut()
                .unwrap_or(vm.frame.registers);
            if value > root[index].int_value() {
                root[index].set_int64(value);
            }
            Ok(Flow::Next)
        }
        _ => unreachable!(),
    }
}

fn foreign_keys(
    vm: &mut Execution<'_>,
    op: &Instruction,
    host: &mut dyn SorterIndexSchemaHost,
) -> DbResult<Flow> {
    let deferred = op.p1.as_i32()? != 0;
    let counters = host.fk_counters();
    if op.opcode == Opcode::FkIfZero {
        let selected = if deferred {
            counters.deferred
        } else {
            vm.statement.immediate_fk
        };
        return branch(op, selected == 0 && counters.deferred_immediate == 0);
    }
    let counter = if deferred {
        &mut counters.deferred
    } else if counters.defer_immediate {
        &mut counters.deferred_immediate
    } else {
        &mut vm.statement.immediate_fk
    };
    *counter = counter.wrapping_add(i64::from(op.p2.as_i32()?));
    Ok(Flow::Next)
}

fn limit(vm: &mut Execution<'_>, op: &Instruction) -> DbResult<Flow> {
    let register = op.p1.as_register()?;
    let value = integer(vm.register(register)?)?;
    match op.opcode {
        Opcode::OffsetLimit => {
            let offset = integer(vm.register(op.p3.as_register()?)?)?;
            let combined = if value > 0 {
                value.checked_add(offset.max(0)).unwrap_or(-1)
            } else {
                -1
            };
            vm.register_mut(op.p2.as_register()?)?.set_int64(combined);
            Ok(Flow::Next)
        }
        Opcode::IfPos => {
            if value > 0 {
                vm.register_mut(register)?
                    .set_int64(value.wrapping_sub(i64::from(op.p3.as_i32()?)));
            }
            branch(op, value > 0)
        }
        Opcode::IfNotZero => {
            if value > 0 {
                vm.register_mut(register)?.set_int64(value - 1);
            }
            branch(op, value != 0)
        }
        Opcode::DecrJumpZero => {
            let value = value.saturating_sub(1);
            vm.register_mut(register)?.set_int64(value);
            branch(op, value == 0)
        }
        _ => unreachable!(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{ProgramBuilder, ProgramLayout, SubProgram};
    use crate::vdbe::{HaltContext, HaltOutcome, SorterCursor, TriggerCounters, VirtualCursorId};
    use core::sqliteint::{InterruptFlag, SubProgramId, TriggerId, VirtualTableId};
    use storage::btmutex::BtreeLocks;
    use storage::btree::{
        cursor::{close_cursor, open_cursor_locked},
        transaction::{begin_transaction, open, trip_all_cursors, BeginOptions},
        TransactionRequest, BTREE_MEMORY, BTREE_WRCSR,
    };
    use vfs::{os::OpenFlags, os_unix::part_02::UnixVfs};

    #[derive(Default)]
    struct Host<'a> {
        interrupt: InterruptFlag,
        ddl: DdlActivity,
        fk: DeferredForeignKeys,
        depth: usize,
        nested: Vec<(Vec<u8>, SqlExecOptions)>,
        parse_error: Option<DbError>,
        virtual_rowid: Option<DbResult<i64>>,
        resets: usize,
        tree: Option<(&'a mut Btree, &'a BtreeGuard<'a>)>,
        fallback: Option<IndexFallback>,
    }

    impl VmHost for Host<'_> {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn sorter_index_schema_host(&mut self) -> DbResult<&mut dyn SorterIndexSchemaHost> {
            Ok(self)
        }

        fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
            assert_eq!(source, BtreeSource::Database(DbId::MAIN));
            let (tree, guard) = self.tree.as_mut().expect("unexpected B-tree access");
            Ok((tree, guard))
        }

        fn close_btree_cursor(&mut self, source: BtreeSource, cursor: BtCursor) -> DbResult<()> {
            let (tree, guard) = self.btree(source)?;
            close_cursor(tree, guard, cursor).map(drop)
        }

        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }

        fn publish_trigger_changes(&mut self, changes: i64) {
            assert_eq!(changes, 0);
        }

        fn restore_trigger_counters(&mut self, _: TriggerCounters) {}

        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }

        fn virtual_rowid(&mut self, cursor: VirtualCursorId) -> DbResult<i64> {
            assert_eq!(cursor, VirtualCursorId(4));
            self.virtual_rowid.take().expect("unexpected xRowid call")
        }
    }

    struct TestFrame {
        program: Arc<Program>,
        pc: Pc,
        registers: Vec<Mem<'static>>,
        cursors: Vec<Option<CursorSlot>>,
        changes: i64,
    }

    impl TestFrame {
        fn new(program: Arc<Program>) -> Self {
            let layout = program.layout();
            Self {
                program,
                pc: Pc(0),
                registers: (0..layout.registers).map(|_| Mem::default()).collect(),
                cursors: (0..layout.cursors).map(|_| None).collect(),
                changes: 0,
            }
        }
    }

    impl ParentFrames for Vec<TestFrame> {
        fn depth(&self) -> usize {
            self.len()
        }

        fn frame(&self, index: usize) -> Option<ParentFrameView<'_>> {
            let frame = self.get(index)?;
            Some(ParentFrameView {
                program: &frame.program,
                call: frame.program.instruction(frame.pc)?,
                registers: &frame.registers,
            })
        }

        fn root_registers_mut(&mut self) -> Option<&mut [Mem<'static>]> {
            self.first_mut().map(|frame| frame.registers.as_mut_slice())
        }
    }

    struct Fixture {
        frame: TestFrame,
        parents: Vec<TestFrame>,
        statement: StatementExecution,
        reset_schema_on_fault: Option<DbId>,
    }

    impl Fixture {
        fn new(program: Arc<Program>) -> Self {
            Self {
                frame: TestFrame::new(program),
                parents: Vec::new(),
                statement: StatementExecution::default(),
                reset_schema_on_fault: None,
            }
        }

        fn register(&self, register: Register) -> &Mem<'static> {
            &self.frame.registers[register.0 as usize - 1]
        }

        fn register_mut(&mut self, register: Register) -> &mut Mem<'static> {
            &mut self.frame.registers[register.0 as usize - 1]
        }

        fn cursor_slot(&mut self, cursor: CursorId) -> &mut Option<CursorSlot> {
            &mut self.frame.cursors[cursor.0 as usize]
        }
    }

    fn run(vm: &mut Fixture, op: &Instruction, host: &mut Host<'_>) -> DbResult<Flow> {
        super::run(
            &mut Execution {
                frame: FrameView {
                    program: &vm.frame.program,
                    pc: vm.frame.pc,
                    registers: &mut vm.frame.registers,
                    cursors: &mut vm.frame.cursors,
                    changes: &mut vm.frame.changes,
                },
                parents: &mut vm.parents,
                statement: &mut vm.statement,
                reset_schema_on_fault: &mut vm.reset_schema_on_fault,
            },
            op,
            host,
        )
    }

    impl SorterIndexSchemaHost for Host<'_> {
        fn with_index_source(
            &mut self,
            _: BtreeSource,
            _: &mut IndexSourceRun<'_>,
        ) -> DbResult<()> {
            panic!("unexpected transient index admission")
        }

        fn index_access(&mut self, source: BtreeSource) -> DbResult<IndexAccess<'_>> {
            let (tree, guard) = self.btree(source)?;
            Ok(IndexAccess {
                tree,
                guard,
                records: &NativeRecords,
            })
        }

        fn integrity_access(&mut self, db: DbId, max_errors: i32) -> DbResult<IntegrityAccess<'_>> {
            assert_eq!(db, DbId::MAIN);
            let (tree, guard) = self.tree.as_ref().expect("unexpected integrity access");
            Ok(IntegrityAccess {
                tree,
                guard,
                options: IntegrityOptions::new(max_errors, &self.interrupt),
            })
        }

        fn index_fallback(&self, _: IndexId) -> DbResult<IndexFallback> {
            let fallback = self.fallback.as_ref().expect("unexpected fallback lookup");
            Ok(IndexFallback {
                columns: fallback.columns,
                approximate: fallback.approximate,
            })
        }

        fn ddl_activity(&self) -> DdlActivity {
            self.ddl
        }

        fn other_writer(&self, _: DbId, _: u32) -> DbResult<bool> {
            panic!("unexpected writer lookup")
        }

        fn root_page_moved(&mut self, _: DbId, _: u32, _: u32) -> DbResult<()> {
            panic!("unexpected root relocation")
        }

        fn sql_exec(&mut self, sql: &[u8], options: SqlExecOptions) -> DbResult<()> {
            self.nested.push((sql.to_vec(), options));
            Ok(())
        }

        fn parse_schema(
            &mut self,
            db: DbId,
            filter: Option<&[u8]>,
            flags: u16,
            max_page: Option<u32>,
        ) -> DbResult<usize> {
            assert_eq!((db, filter, flags, max_page), (DbId::MAIN, None, 1, None));
            self.parse_error.take().map_or(Ok(0), Err)
        }

        fn reset_all_schemas_and_expire(&mut self) {
            self.resets += 1;
        }

        fn load_analysis(&mut self, _: DbId) -> DbResult<()> {
            panic!("unexpected analysis load")
        }

        fn unlink_schema_object(&mut self, _: DbId, _: SchemaObject, _: &[u8]) -> DbResult<()> {
            panic!("unexpected schema unlink")
        }

        fn statement_expired(&self) -> bool {
            false
        }

        fn writable_schema(&self) -> bool {
            false
        }

        fn fk_counters(&mut self) -> &mut DeferredForeignKeys {
            &mut self.fk
        }

        fn trigger_depth_limit(&self) -> usize {
            self.depth
        }

        fn length_limit(&self) -> usize {
            1024
        }

        fn result_encoding(&self) -> Encoding {
            Encoding::Utf8
        }
    }

    fn program(registers: u32, cursors: u32, width: u32, ops: &[Instruction]) -> ProgramBuilder {
        let mut builder = ProgramBuilder::new(ProgramLayout {
            registers,
            cursors,
            result_columns: width,
            ..ProgramLayout::default()
        });
        for op in ops {
            builder.emit(op.clone()).unwrap();
        }
        builder
    }

    fn vm(registers: u32, cursors: u32, width: u32, ops: &[Instruction]) -> Fixture {
        let program = program(registers, cursors, width, ops).finish().unwrap();
        Fixture::new(Arc::new(program))
    }

    fn p4(mut instruction: Instruction, value: P4) -> Instruction {
        instruction.p4 = value;
        instruction
    }

    fn set_int(vm: &mut Fixture, id: u32, value: i64) {
        vm.register_mut(Register(id)).set_int64(value);
    }

    fn get_int(vm: &Fixture, id: u32) -> i64 {
        vm.register(Register(id)).as_integer().unwrap()
    }

    fn blob(destination: &mut Mem<'_>, bytes: &[u8]) -> DbResult<()> {
        destination.set_str(
            Some(ByteSource::Owned(bytes.to_vec())),
            ByteLength::Exact(bytes.len()),
            None,
            false,
        )
    }

    #[test]
    fn limit_branches_preserve_negative_unlimited_and_saturate_at_minimum() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(3, 0, 0, &[Instruction::new(Halt, 0, 0, 0)]);
        for (limit, offset, expected) in [(5, -8, 5), (0, 9, -1), (i64::MAX, 1, -1)] {
            set_int(&mut vm, 1, limit);
            set_int(&mut vm, 3, offset);
            run(&mut vm, &Instruction::new(OffsetLimit, 1, 2, 3), &mut host).unwrap();
            assert_eq!(get_int(&vm, 2), expected);
        }
        for (code, before, p3, after, jump) in [
            (IfPos, 1, 3, -2, true),
            (IfPos, -1, 3, -1, false),
            (IfNotZero, -1, 0, -1, true),
            (IfNotZero, 2, 0, 1, true),
            (DecrJumpZero, i64::MIN, 0, i64::MIN, false),
            (DecrJumpZero, 1, 0, 0, true),
        ] {
            set_int(&mut vm, 1, before);
            let flow = run(&mut vm, &Instruction::new(code, 1, 4, p3), &mut host).unwrap();
            assert_eq!(matches!(flow, Flow::Jump(Pc(4))), jump);
            assert_eq!(get_int(&vm, 1), after);
        }
    }

    #[test]
    fn rowset_extracts_ordered_unique_rowids_and_uses_interrupt_tail_at_eof() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(3, 0, 0, &[Instruction::new(Halt, 0, 0, 0)]);
        for value in [8, i64::MIN, 8, 2] {
            set_int(&mut vm, 2, value);
            run(&mut vm, &Instruction::new(RowSetAdd, 1, 2, 0), &mut host).unwrap();
        }
        let read = Instruction::new(RowSetRead, 1, 7, 3);
        for value in [i64::MIN, 2, 8] {
            assert!(matches!(
                run(&mut vm, &read, &mut host).unwrap(),
                Flow::JumpWithInterrupt(Pc(1))
            ));
            assert_eq!(get_int(&vm, 3), value);
        }
        assert!(matches!(
            run(&mut vm, &read, &mut host).unwrap(),
            Flow::JumpWithInterrupt(Pc(7))
        ));
        assert!(vm.register(Register(1)).is_null());
        assert_eq!(get_int(&vm, 3), 8);
    }

    #[test]
    fn rowset_membership_only_checks_prior_batches() {
        let mut host = Host::default();
        let mut vm = vm(2, 0, 0, &[Instruction::new(Opcode::Halt, 0, 0, 0)]);
        let mut test = |value, batch| {
            set_int(&mut vm, 2, value);
            let op = p4(
                Instruction::new(Opcode::RowSetTest, 1, 6, 2),
                P4::Int32(batch),
            );
            matches!(run(&mut vm, &op, &mut host).unwrap(), Flow::Jump(Pc(6)))
        };
        assert!(!test(1, 0));
        assert!(test(1, 1));
        assert!(!test(2, 1));
        assert!(!test(2, 1));
        assert!(test(2, -1));
        assert!(!test(3, -1));
        assert!(!test(3, 2));
    }

    struct ByteKeys;

    struct NativeRecords;

    impl IndexRecords for NativeRecords {
        fn unpack(
            &self,
            key: &KeyInfo,
            record: &[u8],
            limit: usize,
            out: &mut Vec<Value>,
        ) -> DbResult<()> {
            crate::vdbeaux::part_02::record_unpack(key, record, out)?;
            out.truncate(limit);
            Ok(())
        }

        fn compare(&self, record: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
            crate::vdbeaux::part_02::record_compare(record, key, &mut |_, _, _, _| {
                panic!("unexpected named collation")
            })
        }

        fn equal_field(&self, _: &KeyInfo, _: usize, lhs: &Value, rhs: &Value) -> DbResult<bool> {
            Ok(lhs == rhs)
        }
    }

    fn storage() -> (BtreeLocks, Btree) {
        let mut locks = BtreeLocks::default();
        let tree = open(
            &mut locks,
            Arc::new(UnixVfs::default()),
            None,
            BTREE_MEMORY,
            OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        (locks, tree)
    }

    fn populate_table(
        tree: &mut Btree,
        guard: &BtreeGuard<'_>,
        root: u32,
        rowids: impl IntoIterator<Item = i64>,
    ) {
        let mut cursor = open_cursor_locked(tree, guard, root, BTREE_WRCSR, None).unwrap();
        for rowid in rowids {
            mutation::insert(
                tree,
                guard,
                &mut cursor,
                &BtreePayload::Table {
                    rowid,
                    data: &[2, 1, 42],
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
        close_cursor(tree, guard, cursor).unwrap();
    }

    fn index_slot(cursor: BtCursor, info: Arc<KeyInfo>) -> CursorSlot {
        CursorSlot {
            cursor: VmCursor::Btree {
                source: BtreeSource::Database(DbId::MAIN),
                cursor,
            },
            null_row: false,
            sequence: 0,
            execution: CursorExecution {
                key: Some(info),
                ..Default::default()
            },
        }
    }

    impl IndexRecords for ByteKeys {
        fn unpack(
            &self,
            _: &KeyInfo,
            record: &[u8],
            limit: usize,
            out: &mut Vec<Value>,
        ) -> DbResult<()> {
            out.extend(record.iter().take(limit).map(|&byte| {
                if byte == 255 {
                    Value::Null
                } else {
                    Value::Integer(i64::from(byte))
                }
            }));
            Ok(())
        }

        fn compare(&self, record: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
            for (&actual, expected) in record.iter().zip(key.fields) {
                let actual = (actual != 255).then_some(i64::from(actual));
                let expected = match expected {
                    Value::Integer(integer) => Some(*integer),
                    Value::Null => None,
                    _ => panic!("unexpected test key type"),
                };
                let order = actual.cmp(&expected);
                if order != Ordering::Equal {
                    return Ok(order);
                }
            }
            if record.len() < key.fields.len() {
                return Ok(Ordering::Less);
            }
            key.equality_seen = true;
            Ok(key.default_order)
        }

        fn equal_field(&self, _: &KeyInfo, _: usize, lhs: &Value, rhs: &Value) -> DbResult<bool> {
            Ok(lhs == rhs)
        }
    }

    #[derive(Default)]
    struct Sorter {
        rows: Vec<Vec<u8>>,
        position: usize,
    }

    impl SorterCursor for Sorter {
        fn write(&mut self, record: &Mem<'_>) -> DbResult<()> {
            self.rows
                .push(record.callback_value().borrowed_blob().unwrap().to_vec());
            Ok(())
        }

        fn rewind(&mut self) -> DbResult<bool> {
            self.rows.sort();
            self.position = 0;
            Ok(!self.rows.is_empty())
        }

        fn next(&mut self) -> DbResult<bool> {
            self.position += 1;
            Ok(self.position < self.rows.len())
        }

        fn row_key(&mut self, destination: &mut Mem<'_>) -> DbResult<()> {
            blob(destination, &self.rows[self.position])
        }

        fn reset(&mut self) {
            *self = Self::default();
        }

        fn close(self: Box<Self>) -> DbResult<()> {
            Ok(())
        }
    }

    impl IndexSorterCursor for Sorter {
        fn compare_prefix(&mut self, _: &Mem<'_>, _: NonZeroU16) -> DbResult<Ordering> {
            panic!("this sorter stub only streams rows")
        }
    }

    fn key() -> KeyInfo {
        KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 1,
            fields: Vec::new(),
        }
    }

    #[test]
    fn sorter_sort_streams_rows_and_invalidates_the_pseudo_cache() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(1, 2, 0, &[Instruction::new(Halt, 0, 0, 0)]);
        *vm.cursor_slot(CursorId(0)) = Some(CursorSlot {
            cursor: VmCursor::Sorter(Box::new(Sorter::default())),
            null_row: true,
            sequence: 0,
            execution: CursorExecution {
                key: Some(Arc::new(key())),
                cache_generation: Some(7),
                ..CursorExecution::default()
            },
        });
        *vm.cursor_slot(CursorId(1)) = Some(CursorSlot {
            cursor: VmCursor::Pseudo {
                record: Some(Register(1)),
                columns: 1,
            },
            null_row: true,
            sequence: 0,
            execution: CursorExecution {
                cache_generation: Some(7),
                ..CursorExecution::default()
            },
        });
        let sort = Instruction::new(SorterSort, 0, 4, 0);
        assert!(matches!(
            run(&mut vm, &sort, &mut host).unwrap(),
            Flow::Jump(Pc(4))
        ));
        assert_eq!(
            vm.cursor_slot(CursorId(0))
                .as_ref()
                .unwrap()
                .execution
                .cache_generation,
            None
        );

        for bytes in [b"b", b"a"] {
            blob(vm.register_mut(Register(1)), bytes).unwrap();
            run(&mut vm, &Instruction::new(SorterInsert, 0, 1, 0), &mut host).unwrap();
        }
        assert!(matches!(
            run(&mut vm, &sort, &mut host).unwrap(),
            Flow::Next
        ));
        let data = Instruction::new(SorterData, 0, 1, 1);
        run(&mut vm, &data, &mut host).unwrap();
        assert_eq!(
            vm.register(Register(1)).callback_value().borrowed_blob(),
            Some(b"a".as_slice())
        );
        assert_eq!(
            vm.cursor_slot(CursorId(1))
                .as_ref()
                .unwrap()
                .execution
                .cache_generation,
            None
        );
        vm.frame.pc = Pc(3);
        let next = Instruction::new(SorterNext, 0, 1, 0);
        assert!(matches!(
            run(&mut vm, &next, &mut host).unwrap(),
            Flow::JumpWithInterrupt(Pc(1))
        ));
        run(&mut vm, &data, &mut host).unwrap();
        assert_eq!(
            vm.register(Register(1)).callback_value().borrowed_blob(),
            Some(b"b".as_slice())
        );
        assert!(matches!(
            run(&mut vm, &next, &mut host).unwrap(),
            Flow::JumpWithInterrupt(Pc(4))
        ));
        assert!(vm.cursor_slot(CursorId(0)).as_ref().unwrap().null_row);
        assert_eq!(vm.statement.counters[SORT_COUNT], 2);
    }

    #[test]
    fn packed_keys_keep_rowid_sign_and_prefix_boundaries() {
        use Opcode::*;
        assert_eq!(
            index_rowid(&[3, 0, 5, 255, 255, 255, 255, 255, 254]).unwrap(),
            -2
        );
        assert_eq!(index_rowid(&[3, 0, 9]).unwrap(), 1);
        for bad in [b"\x02\x09".as_slice(), b"\x03\x00\x07", b"\x03\x00\x06\xff"] {
            assert_eq!(index_rowid(bad).unwrap_err().code, ResultCode::CORRUPT);
        }
        let info = key();
        for (opcode, take) in [(IdxLE, true), (IdxGE, true), (IdxLT, false), (IdxGT, false)] {
            assert_eq!(
                index_bound(opcode, &ByteKeys, &info, &[5, 123], &[Value::Integer(5)]).unwrap(),
                take
            );
        }
        assert!(index_bound(IdxGT, &ByteKeys, &info, &[6, 123], &[Value::Integer(5)]).unwrap());
        assert!(index_bound(IdxLT, &ByteKeys, &info, &[4, 123], &[Value::Integer(5)]).unwrap());
    }

    #[test]
    fn recovery_skips_mismatched_neighbor_before_decoding_its_truncated_rowid() {
        let info = KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 1,
            fields: (0..2)
                .map(|_| core::sqliteint::KeyField {
                    collation: core::sqliteint::KeyCollation::IntrinsicBinary,
                    sort: Default::default(),
                })
                .collect(),
        };
        let values = [Value::Integer(1), Value::Real(1.0)];
        let key = unpacked(&info, &values, Ordering::Equal);
        let equal = |i, actual: crate::vdbeaux::part_02::Field<'_>, expected: &Value| {
            ByteKeys.equal_field(&info, i, &actual.to_value()?, expected)
        };
        assert!(!matching_index_fields(&[3, 8, 7], 2, &key, true, equal).unwrap());
        for (ulps, matched) in [(2, true), (3, false)] {
            let mut record = vec![3, 9, 7];
            record.extend_from_slice(&(1.0f64.to_bits() + ulps).to_be_bytes());
            assert_eq!(
                matching_index_fields(&record, 2, &key, true, equal).unwrap(),
                matched
            );
        }
    }

    #[test]
    fn live_index_recovery_observes_position_delete_and_missing_entry_behavior() {
        use Opcode::*;
        let (locks, mut tree) = storage();
        let guard = tree.enter(&locks).unwrap();
        begin_transaction(
            &mut tree,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        let root = mutation::create_table(&tree, &guard, BTREE_BLOBKEY).unwrap();
        let table = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        populate_table(&mut tree, &guard, table, [1, 10, 20]);
        let mut table_cursor = open_cursor_locked(&tree, &guard, table, 0, None).unwrap();
        assert_eq!(
            table_cursor.seek_table(&tree, &guard, 1, false).unwrap(),
            Ordering::Equal
        );
        let info = Arc::new(KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 2,
            fields: (0..3)
                .map(|_| core::sqliteint::KeyField {
                    collation: core::sqliteint::KeyCollation::IntrinsicBinary,
                    sort: Default::default(),
                })
                .collect(),
        });
        let mut cursor =
            open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, Some(info.clone())).unwrap();
        for (first, expr, rowid) in [(0, 0.0_f64, 1), (1, 1.0_f64, 10), (1, 2.0_f64, 20)] {
            let mut bytes = vec![4, if first == 0 { 8 } else { 9 }, 7, 1];
            if first != 0 {
                bytes.extend_from_slice(&expr.to_be_bytes());
                bytes.push(rowid);
            }
            with_index_ops(&NativeRecords, |ops| {
                mutation::insert(
                    &mut tree,
                    &guard,
                    &mut cursor,
                    &BtreePayload::Index {
                        encoded_key: &bytes,
                        unpacked_key: &[
                            Value::Integer(first),
                            Value::Real(expr),
                            Value::Integer(i64::from(rowid)),
                        ],
                    },
                    InsertHint {
                        flags: 0,
                        seek: Ordering::Equal,
                    },
                    Some(ops),
                )
            })
            .unwrap();
        }
        cursor.last(&tree, &guard).unwrap();
        let mut host = Host {
            tree: Some((&mut tree, &guard)),
            fallback: Some(IndexFallback {
                columns: 3,
                approximate: 2,
            }),
            ..Default::default()
        };
        let mut vm = vm(3, 2, 0, &[Instruction::new(Halt, 0, 0, 0)]);
        *vm.cursor_slot(CursorId(0)) = Some(index_slot(cursor, info));
        *vm.cursor_slot(CursorId(1)) = Some(CursorSlot {
            cursor: VmCursor::Btree {
                source: BtreeSource::Database(DbId::MAIN),
                cursor: table_cursor,
            },
            null_row: false,
            sequence: 0,
            execution: CursorExecution::default(),
        });
        set_int(&mut vm, 1, 1);
        vm.register_mut(Register(2))
            .set_double(f64::from_bits(1.0_f64.to_bits() + 1));
        set_int(&mut vm, 3, 10);
        let mut find = Instruction::new(IFindKey, 0, 0, 1);
        find.p4 = P4::Index(IndexId(0));
        assert!(matches!(
            run(&mut vm, &find, &mut host).unwrap(),
            Flow::Next
        ));
        let (_, cursor) =
            btree_cursor(&mut vm.cursor_slot(CursorId(0)).as_mut().unwrap().cursor).unwrap();
        assert_eq!(
            index_rowid(&read_index_key(host.tree.as_ref().unwrap().0, &guard, cursor).unwrap())
                .unwrap(),
            10
        );
        let mut delete = Instruction::new(IdxDelete, 0, 1, 0);
        delete.p4 = find.p4.clone();
        delete.p5 = 3;
        assert!(matches!(
            run(&mut vm, &delete, &mut host).unwrap(),
            Flow::Next
        ));
        assert!(matches!(
            run(&mut vm, &find, &mut host).unwrap(),
            Flow::Jump(Pc(0))
        ));
        assert!(
            matches!(run(&mut vm, &delete, &mut host), Err(error) if error.code == CORRUPT_INDEX)
        );

        assert!(matches!(
            run(&mut vm, &Instruction::new(Last, 0, 0, 0), &mut host).unwrap(),
            Flow::Next
        ));
        let defer = Instruction::new(DeferredSeek, 0, 0, 1);
        let finish = Instruction::new(FinishSeek, 1, 0, 0);
        assert!(matches!(
            run(&mut vm, &defer, &mut host).unwrap(),
            Flow::Next
        ));
        let slot = vm.cursor_slot(CursorId(1)).as_mut().unwrap();
        assert_eq!(
            slot.execution.deferred.as_ref().map(|seek| seek.rowid),
            Some(20)
        );
        assert!(matches!(
            run(&mut vm, &finish, &mut host).unwrap(),
            Flow::Next
        ));
        let slot = vm.cursor_slot(CursorId(1)).as_mut().unwrap();
        assert!(slot.execution.deferred.is_none());
        let (source, cursor) = btree_cursor(&mut slot.cursor).unwrap();
        let (tree, guard) = host.btree(source).unwrap();
        assert_eq!(cursor.integer_key(tree, guard).unwrap(), 20);

        run(&mut vm, &defer, &mut host).unwrap();
        let (tree, guard) = host.btree(source).unwrap();
        trip_all_cursors(tree, guard, ResultCode::IOERR, false).unwrap();
        let failure = DbError::new(ResultCode::IOERR, "B-tree cursor invalidated");
        assert!(matches!(run(&mut vm, &finish, &mut host), Err(error) if error == failure));
        let slot = vm.cursor_slot(CursorId(1)).as_mut().unwrap();
        assert_eq!(
            slot.execution.deferred.as_ref().map(|seek| seek.rowid),
            Some(20)
        );
    }

    #[test]
    fn integrity_opcode_checks_partial_roots_budget_counts_and_storage_failure() {
        let (locks, mut tree) = storage();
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
        let second_root = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let orphan = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let other_orphan = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        populate_table(&mut tree, &guard, root, [7]);
        populate_table(&mut tree, &guard, second_root, [11, 13, 17]);
        let mut host = Host {
            tree: Some((&mut tree, &guard)),
            ..Default::default()
        };
        let mut vm = vm(5, 0, 0, &[Instruction::new(Opcode::Halt, 0, 0, 0)]);
        let mut check = Instruction::new(Opcode::IntegrityCk, 1, 3, 3);
        set_int(&mut vm, 1, 5);
        check.p4 = P4::IntArray(Arc::from([3, 0, root, second_root]));
        run(&mut vm, &check, &mut host).unwrap();
        assert_eq!(
            [get_int(&vm, 3), get_int(&vm, 4), get_int(&vm, 5)],
            [0, 1, 3]
        );
        assert!(vm.register(Register(2)).is_null());
        assert_eq!(get_int(&vm, 1), 5);
        check.p4 = P4::IntArray(Arc::from([3, 1, root, second_root]));
        run(&mut vm, &check, &mut host).unwrap();
        assert_eq!(
            vm.register(Register(2)).cached_text().unwrap().0,
            format!("Page {orphan}: never used\nPage {other_orphan}: never used").as_bytes()
        );
        assert_eq!(get_int(&vm, 1), 4);
        host.interrupt.store(true);
        let failure = DbError::new(ResultCode::INTERRUPT, "B-tree integrity check interrupted");
        assert!(matches!(run(&mut vm, &check, &mut host), Err(error) if error == failure));
    }

    #[test]
    fn statement_halt_destroys_trigger_results_in_deferred_register_order() {
        use crate::{Step, VmState};
        use core::sqliteint::{FuncDef, FuncDestructor, FunctionImplementation};
        use std::sync::Mutex;
        use Opcode::*;

        for (a, b, expected) in [(1, 2, ['B', 'N', 'A']), (2, 1, ['A', 'B', 'N'])] {
            let events = Arc::new(Mutex::new(Vec::new()));
            let result = |name, register| {
                let events = Arc::clone(&events);
                p4(
                    Instruction::new(Function, 0, 0, register),
                    P4::FunctionCall {
                        argc: 0,
                        function: Arc::new(FuncDef {
                            implementation: FunctionImplementation::Scalar(Arc::new(
                                move |ctx, _| {
                                    let events = Arc::clone(&events);
                                    ctx.set_result_pointer(
                                        Box::new(name),
                                        b"trigger result",
                                        Some(FuncDestructor::new(move || {
                                            events.lock().unwrap().push(name);
                                        })),
                                    );
                                },
                            )),
                            ..FuncDef::disabled(
                                Arc::from(&b"trigger_result"[..]),
                                0,
                                Encoding::Utf8,
                            )
                        }),
                    },
                )
            };
            let halt = Instruction::new(Halt, 0, 0, 0);
            let mut root = program(3, 0, 1, &[]);
            let mut add = |ops: &[Instruction]| {
                root.add_subprogram(SubProgram {
                    program: Arc::new(program(2, 0, 0, ops).finish_subprogram().unwrap()),
                    trigger: None,
                })
                .unwrap()
            };
            let nested = add(&[result('N', 1), halt.clone()]);
            let first = add(&[result('A', 1), halt.clone()]);
            let second = add(&[
                p4(Instruction::new(Program, 0, 0, 1), P4::SubProgram(nested)),
                result('B', 2),
                halt.clone(),
            ]);
            for op in [
                p4(Instruction::new(Program, 0, 0, a), P4::SubProgram(first)),
                p4(Instruction::new(Program, 0, 0, b), P4::SubProgram(second)),
                Instruction::new(ResultRow, 3, 1, 0),
                halt,
            ] {
                root.emit(op).unwrap();
            }
            let mut host = Host {
                depth: 2,
                ..Default::default()
            };
            let mut vm = VmState::new(Arc::new(root.finish().unwrap()), &host).unwrap();
            let _row = vm.step(&mut host).unwrap();
            assert!(matches!(_row, Step::Row(_)));
            assert!(events.lock().unwrap().is_empty());
            assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
            assert_eq!(*events.lock().unwrap(), expected);
        }
    }

    #[test]
    fn null_row_opens_a_placeholder_and_replaces_a_pseudo_record() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(1, 2, 0, &[Instruction::new(Halt, 0, 0, 0)]);
        run(&mut vm, &Instruction::new(NullRow, 0, 0, 0), &mut host).unwrap();
        let slot = vm.cursor_slot(CursorId(0)).as_ref().unwrap();
        assert!(slot.null_row && matches!(slot.cursor, VmCursor::Pseudo { record: None, .. }));
        let idx_rowid = Instruction::new(IdxRowid, 0, 1, 0);
        set_int(&mut vm, 1, 7);
        run(&mut vm, &idx_rowid, &mut host).unwrap();
        assert!(vm.register(Register(1)).is_null());

        *vm.cursor_slot(CursorId(1)) = Some(CursorSlot {
            cursor: VmCursor::Pseudo {
                record: Some(Register(1)),
                columns: 1,
            },
            null_row: false,
            sequence: 0,
            execution: CursorExecution {
                cache_generation: Some(9),
                ..CursorExecution::default()
            },
        });
        run(&mut vm, &Instruction::new(NullRow, 1, 1, 0), &mut host).unwrap();
        let slot = vm.cursor_slot(CursorId(1)).as_ref().unwrap();
        assert!(slot.null_row);
        assert_eq!(slot.execution.cache_generation, None);
        assert_eq!(
            vm.register(Register(1)).callback_value().borrowed_blob(),
            Some([2, 0].as_slice())
        );
    }

    #[test]
    fn virtual_rowid_preserves_callback_errors_and_skips_null_rows() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(1, 1, 0, &[Instruction::new(Halt, 0, 0, 0)]);
        *vm.cursor_slot(CursorId(0)) = Some(CursorSlot {
            cursor: VmCursor::Virtual {
                table: VirtualTableId(3),
                cursor: VirtualCursorId(4),
            },
            null_row: false,
            sequence: 0,
            execution: CursorExecution::default(),
        });
        let rowid = Instruction::new(Rowid, 0, 1, 0);
        host.virtual_rowid = Some(Ok(i64::MIN));
        run(&mut vm, &rowid, &mut host).unwrap();
        assert_eq!(get_int(&vm, 1), i64::MIN);

        let original = DbError::new(ResultCode::IOERR_NOMEM, "xRowid error");
        host.virtual_rowid = Some(Err(original.clone()));
        let Err(error) = run(&mut vm, &rowid, &mut host) else {
            panic!("expected xRowid failure");
        };
        assert_eq!(error, original);
        assert_eq!(get_int(&vm, 1), 0);

        run(&mut vm, &Instruction::new(NullRow, 0, 0, 0), &mut host).unwrap();
        run(&mut vm, &rowid, &mut host).unwrap();
        assert!(vm.register(Register(1)).is_null());
    }

    #[test]
    fn trigger_suppresses_recursion_by_identity_and_addresses_its_caller_and_root() {
        use Opcode::*;
        let mut host = Host {
            depth: 1,
            ..Host::default()
        };
        let make_call = |id, cache, ignore| {
            let mut op = p4(
                Instruction::new(Program, 1, ignore, cache),
                P4::SubProgram(SubProgramId(id)),
            );
            op.p5 = 1;
            op
        };
        let child = Arc::new(
            program(2, 0, 0, &[Instruction::new(Halt, 0, 0, 0)])
                .finish()
                .unwrap(),
        );
        let call = make_call(0, 3, 1);
        let mut root = program(4, 0, 0, &[call.clone(), Instruction::new(Halt, 0, 0, 0)]);
        root.add_subprogram(SubProgram {
            program: Arc::clone(&child),
            trigger: Some(TriggerId(5)),
        })
        .unwrap();
        root.add_subprogram(SubProgram {
            program: Arc::new(
                program(2, 0, 0, &[Instruction::new(Halt, 0, 0, 0)])
                    .finish()
                    .unwrap(),
            ),
            trigger: Some(TriggerId(5)),
        })
        .unwrap();
        let mut vm = Fixture::new(Arc::new(root.finish().unwrap()));
        set_int(&mut vm, 2, 91);

        host.depth = 0;
        let Err(error) = run(&mut vm, &call, &mut host) else {
            panic!("expected trigger depth error")
        };
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"triggers nested too deep");

        host.depth = 1;
        let Flow::EnterFrame { program, ignore } = run(&mut vm, &call, &mut host).unwrap() else {
            panic!("expected to enter the trigger")
        };
        assert!(Arc::ptr_eq(&program, &child));
        assert_eq!(ignore, Some(Pc(1)));
        vm.parents
            .push(std::mem::replace(&mut vm.frame, TestFrame::new(program)));
        assert!(matches!(
            run(&mut vm, &make_call(1, 2, 0), &mut host).unwrap(),
            Flow::Next
        ));

        let param = Instruction::new(Param, 1, 1, 0);
        run(&mut vm, &param, &mut host).unwrap();
        assert_eq!(get_int(&vm, 1), 91);
        run(&mut vm, &Instruction::new(MemMax, 4, 1, 0), &mut host).unwrap();
        assert_eq!(vm.parents[0].registers[3].as_integer(), Some(91));
    }

    #[test]
    fn trigger_cache_reuses_only_the_frame_for_the_current_call_site() {
        let mut cache = TriggerFrames::default();
        assert_eq!(cache.take_child(Register(2), Pc(1), || Ok(41)).unwrap(), 41);
        cache.recycle_child(Pc(1), 41);
        assert_eq!(
            cache
                .take_child(Register(2), Pc(1), || panic!("allocated a cached frame"))
                .unwrap(),
            41
        );
        cache.recycle_child(Pc(1), 41);
        assert_eq!(cache.take_child(Register(2), Pc(9), || Ok(73)).unwrap(), 73);
        cache.recycle_child(Pc(9), 73);
        cache.clear();
        assert_eq!(cache.take_child(Register(2), Pc(9), || Ok(79)).unwrap(), 79);
    }

    #[test]
    fn deferred_immediate_fk_blocks_both_counter_tests() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(1, 0, 0, &[Instruction::new(Halt, 0, 0, 0)]);
        let add = Instruction::new(FkCounter, 0, 1, 0);
        let test = |vm: &mut Fixture, host: &mut Host, deferred| {
            matches!(
                run(vm, &Instruction::new(FkIfZero, deferred, 8, 0), host).unwrap(),
                Flow::Jump(Pc(8))
            )
        };
        run(&mut vm, &add, &mut host).unwrap();
        assert!(!test(&mut vm, &mut host, 0));
        assert!(test(&mut vm, &mut host, 1));
        run(&mut vm, &Instruction::new(FkCounter, 0, -1, 0), &mut host).unwrap();
        host.fk.defer_immediate = true;
        run(&mut vm, &add, &mut host).unwrap();
        assert!(!test(&mut vm, &mut host, 0));
        assert!(!test(&mut vm, &mut host, 1));
    }

    #[test]
    fn vm_fk_check_observes_immediate_counter_across_a_row_yield() {
        use crate::{Step, VmState};
        use Opcode::*;

        let program = program(
            1,
            0,
            1,
            &[
                Instruction::new(FkCounter, 0, 1, 0),
                Instruction::new(Integer, 42, 1, 0),
                Instruction::new(ResultRow, 1, 1, 0),
                Instruction::new(FkCheck, 0, 0, 0),
            ],
        )
        .finish()
        .unwrap();
        let mut host = Host::default();
        let mut vm = VmState::new(Arc::new(program), &host).unwrap();
        let yield_row = |vm: &mut VmState, host: &mut Host| {
            let Step::Row(row) = vm.step(host).unwrap() else {
                panic!("expected a row before the FK check");
            };
            assert_eq!(row[0].as_integer(), Some(42));
        };
        yield_row(&mut vm, &mut host);
        let Err(error) = vm.step(&mut host) else {
            panic!("expected an immediate FK violation");
        };
        assert_eq!(error.code, ResultCode(787));
        assert_eq!(host.fk.deferred_immediate, 0);

        assert_eq!(vm.reset(&mut host), Err(error));
        host.fk.defer_immediate = true;
        yield_row(&mut vm, &mut host);
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
        assert_eq!(host.fk.deferred_immediate, 1);
    }

    #[test]
    fn schema_distinguishes_prepare_from_reader_locks_and_expires_on_parse_error() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(1, 0, 0, &[Instruction::new(Halt, 0, 0, 0)]);
        let mut parse = Instruction::new(ParseSchema, 0, 0, 0);
        parse.p5 = 1;
        host.ddl.preparing = true;
        let Err(error) = run(&mut vm, &parse, &mut host) else {
            panic!("expected schema busy")
        };
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(host.resets, 0);
        host.ddl.preparing = false;
        host.ddl.readers = 2;
        let Err(error) = run(&mut vm, &Instruction::new(DbLock, 0, 0, 0), &mut host) else {
            panic!("expected reader lock")
        };
        assert_eq!(error.code, ResultCode::LOCKED);
        let original = DbError::new(ResultCode::IOERR_NOMEM, "schema I/O error");
        host.parse_error = Some(original.clone());
        let Err(error) = run(&mut vm, &parse, &mut host) else {
            panic!("expected schema I/O error")
        };
        assert_eq!(error, original);
        assert_eq!(host.resets, 1);

        let sql = p4(
            Instruction::new(SqlExec, 3, 15, 0),
            P4::Bytes(Arc::from(b"SELECT 1".as_slice())),
        );
        run(&mut vm, &sql, &mut host).unwrap();
        assert_eq!(
            host.nested,
            [(
                b"SELECT 1".to_vec(),
                SqlExecOptions {
                    suppress_authorizer_and_trace: true,
                    analysis_limit: Some(15),
                }
            )]
        );
    }
}
