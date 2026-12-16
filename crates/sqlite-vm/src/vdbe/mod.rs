//! Execution spine for the five contiguous opcode families in `src/vdbe.c`.
//!
//! Entry (905-1110) and the common epilogue (9576-9740) belong here.
//! Family handlers execute just one decoded instruction; case-local tails
//! stay in the family, and cross-family control transfers go through `Flow`.

mod cursors;
mod host;
#[cfg(test)]
mod tests;

pub use crate::exec::transaction_cursor::*;
pub use crate::vdbeint::{IndexSorterCursor, SorterHost};
pub use cursors::{CachedColumn, ColumnCache, CursorExecution, CursorSlot, DeferredSeek};
pub use host::{
    BtreeSource, FinalizationRun, FunctionServices, HaltContext, HaltOutcome, LockedRun,
    NonterminalError, ProgressHook, SorterCursor, SqlExpander, Trace, TransactionCursorHost,
    TransactionCursorRun, TriggerCounters, VirtualCursorId, VirtualInRun, VirtualTransaction,
    VmCursor, VmFinalizationHost, VmHost, VmSite,
};

use std::{cmp::Ordering, mem, num::NonZeroU32, ops::Range, sync::Arc};

use core::sqliteint::{
    ArgumentAuxDataStore, ConflictAction, DbError, DbId, DbResult, ResultCode,
    StatementAuxDataStore, SubProgramId,
};
use core::util::VList;
use storage::btree::BtCursor;

use crate::exec::exit::{abort_execution_with, AbortEffects, AbortError, Progress};
use crate::exec::helpers::FrameOverflowCaches;
use crate::exec::sorter_index_schema::{
    self, Execution, ParentFrameView, ParentFrames, StatementExecution,
};
use crate::exec::{aggregate_vtab_misc, control, dispatch, registers, transaction_cursor};
use crate::program::{invalid, row_range};
use crate::{CursorId, Instruction, Mem, Opcode, Pc, Program, Register};

use host::with_ordered_btree_locks;

const SUPPRESS_RESTART_TRACE: u8 = 254;

/// Statement status selectors, numbered as in `SQLITE_STMTSTATUS_*`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum VmCounter {
    FullScanStep = 1,
    Sort = 2,
    AutoIndex = 3,
    VmStep = 4,
    Reprepare = 5,
    Run = 6,
    FilterMiss = 7,
    FilterHit = 8,
    MemUsed = 99,
}

/// Handler transitions, not API result codes. A successful trigger halt
/// returns to the calling frame; it never finishes the statement.
pub enum Flow {
    Next,
    Jump(Pc),
    JumpWithInterrupt(Pc),
    Row {
        first: Register,
        width: u32,
    },
    /// Yield BUSY and resume at this opcode.
    Retry {
        error: DbError,
        action: ConflictAction,
    },
    /// Return an error without halting or updating the step entry point.
    ReturnError {
        error: DbError,
        action: ConflictAction,
    },
    EnterFrame {
        program: Arc<Program>,
        ignore: Option<Pc>,
    },
    ReturnFrame {
        ignore: bool,
    },
    Halt {
        error: Option<DbError>,
        action: ConflictAction,
    },
    HaltForSavepointRelease,
    HaltWithoutMessage {
        code: ResultCode,
        action: ConflictAction,
    },
    Abort(DbError),
    AbortWithAction {
        error: AbortError,
        action: ConflictAction,
    },
}

pub enum Step<'a> {
    Row(&'a mut [Mem<'static>]),
    Busy(DbError),
    Reprepare(DbError),
    Done,
}

enum Exit {
    Row(Range<usize>),
    Busy(DbError),
    SuspendedError(AbortError),
    Failure(AbortError, ResultCode),
    Done,
}

pub(crate) struct ExecutionError {
    pub detail: DbError,
    pub code: ResultCode,
}

enum Status {
    Ready,
    Running,
    Yielded {
        range: Range<usize>,
        column_oom: bool,
        blob: Option<BlobRow>,
    },
    Suspended(Suspension),
    CleaningUp {
        error: AbortError,
        action: ConflictAction,
    },
    Halted(Option<AbortError>),
}

struct Suspension {
    error: DbError,
    action: ConflictAction,
    resume: Pc,
}

struct BlobRow {
    seek_pc: Pc,
    cursor: CursorId,
    io_error: Option<DbError>,
}

fn blob_misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

struct ParentFrame {
    frame: Frame,
    ignore: Option<Pc>,
    counters: TriggerCounters,
}

impl ParentFrames for Vec<ParentFrame> {
    fn depth(&self) -> usize {
        self.len()
    }

    fn frame(&self, index: usize) -> Option<ParentFrameView<'_>> {
        let frame = &self.get(index)?.frame;
        Some(ParentFrameView {
            program: &frame.program,
            call: frame.opcode_at(frame.pc)?,
            registers: &frame.registers,
        })
    }

    fn root_registers_mut(&mut self) -> Option<&mut [Mem<'static>]> {
        self.first_mut()
            .map(|parent| parent.frame.registers.as_mut_slice())
    }
}

struct Frame {
    program: Arc<Program>,
    pc: Pc,
    registers: Vec<Mem<'static>>,
    cursors: Vec<Option<CursorSlot>>,
    uninstalled_virtual_cursor: Option<VirtualCursorId>,
    overflow: FrameOverflowCaches,
    rewrites: Vec<(Pc, Instruction)>,
    children: Vec<(Pc, Frame)>,
    changes: i64,
    aux_data: FrameAuxData,
}

#[derive(Default)]
struct FrameAuxData {
    statement: StatementAuxDataStore,
    arguments: Vec<(Pc, ArgumentAuxDataStore)>,
}

impl FrameAuxData {
    fn clear(&mut self) {
        self.statement.clear();
        self.arguments.clear();
    }
}

/// The active frame lent to an opcode handler for one instruction.
pub struct FrameView<'a> {
    pub program: &'a Program,
    pub pc: Pc,
    pub registers: &'a mut [Mem<'static>],
    pub cursors: &'a mut [Option<CursorSlot>],
    pub changes: &'a mut i64,
}

impl FrameView<'_> {
    pub(crate) fn cursor_slot(&mut self, cursor: CursorId) -> DbResult<&mut Option<CursorSlot>> {
        cursor_slot(self.cursors, cursor)
    }
}

impl CursorSlot {
    pub(crate) fn close(
        slot: &mut Option<Self>,
        host: &mut dyn VmHost,
    ) -> DbResult<Vec<CachedColumn>> {
        Self::close_with(slot, host, close_virtual)
    }

    fn close_with<H: VmHost + ?Sized>(
        slot: &mut Option<Self>,
        host: &mut H,
        close_virtual: impl FnOnce(&mut H, VirtualCursorId) -> DbResult<()>,
    ) -> DbResult<Vec<CachedColumn>> {
        if let Some(VmCursor::Virtual { cursor, .. }) = slot.as_ref().map(|slot| &slot.cursor) {
            close_virtual(host, *cursor)?;
        }
        let Some(old) = slot.take() else {
            return Ok(Vec::new());
        };
        match old.cursor {
            // These operations consume the cursor even on teardown failure.
            VmCursor::Btree { source, cursor } => {
                let _ = host.close_btree_cursor(source, cursor);
            }
            VmCursor::Sorter(sorter) => {
                let _ = sorter.close();
            }
            VmCursor::Virtual { .. } | VmCursor::Pseudo { .. } => {}
        }
        Ok(old.execution.column_cache.columns)
    }
}

pub(crate) fn close_virtual(
    host: &mut (impl VmHost + ?Sized),
    id: VirtualCursorId,
) -> DbResult<()> {
    host.close_virtual_cursor_with_status(id).map(drop)
}

impl Frame {
    fn new(program: Arc<Program>, host: &dyn VmHost) -> DbResult<Self> {
        let layout = program.layout();
        Ok(Self {
            program,
            pc: Pc(0),
            registers: slots(layout.registers, || host.make_cell())?,
            cursors: slots(layout.cursors, || None)?,
            uninstalled_virtual_cursor: None,
            overflow: FrameOverflowCaches::default(),
            rewrites: Vec::new(),
            children: Vec::new(),
            changes: 0,
            aux_data: FrameAuxData::default(),
        })
    }

    fn opcode_at(&self, pc: Pc) -> Option<&Instruction> {
        effective_instruction(&self.program, &self.rewrites, pc)
    }

    fn view(&mut self) -> FrameView<'_> {
        self.column_view().0
    }

    fn column_view(&mut self) -> (FrameView<'_>, &mut FrameOverflowCaches) {
        (
            FrameView {
                program: &self.program,
                pc: self.pc,
                registers: &mut self.registers,
                cursors: &mut self.cursors,
                changes: &mut self.changes,
            },
            &mut self.overflow,
        )
    }

    fn rewrite(&mut self, pc: Pc, op: Instruction) -> DbResult<()> {
        match self.rewrites.binary_search_by_key(&pc, |entry| entry.0) {
            Ok(index) => self.rewrites[index].1 = op,
            Err(index) => {
                self.rewrites.try_reserve(1)?;
                self.rewrites.insert(index, (pc, op));
            }
        }
        Ok(())
    }

    fn close_cursors<H: VmHost + ?Sized>(
        &mut self,
        host: &mut H,
        close_virtual: impl Fn(&mut H, VirtualCursorId) -> DbResult<()>,
    ) -> DbResult<()> {
        if let Some(id) = self.uninstalled_virtual_cursor {
            close_virtual(host, id)?;
            self.uninstalled_virtual_cursor = None;
        }
        for slot in &mut self.cursors {
            CursorSlot::close_with(slot, host, &close_virtual)?;
        }
        self.overflow.clear();
        Ok(())
    }

    fn has_cursors(&self) -> bool {
        self.uninstalled_virtual_cursor.is_some() || self.cursors.iter().any(Option::is_some)
    }

    fn release_registers(&mut self, host: &mut (impl VmHost + ?Sized)) -> DbResult<()> {
        for register in &mut self.registers {
            let scoped = register.has_scoped_aggregate_finalizer();
            let mut release = || {
                register.release();
                register.set_null();
                Ok(())
            };
            if scoped {
                host.invoke_scoped_function(&mut release)?;
            } else {
                release()?;
            }
        }
        // Releasing OP_Program's P3 registers queues frames in ascending
        // register order. The newest queued frame (including any nested
        // frames it queues) is deleted before the remaining siblings.
        self.children.sort_unstable_by_key(|(pc, _)| {
            let owner = self
                .program
                .instruction(*pc)
                .filter(|op| op.opcode == Opcode::Program)
                .and_then(|op| op.p3.as_register().ok());
            (owner, *pc)
        });
        while let Some((_, child)) = self.children.last_mut() {
            child.release_registers(host)?;
            child.aux_data.clear();
            self.children.pop();
        }
        Ok(())
    }

    fn buffer_bytes(&self) -> usize {
        self.registers.capacity() * mem::size_of::<Mem<'static>>()
            + self.cursors.capacity() * mem::size_of::<Option<CursorSlot>>()
            + self.rewrites.capacity() * mem::size_of::<(Pc, Instruction)>()
            + self.overflow.buffer_bytes()
    }
}

fn effective_instruction<'a>(
    program: &'a Program,
    rewrites: &'a [(Pc, Instruction)],
    pc: Pc,
) -> Option<&'a Instruction> {
    match rewrites.binary_search_by_key(&pc, |entry| entry.0) {
        Ok(index) => Some(&rewrites[index].1),
        Err(_) => program.instruction(pc),
    }
}

pub(crate) fn register_index(register: Register, count: usize) -> DbResult<usize> {
    register
        .0
        .checked_sub(1)
        .map(|index| index as usize)
        .filter(|&index| index < count)
        .ok_or_else(|| invalid("register is outside the active frame"))
}

fn cursor_slot(
    cursors: &mut [Option<CursorSlot>],
    id: CursorId,
) -> DbResult<&mut Option<CursorSlot>> {
    cursors
        .get_mut(id.0 as usize)
        .ok_or_else(|| invalid("cursor is outside the active frame"))
}

fn slots<T>(count: u32, mut initialize: impl FnMut() -> T) -> DbResult<Vec<T>> {
    let mut items = Vec::new();
    items.try_reserve_exact(count as usize)?;
    items.resize_with(count as usize, &mut initialize);
    Ok(items)
}

/// An executing VM must be halted before dropping it. The statement API
/// provides consuming finalization when normal reset cannot finish cleanup.
pub struct VmState {
    frame: Frame,
    parents: Vec<ParentFrame>,
    bindings: Vec<Mem<'static>>,
    variable_names: VList,
    saved_sql: Option<Arc<[u8]>>,
    status: Status,
    statement_time: Option<i64>,
    comparison: Option<Ordering>,
    cache_generation: u32,
    statement: StatementExecution,
    min_write_file_format: u8,
    statement_journal: Option<NonZeroU32>,
    reset_schema_on_fault: Option<DbId>,
    restored_root_counters: bool,
    pending_abort_effects: AbortEffects,
    statement_diagnostic: Option<DbError>,
    trigger_rewrites: Vec<(Arc<Program>, Pc, Instruction)>,
}

impl VmState {
    pub fn new(program: Arc<Program>, host: &dyn VmHost) -> DbResult<Self> {
        program.require_linked_root()?;
        Ok(Self {
            bindings: slots(program.layout().parameters, || host.make_cell())?,
            variable_names: VList::default(),
            saved_sql: program.metadata().sql.clone(),
            frame: Frame::new(program, host)?,
            parents: Vec::new(),
            status: Status::Ready,
            statement_time: None,
            comparison: None,
            cache_generation: 1,
            statement: StatementExecution::default(),
            min_write_file_format: u8::MAX,
            statement_journal: None,
            reset_schema_on_fault: None,
            restored_root_counters: false,
            pending_abort_effects: AbortEffects::default(),
            statement_diagnostic: None,
            trigger_rewrites: Vec::new(),
        })
    }

    pub fn program(&self) -> &Program {
        self.parents
            .first()
            .map_or(&self.frame.program, |parent| &parent.frame.program)
    }

    pub fn saved_sql(&self) -> Option<&[u8]> {
        self.saved_sql.as_deref()
    }

    pub fn vm_steps(&self) -> u32 {
        self.statement.counters[VmCounter::VmStep as usize]
    }

    pub fn run_count(&self) -> u32 {
        self.statement.counters[VmCounter::Run as usize]
    }

    pub(crate) fn reprepare_count(&self) -> u32 {
        self.statement.counters[VmCounter::Reprepare as usize]
    }

    /// Return the current value, clearing just the requested counter if asked.
    /// `MemUsed` is a non-destructive estimate and ignores `reset`.
    pub fn statement_status(&mut self, counter: VmCounter, reset: bool) -> u32 {
        if counter == VmCounter::MemUsed {
            return self.statement_memory();
        }
        let value = &mut self.statement.counters[counter as usize];
        if reset {
            mem::take(value)
        } else {
            *value
        }
    }

    /// Estimate program, frame and materialized binding storage without
    /// measuring opaque runtime state or allocator bookkeeping.
    pub fn statement_memory(&self) -> u32 {
        let program = self.program();
        let original_sql = self.saved_sql.as_ref().map_or(0, |sql| {
            if program
                .metadata()
                .sql
                .as_ref()
                .is_some_and(|compiled| Arc::ptr_eq(sql, compiled))
            {
                0
            } else {
                sql.len()
            }
        });
        let binding_bytes = self.bindings.iter().fold(0usize, |total, cell| {
            let bytes = cell
                .cached_text()
                .map(|(bytes, _)| bytes)
                .or_else(|| cell.callback_value().borrowed_blob())
                .map_or(0, <[u8]>::len);
            total.saturating_add(bytes)
        });
        let frames = self
            .parents
            .iter()
            .fold(self.frame.buffer_bytes(), |total, parent| {
                total.saturating_add(parent.frame.buffer_bytes())
            });
        let bytes = (mem::size_of::<Self>()
            + self.bindings.capacity() * mem::size_of::<Mem<'static>>()
            + self.parents.capacity() * mem::size_of::<ParentFrame>())
        .saturating_add(original_sql)
        .saturating_add(binding_bytes)
        .saturating_add(frames)
        .saturating_add(program.statement_memory());
        u32::try_from(bytes).unwrap_or(u32::MAX)
    }

    fn increment_counter(&mut self, counter: VmCounter) {
        let value = &mut self.statement.counters[counter as usize];
        *value = value.wrapping_add(1);
    }

    pub(crate) fn count_statement_run(&mut self) {
        self.increment_counter(VmCounter::Run);
    }

    /// SQLite counts a branch that bypasses the lookup as a FILTER_HIT.
    pub fn count_bloom_filter(&mut self, bypassed: bool) {
        self.increment_counter(if bypassed {
            VmCounter::FilterHit
        } else {
            VmCounter::FilterMiss
        });
    }

    /// Mark a retry after the previous invocation already reached its trace.
    /// The caller sets this after replacing/rewinding the program.
    pub fn suppress_statement_trace_for_restart(&mut self) {
        self.min_write_file_format = SUPPRESS_RESTART_TRACE;
    }

    pub(crate) fn statement_trace_enabled(&self) -> bool {
        self.min_write_file_format() != SUPPRESS_RESTART_TRACE
    }

    pub fn is_active(&self) -> bool {
        matches!(
            self.status,
            Status::Running
                | Status::Yielded { .. }
                | Status::Suspended(_)
                | Status::CleaningUp { .. }
        )
    }

    pub fn is_ready(&self) -> bool {
        matches!(self.status, Status::Ready)
    }

    pub fn bindings(&self) -> &[Mem<'static>] {
        &self.bindings
    }

    pub(crate) fn variable_names(&self) -> &VList {
        &self.variable_names
    }

    pub(crate) fn set_variable_names(&mut self, names: VList) {
        self.variable_names = names;
    }

    pub(crate) fn current_row(&self) -> Option<&[Mem<'static>]> {
        let Status::Yielded { range, .. } = &self.status else {
            return None;
        };
        Some(&self.frame.registers[range.clone()])
    }

    /// Borrow the live result registers while execution is paused on a row.
    pub(crate) fn current_row_mut(&mut self) -> Option<&mut [Mem<'static>]> {
        let Status::Yielded { range, .. } = &self.status else {
            return None;
        };
        Some(&mut self.frame.registers[range.clone()])
    }

    /// Retain a failed column conversion after the API clears its OOM state.
    /// The next step or reset will consume the saved failure.
    pub fn record_column_oom(&mut self) -> DbResult<()> {
        let Status::Yielded { column_oom, .. } = &mut self.status else {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "statement has no current row",
            ));
        };
        *column_oom = true;
        Ok(())
    }

    pub(crate) fn validate_blob_seek(&self, seek_pc: Pc) -> DbResult<CursorId> {
        if !matches!(self.status, Status::Ready)
            && !matches!(&self.status, Status::Yielded { blob: Some(blob), .. }
                if blob.seek_pc == seek_pc)
        {
            return Err(blob_misuse("statement is not ready for this BLOB seek"));
        }
        let instruction = self
            .frame
            .opcode_at(seek_pc)
            .filter(|op| op.opcode == Opcode::NotExists && op.p3.as_register() == Ok(Register(1)))
            .ok_or_else(|| blob_misuse("BLOB seek must target NotExists on register 1"))?;
        instruction.p1.as_cursor()
    }

    pub(crate) fn seek_blob_row(
        &mut self,
        host: &mut dyn VmHost,
        seek_pc: Pc,
        cursor: CursorId,
        rowid: i64,
    ) -> DbResult<Step<'_>> {
        self.step_inner(host, Some((seek_pc, cursor, rowid)))
            .map_err(|error| error.detail)
    }

    pub(crate) fn with_blob_cursor<T>(
        &mut self,
        column: u32,
        run: impl FnOnce(BtreeSource, &mut BtCursor, u32, u32) -> DbResult<T>,
    ) -> DbResult<T> {
        let Status::Yielded {
            blob: Some(blob), ..
        } = &self.status
        else {
            return Err(blob_misuse("statement has no current BLOB row"));
        };
        let slot = cursor_slot(&mut self.frame.cursors, blob.cursor)?
            .as_mut()
            .ok_or_else(|| blob_misuse("BLOB row has no open cursor"))?;
        let VmCursor::Btree {
            source: source @ BtreeSource::Database(_),
            cursor,
        } = &mut slot.cursor
        else {
            return Err(blob_misuse("BLOB row requires a database table cursor"));
        };
        // ResultRow advances the generation; use the cache from just before the yield.
        if slot.null_row
            || slot.execution.key.is_some()
            || slot.execution.deferred.is_some()
            || slot.execution.cache_generation != Some(self.cache_generation.wrapping_sub(2))
        {
            return Err(blob_misuse("BLOB row has no cached table record"));
        }
        let cache = &slot.execution.column_cache;
        let (serial_type, offset) = match cache.columns.get(column as usize) {
            Some(entry) => (entry.serial_type, entry.offset),
            None if cache.header_offset == cache.header_size => (0, 0),
            None => return Err(blob_misuse("BLOB column was not parsed")),
        };
        run(*source, cursor, serial_type, offset)
    }

    pub(crate) fn set_blob_io_error(&mut self, error: Option<DbError>) -> DbResult<()> {
        let Status::Yielded {
            blob: Some(blob), ..
        } = &mut self.status
        else {
            return Err(blob_misuse("statement has no current BLOB row"));
        };
        if error.as_ref().is_some_and(|error| {
            matches!(
                error.code.primary(),
                ResultCode::OK | ResultCode::ROW | ResultCode::DONE
            )
        }) {
            return Err(blob_misuse("BLOB I/O status must be an error"));
        }
        blob.io_error = error;
        Ok(())
    }

    /// SQLite parameter indexes are one-based. Binding requires a ready VM.
    pub fn bind(&mut self, index: u32, mut value: Mem<'static>) -> DbResult<()> {
        if !self.is_ready() {
            return Err(DbError::new(ResultCode::MISUSE, "statement is not ready"));
        }
        let slot = index
            .checked_sub(1)
            .and_then(|index| self.bindings.get_mut(index as usize))
            .ok_or_else(|| DbError::new(ResultCode::RANGE, "parameter index out of range"))?;
        value.mark_from_bind();
        *slot = value;
        Ok(())
    }

    /// Replace the compiled program after schema invalidation, retaining the
    /// original SQL, bindings, and counters and recording a successful reprepare.
    pub fn replace_program(&mut self, program: Arc<Program>, host: &dyn VmHost) -> DbResult<()> {
        if self.is_active() {
            return Err(DbError::new(ResultCode::MISUSE, "statement is busy"));
        }
        if program.layout().parameters as usize != self.bindings.len() {
            return Err(invalid("reprepared program changed its parameter count"));
        }
        program.require_linked_root()?;
        self.frame = Frame::new(program, host)?;
        self.trigger_rewrites.clear();
        self.rewind();
        self.increment_counter(VmCounter::Reprepare);
        Ok(())
    }

    /// Reset execution, keeping bindings and per-statement counters. The caller
    /// is responsible for auto-reset policy at the public statement API boundary.
    pub fn reset(&mut self, host: &mut dyn VmHost) -> DbResult<()> {
        if self.is_active() {
            let site = self.site();
            let exit = self.with_locks(host, |vm, host| {
                let (error, action) = match &vm.status {
                    Status::Suspended(saved) => (Some(saved.error.clone().into()), saved.action),
                    Status::CleaningUp { error, action } => (Some(error.clone()), *action),
                    Status::Yielded {
                        column_oom: true, ..
                    } => (Some(column_oom_error().into()), ConflictAction::Abort),
                    Status::Yielded {
                        blob: Some(blob), ..
                    } => match &blob.io_error {
                        Some(error) => (Some(error.clone().into()), ConflictAction::Abort),
                        None => (None, ConflictAction::None),
                    },
                    _ => (None, ConflictAction::None),
                };
                vm.halt(host, site, error, action)
            })?;
            match exit {
                Exit::Busy(error) => return Err(error),
                Exit::SuspendedError(error) => return Err(error.into_detail()),
                _ => {}
            }
        }
        let previous = self.rewind();
        match previous {
            Status::Halted(Some(error)) => Err(error.into_detail()),
            _ => Ok(()),
        }
    }

    pub(crate) fn finalize(&mut self, host: &mut dyn VmFinalizationHost) -> DbResult<()> {
        let reset = self.reset(host);
        if let (true, Err(error)) = (self.is_active(), &reset) {
            let mask = self.program().metadata().lock_mask;
            host.with_finalization_locks(mask, &mut |host| {
                assert!(self.is_active(), "terminal cleanup invoked twice");
                self.discard(host, error);
            });
            assert!(!self.is_active(), "VM host did not enter terminal cleanup");
        }
        reset
    }

    fn discard(&mut self, host: &mut dyn VmFinalizationHost, error: &DbError) {
        let site = self.site();
        let mut failure = Some(error.clone().into());
        let closed = self.close_all_frames(host, site, &mut failure, |host, id| {
            if let Err(cleanup) = close_virtual(host, id) {
                host.report_abort(site, &cleanup);
                host.dispose_virtual_cursor(id);
            }
            Ok(())
        });
        debug_assert!(closed);
        if let Err(cleanup) = host.discard_statement(HaltContext {
            program: &self.frame.program,
            error: Some(error),
            action: ConflictAction::Abort,
            statement_journal: self.statement_journal.take(),
            changes: self.frame.changes,
        }) {
            host.report_abort(site, &cleanup);
        }
        self.frame.changes = 0;
        self.status = Status::Halted(failure);
        mem::take(&mut self.pending_abort_effects).finish(host);
    }

    fn rewind(&mut self) -> Status {
        self.frame.pc = Pc(0);
        self.cache_generation = 1;
        self.statement.immediate_fk = 0;
        self.min_write_file_format = u8::MAX;
        self.statement_diagnostic = None;
        std::mem::replace(&mut self.status, Status::Ready)
    }

    /// A nonterminal error (for example a deferred foreign-key violation at
    /// COMMIT) leaves `is_active()` true until the statement is reset or resumed.
    pub fn step(&mut self, host: &mut dyn VmHost) -> DbResult<Step<'_>> {
        self.step_with_execution_code(host)
            .map_err(|error| error.detail)
    }

    pub(crate) fn step_with_execution_code(
        &mut self,
        host: &mut dyn VmHost,
    ) -> Result<Step<'_>, ExecutionError> {
        self.step_inner(host, None)
    }

    fn step_inner(
        &mut self,
        host: &mut dyn VmHost,
        seek: Option<(Pc, CursorId, i64)>,
    ) -> Result<Step<'_>, ExecutionError> {
        let result = match &self.status {
            Status::Halted(error) => Ok(error.clone().map_or(Exit::Done, Self::halt_failure)),
            Status::CleaningUp { error, action } => {
                let (error, action, site) = (error.clone(), *action, self.site());
                self.with_locks(host, |vm, host| vm.halt(host, site, Some(error), action))
            }
            Status::Yielded {
                column_oom: false,
                blob:
                    Some(BlobRow {
                        io_error: Some(error),
                        ..
                    }),
                ..
            } if seek.is_none() => {
                let (error, site) = (error.clone(), self.site());
                self.with_locks(host, |vm, host| {
                    vm.halt(host, site, Some(error.into()), ConflictAction::Abort)
                })
            }
            _ => self.with_locks(host, |vm, host| {
                if let Some((seek_pc, _, rowid)) = seek {
                    vm.frame.registers[0].set_int64(rowid);
                    if matches!(vm.status, Status::Yielded { .. }) {
                        vm.frame.pc = seek_pc;
                    }
                }
                vm.execute(host)
            }),
        }
        .map_err(|detail| ExecutionError {
            code: detail.code,
            detail,
        })?;
        match result {
            Exit::Row(range) => {
                let blob = seek
                    .filter(|(pc, _, _)| self.parents.is_empty() && pc.0 < self.frame.pc.0)
                    .map(|(seek_pc, cursor, _)| BlobRow {
                        seek_pc,
                        cursor,
                        io_error: None,
                    });
                self.status = Status::Yielded {
                    range,
                    column_oom: false,
                    blob,
                };
                self.current_row_mut()
                    .map(Step::Row)
                    .ok_or_else(|| ExecutionError {
                        code: ResultCode::ERROR,
                        detail: invalid("yielded result row is unavailable"),
                    })
            }
            Exit::Busy(error) => Ok(Step::Busy(error)),
            Exit::Done => Ok(Step::Done),
            Exit::Failure(error, _) if error.code().primary() == ResultCode::SCHEMA => {
                Ok(Step::Reprepare(error.into_detail()))
            }
            Exit::Failure(error, code) => Err(ExecutionError {
                detail: error.into_detail(),
                code,
            }),
            Exit::SuspendedError(error) => Err(ExecutionError {
                detail: error.into_detail(),
                code: ResultCode::ERROR,
            }),
        }
    }

    fn with_locks(
        &mut self,
        host: &mut dyn VmHost,
        execute: impl FnOnce(&mut Self, &mut dyn VmHost) -> Exit,
    ) -> DbResult<Exit> {
        let mask = self.program().metadata().lock_mask;
        if mask.is_empty() {
            return Ok(execute(self, host));
        }
        with_ordered_btree_locks(host, mask, |host| Ok(execute(self, host)))
    }

    pub(crate) fn site(&self) -> VmSite {
        VmSite {
            pc: self.frame.pc,
            opcode: self
                .frame
                .opcode_at(self.frame.pc)
                .map_or(Opcode::Halt, |op| op.opcode),
            frame_depth: self.frame_depth(),
        }
    }

    /// Restore the continuation and report whether column conversion left NOMEM.
    pub(crate) fn resume_execution(&mut self) -> bool {
        let column_oom = match std::mem::replace(&mut self.status, Status::Running) {
            Status::Suspended(saved) => {
                self.frame.pc = saved.resume;
                false
            }
            Status::Yielded { column_oom, .. } => column_oom,
            _ => false,
        };
        self.comparison = None;
        self.reset_schema_on_fault = None;
        if !column_oom {
            self.statement_time = None;
        }
        column_oom
    }

    fn execute(&mut self, host: &mut dyn VmHost) -> Exit {
        let (result, site, progress) = dispatch::execute(
            self,
            host,
            |vm| vm.parents.len(),
            |vm, op, host, site, progress, entry| {
                let flow = vm.dispatch(op, host)?;
                vm.advance(flow, host, site, progress, entry)
            },
        );
        let result = result.unwrap_or_else(|error| self.abort(host, site, error));
        let (result, steps) = progress.finish_execution(host, result, |host, pending| {
            self.abort_pending(host, site, pending)
        });
        self.statement.counters[VmCounter::VmStep as usize] = steps;
        result
    }

    fn dispatch(&mut self, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
        if control::handles(op.opcode) {
            control::run(self, op, host)
        } else if registers::handles(op.opcode) {
            registers::run(self, op, host)
        } else if transaction_cursor::handles(op.opcode) {
            transaction_cursor::run(self, op, host)
        } else if sorter_index_schema::handles(op.opcode) {
            let mut execution = Execution {
                frame: self.frame.view(),
                parents: &mut self.parents,
                statement: &mut self.statement,
                reset_schema_on_fault: &mut self.reset_schema_on_fault,
            };
            if let Some(result) = sorter_index_schema::run_local(&mut execution, op, host) {
                result
            } else {
                sorter_index_schema::run(&mut execution, op, host.sorter_index_schema_host()?)
            }
        } else if aggregate_vtab_misc::handles(op.opcode) {
            aggregate_vtab_misc::run(self, op, host)
        } else {
            Err(unsupported(op.opcode))
        }
    }

    fn advance(
        &mut self,
        flow: Flow,
        host: &mut dyn VmHost,
        site: VmSite,
        progress: &mut Progress,
        entry_pc: Pc,
    ) -> DbResult<Option<Exit>> {
        let next = Pc(site.pc.0 + 1);
        match flow {
            Flow::Next => {
                // SQLite samples the schema format at OpenWrite, after any SetCookie.
                if site.opcode == Opcode::OpenWrite {
                    let db = self
                        .frame
                        .opcode_at(site.pc)
                        .ok_or_else(|| invalid("missing OpenWrite instruction"))?
                        .p3
                        .as_database()?;
                    self.min_write_file_format =
                        self.min_write_file_format.min(host.schema(db)?.file_format);
                }
                self.frame.pc = next;
            }
            Flow::Jump(pc) => self.frame.pc = pc,
            Flow::JumpWithInterrupt(pc) => {
                self.frame.pc = pc;
                if progress.is_interrupted(host) {
                    return Ok(Some(self.abort(host, site, ResultCode::INTERRUPT)));
                }
            }
            Flow::Row { first, width } => {
                if host
                    .connection_memory()
                    .is_some_and(|memory| memory.malloc_failed())
                {
                    return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
                }
                let range = row_range(self.frame.program.layout(), first, width)?;
                self.cache_generation = self.cache_generation().wrapping_add(2) | 1;
                if let Some(journal) = self.statement_journal.take() {
                    host.release_statement_journal(journal)?;
                }
                host.trace(Trace::Row(site));
                self.frame.pc = next;
                return Ok(Some(Exit::Row(range)));
            }
            Flow::Retry { error, action } => {
                if error.code.primary() != ResultCode::BUSY {
                    return Err(invalid("non-BUSY result in a retry transition"));
                }
                return Ok(Some(Exit::Busy(self.suspend(error, action, site.pc))));
            }
            Flow::ReturnError { error, action } => {
                return Ok(Some(Exit::SuspendedError(
                    self.suspend(error, action, entry_pc).into(),
                )));
            }
            Flow::EnterFrame { program, ignore } => {
                program.validate_root_layout(self.program().layout())?;
                self.parents.try_reserve(1)?;
                let call_pc = self.frame.pc;
                let child = if let Some(index) = self
                    .frame
                    .children
                    .iter()
                    .position(|(pc, _)| *pc == call_pc)
                {
                    let (_, mut child) = self.frame.children.swap_remove(index);
                    child.pc = Pc(0);
                    child.changes = 0;
                    child.rewrites.clear();
                    child
                } else {
                    self.frame.children.try_reserve(1)?;
                    Frame::new(program, host)?
                };
                self.parents.push(ParentFrame {
                    frame: std::mem::replace(&mut self.frame, child),
                    ignore,
                    counters: host.trigger_counters(),
                });
                if progress.is_interrupted(host) {
                    return Ok(Some(self.abort(host, site, ResultCode::INTERRUPT)));
                }
            }
            Flow::ReturnFrame { ignore } => {
                if self.parents.is_empty() {
                    return Err(invalid("cannot return from the root frame"));
                }
                host.publish_trigger_changes(self.frame.changes);
                self.frame.close_cursors(host, close_virtual)?;
                let parent = self.parents.pop().expect("checked for a parent frame");
                let ignore_target = parent.ignore;
                self.restore_parent(parent, host);
                self.frame.pc = match (ignore, ignore_target) {
                    (true, Some(pc)) => pc,
                    _ => Pc(self.frame.pc.0 + 1),
                };
            }
            Flow::Halt { error, action } => {
                if let Some(error) = &error {
                    self.statement_diagnostic = None;
                    self.report_halt_abort(host, site, error)?;
                }
                return Ok(Some(self.halt(host, site, error.map(Into::into), action)));
            }
            Flow::HaltForSavepointRelease => {
                let outcome =
                    self.halt_with_replacement_log(host, site, None, ConflictAction::Abort, false);
                return Ok(Some(match outcome {
                    // The host has restored autocommit. Run the abort effects
                    // and log the statement once, without another halt.
                    Exit::Failure(error, _) => self.finish_abort_with_log(
                        host,
                        site,
                        error,
                        ConflictAction::Abort,
                        Self::log_global_abort,
                    ),
                    outcome => outcome,
                }));
            }
            Flow::HaltWithoutMessage { code, action } => {
                self.statement_diagnostic = None;
                self.log_statement_abort(host, site, &DbError::new(code, ""));
                return Ok(Some(self.halt(host, site, Some(code.into()), action)));
            }
            Flow::Abort(error) => return Err(error),
            Flow::AbortWithAction { error, action } => {
                return Ok(Some(self.finish_abort(host, site, error, action)));
            }
        }
        Ok(None)
    }

    fn report_halt_abort(
        &self,
        host: &mut dyn VmHost,
        site: VmSite,
        error: &DbError,
    ) -> DbResult<()> {
        // A failed message allocation changes the halt result, not its log code.
        if error.code == ResultCode::NOMEM {
            if let Some(op) = self
                .frame
                .opcode_at(site.pc)
                .filter(|op| matches!(op.opcode, Opcode::Halt | Opcode::HaltIfNull))
            {
                let code = ResultCode(op.p1.as_i32()?);
                if code != error.code {
                    self.log_statement_abort(host, site, &DbError::new(code, ""));
                    return Ok(());
                }
            }
        }
        self.log_statement_abort(host, site, error);
        Ok(())
    }

    fn log_statement_abort(&self, host: &mut dyn VmHost, site: VmSite, error: &DbError) {
        host.report_abort(site, error);
        self.log_global_abort(host, site, error);
    }

    fn log_global_abort(&self, host: &mut dyn VmHost, site: VmSite, error: &DbError) {
        if let Err(log_error) = crate::exec::helpers::vdbe_log_abort(self, site, error) {
            host.report_abort(site, &log_error);
        }
    }

    fn suspend(&mut self, error: DbError, action: ConflictAction, resume: Pc) -> DbError {
        self.status = Status::Suspended(Suspension {
            error: error.clone(),
            action,
            resume,
        });
        error
    }

    fn restore_parent(&mut self, parent: ParentFrame, host: &mut dyn VmHost) {
        let mut child = std::mem::replace(&mut self.frame, parent.frame);
        host.restore_trigger_counters(parent.counters);
        child.aux_data.clear();
        self.frame.children.push((self.frame.pc, child));
    }

    pub(crate) fn record_statement_message(&mut self, mut diagnostic: DbError) {
        diagnostic.code = ResultCode::OK;
        self.statement_diagnostic = Some(diagnostic);
    }

    pub(crate) fn abort_with_action(
        &mut self,
        error: impl Into<AbortError>,
        action: ConflictAction,
    ) -> Flow {
        Flow::AbortWithAction {
            error: error.into(),
            action,
        }
    }

    fn abort(&mut self, host: &mut dyn VmHost, site: VmSite, error: impl Into<AbortError>) -> Exit {
        self.finish_abort(host, site, error, ConflictAction::Abort)
    }

    fn abort_pending(&mut self, host: &mut dyn VmHost, site: VmSite, pending: Exit) -> Exit {
        let mut error = match pending {
            Exit::Failure(error, _) | Exit::SuspendedError(error) => error,
            _ => AbortError::Code(ResultCode::INTERRUPT),
        };
        error.set_code(ResultCode::INTERRUPT);
        self.finish_abort(host, site, error, ConflictAction::Abort)
    }

    fn finish_abort(
        &mut self,
        host: &mut dyn VmHost,
        site: VmSite,
        error: impl Into<AbortError>,
        action: ConflictAction,
    ) -> Exit {
        self.finish_abort_with_log(host, site, error, action, Self::log_statement_abort)
    }

    fn finish_abort_with_log(
        &mut self,
        host: &mut dyn VmHost,
        site: VmSite,
        error: impl Into<AbortError>,
        action: ConflictAction,
        report: impl FnOnce(&Self, &mut dyn VmHost, VmSite, &DbError),
    ) -> Exit {
        let error = match (error.into(), self.statement_diagnostic.take()) {
            (AbortError::Code(code), Some(mut diagnostic)) => {
                diagnostic.code = code;
                diagnostic.into()
            }
            (error, _) => error,
        };
        let result = abort_execution_with(
            host,
            site,
            error,
            self.reset_schema_on_fault.take(),
            |host, error| {
                if crate::exec::exit::should_report_abort(site, &error) {
                    report(self, host, site, &error);
                }
                let outcome = if self.is_active() {
                    self.halt(host, site, Some(error.into()), action)
                } else {
                    let error = AbortError::from(error);
                    self.status = Status::Halted(Some(error.clone()));
                    Self::halt_failure(error)
                };
                (outcome, !matches!(self.status, Status::CleaningUp { .. }))
            },
        );
        self.pending_abort_effects.merge(result.pending);
        match result.outcome {
            Exit::Failure(error, _) => Exit::Failure(error, result.code),
            outcome => outcome,
        }
    }

    fn close_all_frames<H: VmHost + ?Sized>(
        &mut self,
        host: &mut H,
        site: VmSite,
        error: &mut Option<AbortError>,
        close_virtual: impl Fn(&mut H, VirtualCursorId) -> DbResult<()>,
    ) -> bool {
        let mut close = |frame: &mut Frame, host: &mut H| {
            if let Err(cleanup) = frame.close_cursors(host, &close_virtual) {
                host.report_abort(site, &cleanup);
                if error.is_none() {
                    *error = Some(cleanup.into());
                }
            }
            !frame.has_cursors()
        };

        if !close(&mut self.frame, host) {
            return false;
        }
        if let Some((root, saved)) = self.parents.split_first_mut() {
            if !self.restored_root_counters {
                host.restore_trigger_counters(root.counters);
                self.frame.aux_data.clear();
                self.restored_root_counters = true;
            }
            if !close(&mut root.frame, host) {
                return false;
            }
            // Keep every frame that still owns a cursor until cleanup can resume.
            for parent in saved {
                if !close(&mut parent.frame, host) {
                    return false;
                }
            }
            // Active frames are owned by the same P3 registers as cached frames.
            while let Some(parent) = self.parents.pop() {
                let child = std::mem::replace(&mut self.frame, parent.frame);
                self.frame.children.push((self.frame.pc, child));
            }
            self.restored_root_counters = false;
        }
        if let Err(cleanup) = self.frame.release_registers(host) {
            host.report_abort(site, &cleanup);
            if error.is_none() {
                *error = Some(cleanup.into());
            }
            return false;
        }
        self.frame.aux_data.clear();
        true
    }

    fn halt(
        &mut self,
        host: &mut dyn VmHost,
        site: VmSite,
        error: Option<AbortError>,
        action: ConflictAction,
    ) -> Exit {
        self.halt_with_replacement_log(host, site, error, action, true)
    }

    fn halt_with_replacement_log(
        &mut self,
        host: &mut dyn VmHost,
        site: VmSite,
        error: Option<AbortError>,
        action: ConflictAction,
        report_replacement: bool,
    ) -> Exit {
        let outcome = self.halt_admitted(host, site, error, action, report_replacement);
        if !matches!(self.status, Status::CleaningUp { .. }) {
            mem::take(&mut self.pending_abort_effects).finish(host);
        }
        outcome
    }

    fn halt_admitted(
        &mut self,
        host: &mut dyn VmHost,
        site: VmSite,
        mut error: Option<AbortError>,
        mut action: ConflictAction,
        report_replacement: bool,
    ) -> Exit {
        apply_sticky_oom(host, &mut error);
        if !self.close_all_frames(host, site, &mut error, close_virtual) {
            let error = error.expect("unclosed cursor reported a cleanup error");
            self.status = Status::CleaningUp {
                error: error.clone(),
                action: if action == ConflictAction::Rollback {
                    action
                } else {
                    ConflictAction::Abort
                },
            };
            return Exit::SuspendedError(error);
        }
        if self.frame.program.is_reader()
            && error.as_ref().is_none_or(|error| {
                action == ConflictAction::Fail
                    && !matches!(
                        error.code().primary(),
                        ResultCode::NOMEM
                            | ResultCode::IOERR
                            | ResultCode::INTERRUPT
                            | ResultCode::FULL
                            | ResultCode::TOOBIG
                    )
            })
        {
            if let Err(fk) = self.check_immediate_fk() {
                error = Some(fk.into());
                action = ConflictAction::Abort;
            }
        }
        let code_only;
        let detail = match &error {
            Some(AbortError::Code(code)) => {
                code_only = DbError::new(*code, "");
                Some(&code_only)
            }
            Some(AbortError::Diagnostic(error)) => Some(error),
            None => None,
        };
        let finish = host.finalize_statement(HaltContext {
            program: &self.frame.program,
            error: detail,
            action,
            statement_journal: self.statement_journal,
            changes: self.frame.changes,
        });
        match finish {
            Err(NonterminalError { error, action }) if error.code.primary() != ResultCode::BUSY => {
                return Exit::SuspendedError(self.suspend(error, action, self.frame.pc).into());
            }
            Err(_) => {
                let invalid = invalid("BUSY result in a nonterminal halt error");
                host.report_abort(site, &invalid);
                return Exit::SuspendedError(self.suspend(invalid, action, self.frame.pc).into());
            }
            Ok(HaltOutcome::Complete) => {}
            Ok(retry @ (HaltOutcome::Retry(_) | HaltOutcome::RetryWithMessage(_))) => {
                let (mut busy, import) = match retry {
                    HaltOutcome::Retry(error) => (error, false),
                    HaltOutcome::RetryWithMessage(error) => (error, true),
                    _ => unreachable!(),
                };
                if busy.code != ResultCode::BUSY || !self.frame.program.read_only() {
                    let invalid =
                        invalid("halt retry requires exact SQLITE_BUSY on a read-only program");
                    host.report_abort(site, &invalid);
                    return Exit::SuspendedError(self.suspend(invalid, action, self.frame.pc).into());
                }
                if import {
                    self.record_statement_message(busy.clone());
                } else {
                    if let Some(AbortError::Diagnostic(error)) = error {
                        self.record_statement_message(error);
                    }
                    // A retry without a new xSync message does not clear the previous one.
                    if let Some(retained) = &self.statement_diagnostic {
                        busy = retained.clone();
                        busy.code = ResultCode::BUSY;
                    }
                }
                return Exit::Busy(self.suspend(busy, action, self.frame.pc));
            }
            Ok(HaltOutcome::ReplaceError(replacement)) => {
                if report_replacement {
                    host.report_abort(site, &replacement);
                }
                error = Some(replacement.into());
            }
            Ok(HaltOutcome::ReplaceErrorPreservingMessage(fallback)) => {
                let code = fallback.code;
                let mut replacement = match error {
                    Some(AbortError::Diagnostic(diagnostic)) => diagnostic,
                    _ => self.statement_diagnostic.take().unwrap_or(fallback),
                };
                replacement.code = code;
                if report_replacement {
                    host.report_abort(site, &replacement);
                }
                error = Some(replacement.into());
            }
            Ok(HaltOutcome::ReplaceMessage(message)) => {
                if let Some(error) = &mut error {
                    *error = DbError::from_bytes(error.code(), message).into();
                } else {
                    self.record_statement_message(DbError::from_bytes(ResultCode::OK, message));
                }
            }
            Ok(HaltOutcome::CleanupError(cleanup)) => {
                host.report_abort(site, &cleanup);
                if error.is_none() {
                    error = Some(cleanup.into());
                }
            }
        }
        apply_sticky_oom(host, &mut error);
        self.statement_journal = None;
        self.frame.changes = 0;
        self.status = Status::Halted(error.clone());
        error.map_or(Exit::Done, Self::halt_failure)
    }

    fn halt_failure(error: AbortError) -> Exit {
        let code = if error.code() == ResultCode::BUSY {
            ResultCode::BUSY
        } else {
            ResultCode::ERROR
        };
        Exit::Failure(error, code)
    }

    pub(crate) fn check_immediate_fk(&self) -> DbResult<()> {
        if self.statement.immediate_fk == 0 {
            Ok(())
        } else {
            const CONSTRAINT_FOREIGNKEY: ResultCode =
                ResultCode(ResultCode::CONSTRAINT.0 | (3 << 8));
            Err(DbError::new(
                CONSTRAINT_FOREIGNKEY,
                "FOREIGN KEY constraint failed",
            ))
        }
    }

    pub(crate) fn active_pc(&self) -> Pc {
        self.frame.pc
    }

    pub(crate) fn active_program(&self) -> &Program {
        &self.frame.program
    }

    pub(crate) fn active_instruction(&self, pc: Pc) -> Option<&Instruction> {
        if self.is_root_frame() {
            self.frame.opcode_at(pc)
        } else {
            self.effective_trigger_instruction(&self.frame.program, pc)
        }
    }

    fn effective_trigger_instruction<'a>(
        &'a self,
        program: &'a Arc<Program>,
        pc: Pc,
    ) -> Option<&'a Instruction> {
        self.trigger_rewrites
            .iter()
            .find(|(owner, at, _)| Arc::ptr_eq(owner, program) && *at == pc)
            .map(|(_, _, op)| op)
            .or_else(|| program.instruction(pc))
    }

    pub(crate) fn listed_instruction(
        &self,
        id: Option<SubProgramId>,
        pc: Pc,
    ) -> Option<&Instruction> {
        match id {
            None => self
                .parents
                .first()
                .map_or(&self.frame, |parent| &parent.frame)
                .opcode_at(pc),
            Some(id) => {
                self.effective_trigger_instruction(&self.program().subprogram(id)?.program, pc)
            }
        }
    }

    pub(crate) fn has_active_instruction_rewrite(&self) -> bool {
        self.frame
            .rewrites
            .binary_search_by_key(&self.frame.pc, |entry| entry.0)
            .is_ok()
    }

    pub(crate) fn rewrite_active_instruction(&mut self, instruction: Instruction) -> DbResult<()> {
        let pc = self.frame.pc;
        if self.frame.program.instruction(pc).is_none() {
            return Err(invalid("cannot rewrite outside the active program"));
        }
        if !self.is_root_frame() {
            let program = &self.frame.program;
            if let Some((_, _, op)) = self
                .trigger_rewrites
                .iter_mut()
                .find(|(owner, at, _)| Arc::ptr_eq(owner, program) && *at == pc)
            {
                *op = instruction.clone();
            } else {
                self.trigger_rewrites.try_reserve(1)?;
                self.trigger_rewrites
                    .push((program.clone(), pc, instruction.clone()));
            }
        }
        self.frame.rewrite(pc, instruction)
    }

    pub(crate) fn reset_once_generations(&mut self) {
        self.frame
            .rewrites
            .retain(|(_, op)| op.opcode != Opcode::Once);
    }

    pub(crate) fn frame_depth(&self) -> usize {
        self.parents.len()
    }

    pub(crate) fn is_root_frame(&self) -> bool {
        self.parents.is_empty()
    }

    /// Borrow the active frame and the statement bindings, even in a subprogram.
    pub(crate) fn register_frame_mut(&mut self) -> (FrameView<'_>, &mut [Mem<'static>]) {
        (self.frame.view(), &mut self.bindings)
    }

    pub(crate) fn comparison_mut(&mut self) -> &mut Option<Ordering> {
        &mut self.comparison
    }

    pub(crate) fn cache_generation(&self) -> u32 {
        self.cache_generation
    }

    pub(crate) fn min_write_file_format(&self) -> u8 {
        self.min_write_file_format
    }

    /// Lend the active frame's function state and the VM-wide clock cache for
    /// this execution entry. A call site's Pc is local to its frame.
    pub(crate) fn with_function_frame<T>(
        &mut self,
        run: impl FnOnce(
            FrameView<'_>,
            &mut StatementAuxDataStore,
            &mut Vec<(Pc, ArgumentAuxDataStore)>,
            &mut Option<i64>,
        ) -> T,
    ) -> T {
        let Frame {
            program,
            pc,
            registers,
            cursors,
            changes,
            aux_data,
            ..
        } = &mut self.frame;
        run(
            FrameView {
                program,
                pc: *pc,
                registers,
                cursors,
                changes,
            },
            &mut aux_data.statement,
            &mut aux_data.arguments,
            &mut self.statement_time,
        )
    }

    /// `root` is absent when the active frame is itself the root. In that
    /// case the handler reads or writes root registers through the frame view.
    pub(crate) fn with_transaction_cursor<T>(
        &mut self,
        run: impl FnOnce(
            FrameView<'_>,
            Option<&mut [Mem<'static>]>,
            Option<&Instruction>,
            &mut Option<NonZeroU32>,
        ) -> T,
    ) -> T {
        let root = self
            .parents
            .first_mut()
            .map(|parent| parent.frame.registers.as_mut_slice());
        let frame = &mut self.frame;
        let next = frame
            .pc
            .0
            .checked_add(1)
            .and_then(|pc| effective_instruction(&frame.program, &frame.rewrites, Pc(pc)));
        run(
            FrameView {
                program: &frame.program,
                pc: frame.pc,
                registers: &mut frame.registers,
                cursors: &mut frame.cursors,
                changes: &mut frame.changes,
            },
            root,
            next,
            &mut self.statement_journal,
        )
    }

    pub(crate) fn register(&self, register: Register) -> DbResult<&Mem<'static>> {
        let index = register_index(register, self.frame.registers.len())?;
        Ok(&self.frame.registers[index])
    }

    pub(crate) fn register_mut(&mut self, register: Register) -> DbResult<&mut Mem<'static>> {
        let (frame, _) = self.register_frame_mut();
        let index = register_index(register, frame.registers.len())?;
        Ok(&mut frame.registers[index])
    }

    pub(crate) fn cursor_slot(&mut self, cursor: CursorId) -> DbResult<&mut Option<CursorSlot>> {
        cursor_slot(&mut self.frame.cursors, cursor)
    }

    pub(crate) fn retain_uninstalled_virtual_cursor(&mut self, id: VirtualCursorId) {
        debug_assert!(self.frame.uninstalled_virtual_cursor.is_none());
        self.frame.uninstalled_virtual_cursor = Some(id);
    }

    pub(crate) fn column_frame_mut(&mut self) -> (FrameView<'_>, &mut FrameOverflowCaches) {
        self.frame.column_view()
    }
}

fn apply_sticky_oom(host: &dyn VmHost, error: &mut Option<AbortError>) {
    if host
        .connection_memory()
        .is_some_and(|memory| memory.malloc_failed())
    {
        error
            .get_or_insert_with(|| column_oom_error().into())
            .set_code(ResultCode::NOMEM);
    }
}

fn column_oom_error() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

pub(crate) fn unsupported(op: Opcode) -> DbError {
    DbError::new(
        ResultCode::INTERNAL,
        format!(
            "VM opcode {} ({:?}) is not available in this profile",
            op.name(),
            op.family()
        ),
    )
}
