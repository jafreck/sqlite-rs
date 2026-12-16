//! Safe statement and value APIs. The connection owns admission, diagnostics,
//! statement registration, and the compiler used for reprepare.

use std::{any::Any, cell::OnceCell, mem};

use core::malloc::ConnectionMemory;
use core::printf::{sqlite3_str_reset, AccumulatorAllocator};
use core::sqliteint::{
    ChangeOp, ConnectionId, DbError, DbResult, Encoding, FuncDestructor, FunctionContext,
    FunctionValue, KeyInfo, PreUpdate, PreUpdateValues, ResultCode, StatementId, StrAccum, Value,
    SQLITE_UTF16NATIVE,
};
use core::util::{strlen30, vlist_name_to_num, vlist_num_to_name};
use core::vdbemem::{ByteLength, ByteSource, Mem, ValueRef};
use storage::btree::BtCursor;

use crate::program::P4;
use crate::vdbe::{BtreeSource, Step, VmCounter, VmFinalizationHost, VmHost, VmState};
use crate::vdbeaux::part_01::{PreparedCode, ReadyStatement};
use crate::vdbeaux::part_02::{
    alloc_unpacked_record, record_unpack, BindReprepare, ReprepareInput, ReprepareOnBind,
    StatementExpiration,
};
use crate::vdbeint::{
    ColumnNameSlot, ExplainMode, ListingPosition, VirtualFilterArg, MAX_SCHEMA_RETRY,
};
use crate::Pc;

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn range(message: &'static str) -> DbError {
    DbError::new(ResultCode::RANGE, message)
}

fn too_big() -> DbError {
    DbError::new(ResultCode::TOOBIG, "string or blob too big")
}

fn out_of_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

/// These services are supplied by the admitted connection, not by the
/// compiler or by the opcode dispatch loop.
pub trait StatementHost: VmFinalizationHost {
    /// Publish the API result and clear pending connection OOM on NOMEM
    /// when the admission scope permits it.
    fn set_api_result(&mut self, code: ResultCode, error: Option<&DbError>);
    /// Change the connection result code without touching its message or offset.
    fn set_api_code(&mut self, code: ResultCode);
    fn trigger_eqp(&self) -> bool;
    fn log_misuse(&mut self, error: &DbError, sql: Option<&[u8]>);
    fn active_statement_count(&self) -> usize;
    fn enter_execution(&mut self);
    fn leave_execution(&mut self);

    fn profile_enabled(&self) -> bool;
    fn profile_clock(&mut self) -> Option<i64>;
    fn legacy_profile(&mut self, sql: &[u8], elapsed_ns: i64);
    fn trace_profile(&mut self, id: StatementId, elapsed_ns: i64);

    fn autocommit(&self) -> bool;
    fn wal_database_count(&self) -> usize;
    /// Consume the pager's pending WAL callback count under B-tree admission.
    fn take_wal_frames(&mut self, index: usize) -> u32;
    /// Called after leaving B-tree admission. The host resolves the database
    /// name and checks the current hook registration for this attachment.
    fn wal_callback(&mut self, index: usize, frames: u32) -> DbResult<()>;

    fn reprepare(
        &mut self,
        input: ReprepareInput<'_>,
        bindings: &[Mem<'static>],
        explain: Option<ExplainMode>,
    ) -> DbResult<PreparedCode>;
    fn program_replaced(&mut self, _: &ReadyStatement) {}
    fn display_p4(&mut self, operand: &P4) -> DbResult<Option<Vec<u8>>>;
    /// Transfer OOM to the statement at API exit and clear connection OOM
    /// when the admission scope permits it.
    fn column_malloc_failure(&mut self);
}

pub struct Statement {
    pub id: StatementId,
    pub connection: ConnectionId,
    pub code: ReadyStatement,
    pub expiration: StatementExpiration,
    profile_start: Option<i64>,
    api_error: Option<DbError>,
    preexecution_error: Option<DbError>,
    wal_error: Option<ResultCode>,
    column_oom: bool,
    have_eqp: bool,
    explain_ready: bool,
    listing: Option<Listing>,
}

struct Listing {
    position: ListingPosition,
    cells: Vec<Mem<'static>>,
    on_row: bool,
}

impl Statement {
    pub fn new(id: StatementId, connection: ConnectionId, code: ReadyStatement) -> Self {
        Self {
            id,
            connection,
            have_eqp: matches!(code.explain, Some(ExplainMode::QueryPlan { .. })),
            explain_ready: explain_ready(&code),
            code,
            expiration: StatementExpiration::Current,
            profile_start: None,
            api_error: None,
            preexecution_error: None,
            wal_error: None,
            column_oom: false,
            listing: None,
        }
    }

    fn ready(&self) -> bool {
        self.listing.is_none() && self.code.vm.is_ready() && self.api_error.is_none()
    }

    fn row_mut(&mut self) -> Option<&mut [Mem<'static>]> {
        match &mut self.listing {
            Some(listing) if listing.on_row => Some(&mut listing.cells),
            Some(_) => None,
            None => self.code.vm.current_row_mut(),
        }
    }

    fn invoke_profile_callback(&mut self, host: &mut dyn StatementHost, start: i64) {
        if let (Some(now), Some(sql)) = (host.profile_clock(), self.sql()) {
            let elapsed = now.wrapping_sub(start).wrapping_mul(1_000_000);
            host.legacy_profile(sql, elapsed);
            host.trace_profile(self.id, elapsed);
        }
    }

    fn check_profile_callback(&mut self, host: &mut dyn StatementHost) {
        if let Some(start) = self.profile_start.take() {
            self.invoke_profile_callback(host, start);
        }
    }

    fn save_column_oom(&mut self) -> DbResult<()> {
        if mem::take(&mut self.column_oom) {
            if let Some(listing) = &mut self.listing {
                listing.on_row = false;
                let error = out_of_memory();
                self.api_error = Some(error.clone());
                return Err(error);
            }
            self.code.vm.record_column_oom()?;
        }
        Ok(())
    }

    pub fn reset(&mut self, host: &mut dyn StatementHost) -> DbResult<()> {
        self.reset_or_finalize(host, false)
    }

    fn reset_or_finalize(&mut self, host: &mut dyn StatementHost, finalize: bool) -> DbResult<()> {
        self.check_profile_callback(host);
        let column = self.save_column_oom();
        let was_run = !self.ready();
        self.listing = None;
        let error = self.api_error.take();
        let wal_error = self.wal_error.take();
        let preexecution_error = self.preexecution_error.take();
        let never_executed = preexecution_error.is_some() && !was_run;
        let reset = if finalize {
            self.code.vm.finalize(host)
        } else {
            self.code.vm.reset(host)
        };
        let result = error
            .or_else(|| {
                wal_error
                    .map(|code| DbError::new(code, crate::exec::exit::default_error_message(code)))
            })
            .or(preexecution_error)
            .map_or(column.and(reset), Err);
        let api_oom = api_exit_oom(host, result.as_ref().err());
        let result = if api_oom {
            Err(out_of_memory())
        } else {
            result
        };
        if api_oom || (!never_executed && (was_run || result.is_err())) {
            if let Some(code) = wal_error
                .filter(|code| !api_oom && result.as_ref().is_err_and(|error| error.code == *code))
            {
                host.set_api_result(code, None);
            } else {
                set_api_result(host, &result);
            }
        }
        result
    }

    pub fn finalize(mut self, host: &mut dyn StatementHost) -> DbResult<()> {
        self.reset_or_finalize(host, true)
    }

    /// Seek an incremental BLOB program using register 1 as the rowid input.
    /// A fresh statement runs from entry; after a row, the same `NotExists`
    /// address resumes the VM without reopening the cursor or transaction.
    /// A `Column` on a synthetic trailing field before `ResultRow` fills the
    /// header cache without materializing the BLOB.
    /// The BLOB caller owns schema retry, result reporting, and finalization.
    pub fn seek_blob_row(
        &mut self,
        host: &mut dyn StatementHost,
        seek_pc: Pc,
        rowid: i64,
    ) -> DbResult<Step<'_>> {
        if self.code.explain.is_some() || self.listing.is_some() || self.api_error.is_some() {
            return Err(misuse("statement cannot execute a BLOB seek"));
        }
        let cursor = self.code.vm.validate_blob_seek(seek_pc)?;
        if self.code.vm.is_ready() {
            if self.expired() {
                let error = DbError::new(ResultCode::SCHEMA, "database schema has changed");
                self.preexecution_error = Some(error.clone());
                return Ok(Step::Reprepare(error));
            }
            self.preexecution_error = None;
            if host.active_statement_count() == 0 {
                host.interrupt_flag().store(false);
            }
        }
        self.save_column_oom()?;
        host.enter_execution();
        let result = self.code.vm.seek_blob_row(host, seek_pc, cursor, rowid);
        host.leave_execution();
        result
    }

    /// Lend the yielded BLOB's table cursor and the column's cached serial type
    /// and record-relative offset. An absent column in a fully parsed record
    /// has serial type and offset zero. The caller owns B-tree admission and
    /// must not reposition the cursor except through storage's BLOB operations.
    pub fn with_blob_cursor<T>(
        &mut self,
        column: u32,
        run: impl FnOnce(BtreeSource, &mut BtCursor, u32, u32) -> DbResult<T>,
    ) -> DbResult<T> {
        self.code.vm.with_blob_cursor(column, run)
    }

    /// Set a BLOB I/O failure for normal VM finalization, or clear it with
    /// `None` after successful I/O. A new seek also clears the prior failure.
    pub fn set_blob_io_error(&mut self, error: Option<DbError>) -> DbResult<()> {
        self.code.vm.set_blob_io_error(error)
    }

    pub fn expired(&self) -> bool {
        self.expiration != StatementExpiration::Current
    }

    pub fn sql(&self) -> Option<&[u8]> {
        self.code.vm.saved_sql()
    }

    pub fn expanded_sql(
        &self,
        execution_depth: usize,
        length_limit: u32,
    ) -> DbResult<Option<Vec<u8>>> {
        let expanded = self
            .sql()
            .map(|sql| self.code.vm.expand_trace_sql(sql, execution_depth, length_limit))
            .transpose()?;
        Ok(expanded.filter(|sql| !sql.is_empty()))
    }

    pub fn busy(&self) -> bool {
        // Unlike the interpreter's Halt opcode, listing exhaustion does
        // not leave the run state. Only reset rewinds an EXPLAIN.
        self.code.vm.is_active() || self.listing.is_some()
    }

    pub fn readonly(&self) -> bool {
        self.code.vm.program().read_only()
    }

    pub fn is_explain(&self) -> i32 {
        match self.code.explain {
            None => 0,
            Some(ExplainMode::Bytecode) => 1,
            Some(ExplainMode::QueryPlan { .. }) => 2,
        }
    }

    pub fn explain(
        &mut self,
        host: &mut dyn StatementHost,
        mode: i32,
        include_triggers: bool,
    ) -> DbResult<()> {
        if mode == self.is_explain() {
            return Ok(());
        }
        let mode = match mode {
            0 => None,
            1 => Some(ExplainMode::Bytecode),
            2 => Some(ExplainMode::QueryPlan { include_triggers }),
            _ => return Err(DbError::new(ResultCode::ERROR, "invalid EXPLAIN mode")),
        };
        let input = self
            .code
            .metadata
            .reprepare_input(&self.code.vm)
            .ok_or_else(|| DbError::new(ResultCode::ERROR, "EXPLAIN requires saved SQL"))?;
        if !self.ready() {
            return Err(DbError::new(ResultCode::BUSY, "statement is not ready"));
        }
        if self.explain_ready
            && (!matches!(mode, Some(ExplainMode::QueryPlan { .. })) || self.have_eqp)
        {
            self.code.explain = mode;
        } else {
            let result = host
                .reprepare(input, self.code.vm.bindings(), mode)
                .and_then(|compiled| self.code.replace_program(compiled, host));
            if let Err(error) = result {
                let error = report_reprepare_error(host, error);
                return Err(error);
            }
            host.program_replaced(&self.code);
            self.code.explain = mode;
            self.expiration = StatementExpiration::Current;
            self.have_eqp = matches!(mode, Some(ExplainMode::QueryPlan { .. }));
            self.explain_ready = explain_ready(&self.code);
        }
        Ok(())
    }

    pub fn status(&mut self, selector: i32, reset: bool) -> DbResult<i32> {
        let counter = match selector {
            0 => return Ok(0),
            1 => VmCounter::FullScanStep,
            2 => VmCounter::Sort,
            3 => VmCounter::AutoIndex,
            4 => VmCounter::VmStep,
            5 => VmCounter::Reprepare,
            6 => VmCounter::Run,
            7 => VmCounter::FilterMiss,
            8 => VmCounter::FilterHit,
            99 => VmCounter::MemUsed,
            _ => return Err(misuse("invalid statement status counter")),
        };
        Ok(self.code.vm.statement_status(counter, reset) as i32)
    }

    pub fn parameter_count(&self) -> u32 {
        self.code.vm.program().layout().parameters
    }

    pub fn parameter_name(&self, index: i32) -> Option<&[u8]> {
        vlist_num_to_name(self.code.vm.variable_names(), index.try_into().ok()?)
    }

    pub fn parameter_index(&self, name: &[u8]) -> Option<u32> {
        vlist_name_to_num(self.code.vm.variable_names(), &name[..strlen30(Some(name))])
            .and_then(|index| index.try_into().ok())
    }

    pub fn clear_bindings(&mut self) -> DbResult<()> {
        let (_, bindings) = self.code.vm.register_frame_mut();
        clear_bindings(bindings, &self.code.reprepare_on_bind, &mut self.expiration)
    }

    pub fn transfer_bindings_to(&mut self, target: &mut Self, legacy: bool) -> DbResult<()> {
        if self.connection != target.connection {
            return Err(misuse("cannot transfer bindings between connections"));
        }
        let (_, from) = self.code.vm.register_frame_mut();
        let (_, to) = target.code.vm.register_frame_mut();
        if legacy {
            transfer_bindings_deprecated(
                BindingSlots {
                    connection: self.connection,
                    values: from,
                    rules: &self.code.reprepare_on_bind,
                    expiration: &mut self.expiration,
                },
                BindingSlots {
                    connection: target.connection,
                    values: to,
                    rules: &target.code.reprepare_on_bind,
                    expiration: &mut target.expiration,
                },
            )
        } else {
            transfer_bindings(from, to)
        }
    }

    pub fn step(&mut self, host: &mut dyn StatementHost) -> DbResult<Step<'_>> {
        self.step_impl(host, None)
    }

    /// Return `None` when a successful step must run WAL callbacks before
    /// publishing its result. The adapter can release its connection borrow.
    pub fn step_before_wal(&mut self, host: &mut dyn StatementHost) -> DbResult<Option<Step<'_>>> {
        let mut pending = false;
        let step = self.step_impl(host, Some(&mut pending))?;
        Ok((!pending).then_some(step))
    }

    fn step_impl(
        &mut self,
        host: &mut dyn StatementHost,
        pending_wal: Option<&mut bool>,
    ) -> DbResult<Step<'_>> {
        let saves_sql = self.code.metadata.reprepare_input(&self.code.vm).is_some();
        for retry in 0..=MAX_SCHEMA_RETRY {
            let mut execution_code = None;
            let mut result = self.step_once(host, &mut execution_code);
            if !saves_sql && self.preexecution_error.is_some() {
                return Err(legacy_execution_error());
            }
            if matches!(result, Ok(StatementStep::Done)) && host.autocommit() {
                if let Some(pending) = pending_wal {
                    *pending = true;
                } else {
                    self.finish_wal_step_inline(host)?;
                }
                return Ok(Step::Done);
            }
            let error = match &result {
                Ok(StatementStep::Busy(error)) | Err(error) => Some(error),
                _ => None,
            };
            let api_oom = !matches!(result, Ok(StatementStep::Row))
                && api_exit_oom(host, error);
            if !saves_sql {
                if let Err(error) = &mut result {
                    let code = execution_code.unwrap_or(error.code);
                    match code.primary() {
                        ResultCode::BUSY if code != error.code => {
                            *error = DbError::new(code, "database is locked");
                        }
                        ResultCode::BUSY | ResultCode::MISUSE => error.code = code,
                        _ => *error = legacy_execution_error(),
                    }
                }
            }
            if api_oom {
                let oom = out_of_memory();
                self.api_error = Some(oom.clone());
                host.set_api_result(oom.code, Some(&oom));
                return if saves_sql {
                    Err(oom)
                } else {
                    match result {
                        Ok(StatementStep::Done) => Ok(Step::Done),
                        Ok(StatementStep::Busy(error)) => Ok(Step::Busy(error)),
                        Err(error) if error.code.primary() == ResultCode::BUSY => {
                            Ok(Step::Busy(error))
                        }
                        Err(error) => Err(error),
                        Ok(StatementStep::Row) => unreachable!("a yielded row bypasses API exit"),
                    }
                };
            }
            match result {
                Ok(StatementStep::Row) => {
                    host.set_api_code(ResultCode::ROW);
                    return self
                        .row_mut()
                        .map(Step::Row)
                        .ok_or_else(|| misuse("missing result row"));
                }
                Ok(StatementStep::Done) => {
                    host.set_api_code(ResultCode::DONE);
                    return Ok(Step::Done);
                }
                Ok(StatementStep::Busy(error)) => {
                    if saves_sql {
                        host.set_api_result(error.code, Some(&error));
                    } else {
                        host.set_api_code(error.code);
                    }
                    return Ok(Step::Busy(error));
                }
                Err(error)
                    if saves_sql
                        && error.code == ResultCode::SCHEMA
                        && retry < MAX_SCHEMA_RETRY =>
                {
                    host.set_api_result(error.code, Some(&error));
                    let ran = !self.code.vm.is_ready() || self.listing.is_some();
                    let input = self
                        .code
                        .metadata
                        .reprepare_input(&self.code.vm)
                        .ok_or_else(|| misuse("reprepare lost saved SQL"))?;
                    let result = host
                        .reprepare(input, self.code.vm.bindings(), self.code.explain)
                        .and_then(|compiled| self.code.replace_program(compiled, host));
                    if let Err(error) = result {
                        let error = report_reprepare_error(host, error);
                        self.api_error = Some(error.clone());
                        return Err(error);
                    }
                    host.program_replaced(&self.code);
                    self.expiration = StatementExpiration::Current;
                    self.have_eqp =
                        matches!(self.code.explain, Some(ExplainMode::QueryPlan { .. }));
                    self.explain_ready = explain_ready(&self.code);
                    self.api_error = None;
                    self.preexecution_error = None;
                    self.listing = None;
                    if ran {
                        self.code.vm.suppress_statement_trace_for_restart();
                    }
                }
                Err(error) if error.code.primary() == ResultCode::BUSY => {
                    if saves_sql {
                        host.set_api_result(error.code, Some(&error));
                    } else {
                        host.set_api_code(error.code);
                    }
                    return Ok(Step::Busy(error));
                }
                Err(error) => {
                    if !saves_sql {
                        host.set_api_code(error.code);
                    } else {
                        host.set_api_result(error.code, Some(&error));
                    }
                    return Err(error);
                }
            }
        }
        unreachable!("the final step attempt does not retry")
    }

    /// Complete a successful autocommit step with the host's inline WAL handling.
    pub fn finish_wal_step_inline(&mut self, host: &mut dyn StatementHost) -> DbResult<()> {
        let failure = do_wal_callbacks(host);
        self.finish_wal_step(host, failure)
    }

    pub fn finish_wal_step(
        &mut self,
        host: &mut dyn StatementHost,
        failure: Option<ResultCode>,
    ) -> DbResult<()> {
        self.wal_error = failure;
        let saves_sql = self.code.metadata.reprepare_input(&self.code.vm).is_some();
        if failure == Some(ResultCode::IOERR_NOMEM) || api_exit_oom(host, None) {
            let oom = out_of_memory();
            self.api_error = Some(oom.clone());
            host.set_api_result(oom.code, Some(&oom));
            return if saves_sql {
                Err(oom)
            } else if failure.is_some() {
                Err(legacy_execution_error())
            } else {
                Ok(())
            };
        }
        if let Some(code) = failure {
            // A hook returns an integer status, not a statement diagnostic.
            host.set_api_code(ResultCode::ERROR);
            return Err(if saves_sql && code == ResultCode::NOMEM {
                out_of_memory()
            } else {
                legacy_execution_error()
            });
        }
        host.set_api_code(ResultCode::DONE);
        Ok(())
    }

    fn step_once(
        &mut self,
        host: &mut dyn StatementHost,
        execution_code: &mut Option<ResultCode>,
    ) -> DbResult<StatementStep> {
        if !self.busy() && !self.ready() {
            // Auto-reset discards an earlier execution error, not a reset
            // that failed to rewind the VM.
            if let Err(error) = self.reset(host) {
                if !self.ready() {
                    return Err(error);
                }
            }
        }
        if self.ready() {
            if self.expired() {
                let error = DbError::new(ResultCode::SCHEMA, "database schema has changed");
                self.preexecution_error = Some(error.clone());
                return Err(error);
            }
            self.preexecution_error = None;
            if host.active_statement_count() == 0 {
                host.interrupt_flag().store(false);
            }
            if self.sql().is_some() && host.profile_enabled() {
                self.profile_start = host.profile_clock().filter(|&time| time > 0);
            }
        }
        let result = self.save_column_oom().and_then(|()| {
            if let Some(mode) = self.code.explain {
                self.step_listing(host, mode)
            } else {
                host.enter_execution();
                let result = self
                    .code
                    .vm
                    .step_with_execution_code(host)
                    .map_err(|error| {
                        *execution_code = Some(error.code);
                        error.detail
                    })
                    .and_then(|step| match step {
                        Step::Row(_) => Ok(StatementStep::Row),
                        Step::Done => Ok(StatementStep::Done),
                        Step::Busy(error) => Ok(StatementStep::Busy(error)),
                        Step::Reprepare(error) => Err(error),
                    });
                host.leave_execution();
                result
            }
        });
        if matches!(result, Ok(StatementStep::Row)) {
            return result;
        }
        self.check_profile_callback(host);
        result
    }

    fn step_listing(
        &mut self,
        host: &mut dyn StatementHost,
        mode: ExplainMode,
    ) -> DbResult<StatementStep> {
        if self.listing.is_none() {
            match Listing::new(mode, host) {
                Ok(listing) => self.listing = Some(listing),
                Err(error) => {
                    self.api_error = Some(error.clone());
                    return Err(error);
                }
            }
        }
        let listing = self.listing.as_mut().expect("listing initialized above");
        if let Some(error) = &self.api_error {
            if error.code == ResultCode::NOMEM {
                return Err(error.clone());
            }
        }
        let mode = match mode {
            ExplainMode::QueryPlan { .. } => ExplainMode::QueryPlan {
                include_triggers: host.trigger_eqp(),
            },
            mode => mode,
        };
        let result = listing.advance(&self.code.vm, mode, host);
        self.api_error = result.as_ref().err().cloned();
        result
    }
}

enum StatementStep {
    Row,
    Busy(DbError),
    Done,
}

fn legacy_execution_error() -> DbError {
    DbError::new(ResultCode::ERROR, "SQL logic error")
}

fn explain_ready(code: &ReadyStatement) -> bool {
    let layout = code.vm.program().layout();
    code.explain.is_some()
        || layout
            .registers
            .saturating_add(if layout.cursors == 0 && layout.registers > 0 {
                1
            } else {
                layout.cursors
            })
            >= 10
}

impl Listing {
    fn new(mode: ExplainMode, host: &dyn VmHost) -> DbResult<Self> {
        let mut cells = Vec::new();
        let width = if mode == ExplainMode::Bytecode { 8 } else { 4 };
        cells.try_reserve_exact(width)?;
        cells.resize_with(width, || host.make_cell());
        Ok(Self {
            position: ListingPosition::new(),
            cells,
            on_row: false,
        })
    }

    fn advance(
        &mut self,
        vm: &VmState,
        mode: ExplainMode,
        host: &mut dyn StatementHost,
    ) -> DbResult<StatementStep> {
        self.on_row = false;
        let Some(listed) = self.position.next(vm.program(), mode, |subprogram, pc| {
            vm.listed_instruction(subprogram, pc)
        })?
        else {
            return Ok(StatementStep::Done);
        };
        if host.interrupt_flag().load() {
            return Err(DbError::new(ResultCode::INTERRUPT, "interrupted"));
        }
        let op = listed.instruction;
        let pc = listed.address;
        let p4 = crate::vdbeint::display_p4(op, |operand| host.display_p4(operand))?;
        let text = |bytes| Value::Text {
            bytes,
            encoding: Encoding::Utf8,
        };
        let operands = [op.p1, op.p2, op.p3];
        let first = if mode == ExplainMode::Bytecode {
            self.cells[0].set_int64(i64::from(pc.0));
            self.cells[1].set_text(
                Some(ByteSource::Static(op.opcode.name().as_bytes())),
                ByteLength::Exact(op.opcode.name().len()),
            )?;
            self.cells[6].set_int64(i64::from(op.p5));
            self.cells[7].set_null();
            2
        } else {
            0
        };
        for (cell, operand) in self.cells[first..].iter_mut().zip(operands) {
            cell.set_int64(i64::from(operand.as_i32()?));
        }
        self.cells[first + 3].set_value(p4.map_or(Value::Null, text));
        self.on_row = true;
        Ok(StatementStep::Row)
    }
}

fn do_wal_callbacks(host: &mut dyn StatementHost) -> Option<ResultCode> {
    let mut failure = None;
    for db in 0..host.wal_database_count() {
        let frames = host.take_wal_frames(db);
        if frames != 0 && failure.is_none() {
            failure = host.wal_callback(db, frames).err().map(|error| error.code);
        }
    }
    failure
}

fn api_exit_oom(host: &dyn StatementHost, error: Option<&DbError>) -> bool {
    error.is_some_and(|error| error.code == ResultCode::IOERR_NOMEM)
        || host
            .connection_memory()
            .is_some_and(|memory| memory.malloc_failed())
}

fn report_reprepare_error(host: &mut dyn StatementHost, error: DbError) -> DbError {
    let error = if api_exit_oom(host, Some(&error)) {
        out_of_memory()
    } else {
        error
    };
    host.set_api_result(error.code, Some(&error));
    error
}

fn set_api_result(host: &mut dyn StatementHost, result: &DbResult<()>) {
    let error = result.as_ref().err();
    host.set_api_result(error.map_or(ResultCode::OK, |error| error.code), error);
}

/// Finalized statements are no longer in the connection's registry.
pub fn vdbe_safety<T>(
    statement: Option<T>,
    id: Option<StatementId>,
    host: &mut dyn StatementHost,
) -> DbResult<T> {
    if let Some(statement) = statement {
        return Ok(statement);
    }
    let error = misuse(if id.is_some() {
        "API called with finalized prepared statement"
    } else {
        "API called with NULL prepared statement"
    });
    host.log_misuse(&error, None);
    Err(error)
}

pub fn next_statement(
    newest_first: impl IntoIterator<Item = StatementId>,
    after: Option<StatementId>,
) -> Option<StatementId> {
    let mut statements = newest_first.into_iter();
    if let Some(after) = after {
        statements.find(|&id| id == after)?;
    }
    statements.next()
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn small_integer(value: &Mem<'_>) -> bool {
    matches!(value.as_integer(), Some(0 | 1))
}

fn expire_for_removal(
    index: u32,
    value: &Mem<'_>,
    rules: &ReprepareOnBind,
    expiration: &mut StatementExpiration,
) -> DbResult<()> {
    if match rules.policy(index)? {
        BindReprepare::Any => true,
        BindReprepare::SmallInteger => small_integer(value),
        BindReprepare::None => false,
    } {
        *expiration = StatementExpiration::Immediate;
    }
    Ok(())
}

/// Clear the binding cells in place, even when execution has yielded a row.
/// The VM lends its slots; neither the connection nor the API owns a second
/// copy of the active bindings.
pub fn clear_bindings(
    bindings: &mut [Mem<'_>],
    rules: &ReprepareOnBind,
    expiration: &mut StatementExpiration,
) -> DbResult<()> {
    for (slot, value) in bindings.iter_mut().enumerate() {
        expire_for_removal(slot as u32 + 1, value, rules, expiration)?;
        value.release();
        value.set_null();
    }
    Ok(())
}

pub fn transfer_bindings<'a>(source: &mut [Mem<'a>], target: &mut [Mem<'a>]) -> DbResult<()> {
    if source.len() != target.len() {
        return Err(DbError::new(
            ResultCode::ERROR,
            "binding counts do not match",
        ));
    }
    for (source, target) in source.iter_mut().zip(target) {
        target.move_from(source);
    }
    Ok(())
}

pub struct BindingSlots<'a, 'value> {
    pub connection: ConnectionId,
    pub values: &'a mut [Mem<'value>],
    pub rules: &'a ReprepareOnBind,
    pub expiration: &'a mut StatementExpiration,
}

pub fn transfer_bindings_deprecated(
    source: BindingSlots<'_, 'static>,
    target: BindingSlots<'_, 'static>,
) -> DbResult<()> {
    if source.connection != target.connection {
        return Err(misuse("cannot transfer bindings between connections"));
    }
    transfer_bindings(source.values, target.values)?;
    for slots in [source, target] {
        for index in 1..=slots.values.len() as u32 {
            if slots.rules.policy(index)? != BindReprepare::None {
                *slots.expiration = StatementExpiration::Immediate;
                break;
            }
        }
    }
    Ok(())
}

/// Byte storage owned or lent by the API caller. A managed buffer keeps its
/// destructor after a successful bind until the cell detaches or is released.
pub enum InputBytes<'a> {
    Bytes(ByteSource<'a>),
    Managed(Vec<u8>, FuncDestructor),
}

fn set_bytes<'a>(
    cell: &mut Mem<'a>,
    input: Option<InputBytes<'a>>,
    length: ByteLength,
    encoding: Option<Encoding>,
    keep_bom: bool,
) -> DbResult<()> {
    let source = match input {
        Some(InputBytes::Managed(bytes, destructor)) => {
            return cell
                .set_owned_bytes_with_destructor(bytes, length, encoding, keep_bom, destructor);
        }
        Some(InputBytes::Bytes(source)) => Some(source),
        None => None,
    };
    if encoding == Some(Encoding::Utf8) {
        cell.set_text(source, length)
    } else {
        cell.set_str(source, length, encoding, keep_bom)
    }
}

fn text_length(length: ByteLength, encoding: Encoding) -> ByteLength {
    match length {
        ByteLength::Exact(n) if encoding != Encoding::Utf8 => ByteLength::Exact(n & !1),
        _ => length,
    }
}

#[derive(Clone, Copy)]
pub enum TextEncoding {
    Utf8,
    Utf8Terminated,
    Utf16Native,
    Utf16Le,
    Utf16Be,
}

impl TextEncoding {
    fn encoding(self) -> Encoding {
        match self {
            Self::Utf8 | Self::Utf8Terminated => Encoding::Utf8,
            Self::Utf16Native => SQLITE_UTF16NATIVE,
            Self::Utf16Le => Encoding::Utf16Le,
            Self::Utf16Be => Encoding::Utf16Be,
        }
    }
}

impl Statement {
    fn check_binding(&self, host: &mut dyn StatementHost, index: i32) -> DbResult<u32> {
        let error = if !self.ready() {
            let error = misuse("bind on a busy prepared statement");
            host.log_misuse(&error, self.sql());
            error
        } else if (1..=self.parameter_count()).contains(&(index as u32)) {
            return Ok(index as u32);
        } else {
            range("parameter index out of range")
        };
        host.set_api_result(error.code, Some(&error));
        Err(error)
    }

    fn vdbe_unbind(&mut self, host: &mut dyn StatementHost, index: i32) -> DbResult<u32> {
        let index = self.check_binding(host, index)?;
        expire_for_removal(
            index,
            &self.code.vm.bindings()[(index - 1) as usize],
            &self.code.reprepare_on_bind,
            &mut self.expiration,
        )?;
        self.code.vm.bind(index, host.make_cell())?;
        host.set_api_result(ResultCode::OK, None);
        Ok(index)
    }

    pub fn bind_null(&mut self, host: &mut dyn StatementHost, index: i32) -> DbResult<()> {
        self.vdbe_unbind(host, index).map(|_| ())
    }

    pub fn bind_int64(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        value: i64,
    ) -> DbResult<()> {
        let index = self.check_binding(host, index)?;
        let old = &self.code.vm.bindings()[(index - 1) as usize];
        if match self.code.reprepare_on_bind.policy(index)? {
            BindReprepare::None => false,
            BindReprepare::Any => old.as_integer() != Some(value),
            BindReprepare::SmallInteger => small_integer(old) != matches!(value, 0 | 1),
        } {
            self.expiration = StatementExpiration::Immediate;
        }
        let mut cell = host.make_cell();
        cell.set_int64(value);
        self.code.vm.bind(index, cell)
    }

    pub fn bind_int(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        value: i32,
    ) -> DbResult<()> {
        self.bind_int64(host, index, i64::from(value))
    }

    pub fn bind_double(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        value: f64,
    ) -> DbResult<()> {
        let index = self.vdbe_unbind(host, index)?;
        let mut cell = host.make_cell();
        cell.set_double(value);
        self.code.vm.bind(index, cell)
    }

    pub fn bind_pointer<T: Any + Send + Sync>(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        value: T,
        tag: &[u8],
        destructor: Option<FuncDestructor>,
    ) -> DbResult<()> {
        let index = self.vdbe_unbind(host, index)?;
        let mut cell = host.make_cell();
        let result = cell
            .set_pointer(value, tag, destructor)
            .and_then(|()| self.code.vm.bind(index, cell));
        set_api_result(host, &result);
        result
    }

    fn bind_bytes(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        input: impl FnOnce(usize) -> DbResult<Option<InputBytes<'static>>>,
        length: ByteLength,
        text: Option<TextEncoding>,
        keep_bom: bool,
    ) -> DbResult<()> {
        let index = self.vdbe_unbind(host, index)?;
        let mut cell = host.make_cell();
        let encoding = text.map(TextEncoding::encoding);
        let result = (|| {
            let input = input(cell.length_limit())?;
            set_bytes(&mut cell, input, length, encoding, keep_bom)?;
            if matches!(text, Some(TextEncoding::Utf8Terminated)) {
                cell.zero_terminate_if_able();
            }
            cell.change_encoding(host.register_encoding())?;
            self.code.vm.bind(index, cell)
        })();
        if result
            .as_ref()
            .is_err_and(|error| error.code == ResultCode::NOMEM)
        {
            if let Some(memory) = host.connection_memory() {
                memory.oom_fault();
            }
        }
        set_api_result(host, &result);
        result
    }

    /// Read adapter-owned bytes only after unbinding succeeds. The adapter may
    /// reject a declared length before accessing the caller's buffer.
    pub fn bind_byte_input(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        length: ByteLength,
        text: Option<TextEncoding>,
        input: impl FnOnce(usize) -> DbResult<Option<InputBytes<'static>>>,
    ) -> DbResult<()> {
        let length = text.map_or(length, |text| text_length(length, text.encoding()));
        self.bind_bytes(host, index, input, length, text, false)
    }

    /// Blob32/64 share explicit-length semantics. SQLite length limits are
    /// bounded by INT_MAX, so an unrepresentable size is still too large.
    pub fn bind_blob(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        input: Option<InputBytes<'static>>,
        length: u64,
    ) -> DbResult<()> {
        self.bind_byte_input(
            host,
            index,
            ByteLength::Exact(saturating_size(length)),
            None,
            |_| Ok(input),
        )
    }

    pub fn bind_text(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        input: Option<InputBytes<'static>>,
        length: ByteLength,
        encoding: TextEncoding,
    ) -> DbResult<()> {
        self.bind_byte_input(host, index, length, Some(encoding), |_| Ok(input))
    }

    pub fn bind_text64(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        input: Option<InputBytes<'static>>,
        length: u64,
        encoding: TextEncoding,
    ) -> DbResult<()> {
        self.bind_text(
            host,
            index,
            input,
            ByteLength::Exact(saturating_size(length)),
            encoding,
        )
    }

    pub fn bind_zeroblob(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        length: i32,
    ) -> DbResult<()> {
        let index = self.vdbe_unbind(host, index)?;
        let mut cell = host.make_cell();
        cell.set_zero_blob(i64::from(length));
        cell.change_encoding(host.register_encoding())?;
        self.code.vm.bind(index, cell)
    }

    pub fn bind_zeroblob64(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        length: u64,
    ) -> DbResult<()> {
        if length > host.make_cell().length_limit() as u64 {
            return Err(too_big());
        }
        self.bind_zeroblob(host, index, i32::try_from(length).map_err(|_| too_big())?)
    }

    pub fn bind_value(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        value: &Mem<'_>,
    ) -> DbResult<()> {
        let limit = host.make_cell().length_limit();
        let copy = |bytes: &[u8]| {
            if bytes.len() > limit {
                return Err(too_big());
            }
            copy_bytes(bytes).map(|bytes| Some(InputBytes::Bytes(ByteSource::Owned(bytes))))
        };
        match value.value_ref()? {
            ValueRef::Null | ValueRef::NoChange => self.bind_null(host, index),
            ValueRef::Integer(value) => self.bind_int64(host, index, value),
            ValueRef::Real(value) => self.bind_double(host, index, value),
            ValueRef::IntReal(value) => self.bind_double(host, index, value as f64),
            ValueRef::Blob { zero_tail, .. }
                if value.callback_value().borrowed_blob().is_none() =>
            {
                self.bind_zeroblob(
                    host,
                    index,
                    i32::try_from(zero_tail).map_err(|_| too_big())?,
                )
            }
            ValueRef::Blob { prefix, .. } => self.bind_bytes(
                host,
                index,
                |_| copy(prefix),
                ByteLength::Exact(prefix.len()),
                None,
                false,
            ),
            ValueRef::Text(bytes, encoding) => {
                let encoding = match encoding {
                    Encoding::Utf8 => TextEncoding::Utf8,
                    Encoding::Utf16Le => TextEncoding::Utf16Le,
                    Encoding::Utf16Be => TextEncoding::Utf16Be,
                };
                self.bind_bytes(
                    host,
                    index,
                    |_| copy(bytes),
                    ByteLength::Exact(bytes.len()),
                    Some(encoding),
                    true,
                )
            }
        }
    }
}

fn saturating_size(length: u64) -> usize {
    usize::try_from(length).unwrap_or(usize::MAX)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(i32)]
pub enum ValueType {
    Integer = 1,
    Float = 2,
    Text = 3,
    Blob = 4,
    Null = 5,
}

pub use crate::exec::helpers::{value_apply_affinity, value_numeric_type};

pub fn value_type(value: &Mem<'_>) -> DbResult<ValueType> {
    Ok(match value.value_ref()? {
        ValueRef::Null | ValueRef::NoChange => ValueType::Null,
        ValueRef::Integer(_) => ValueType::Integer,
        ValueRef::IntReal(_) | ValueRef::Real(_) => ValueType::Float,
        ValueRef::Text(..) => ValueType::Text,
        ValueRef::Blob { .. } => ValueType::Blob,
    })
}

pub fn value_blob<'a>(value: &'a mut Mem<'_>) -> DbResult<Option<&'a [u8]>> {
    Ok(value.value_blob()?.filter(|bytes| !bytes.is_empty()))
}

pub fn value_bytes(value: &mut Mem<'_>, encoding: Encoding) -> DbResult<usize> {
    value.value_bytes(encoding)
}

pub fn value_double(value: &mut Mem<'_>) -> DbResult<f64> {
    value.real_value()
}

pub fn value_int(value: &Mem<'_>) -> i32 {
    value.int_value() as i32
}

pub fn value_int64(value: &Mem<'_>) -> i64 {
    value.int_value()
}

pub fn value_text<'a>(value: &'a mut Mem<'_>, encoding: Encoding) -> DbResult<Option<&'a [u8]>> {
    value.value_text(encoding)
}

pub fn value_encoding(value: &Mem<'_>) -> Encoding {
    value.encoding()
}

pub fn value_subtype(value: &Mem<'_>) -> u32 {
    u32::from(value.subtype().unwrap_or(0))
}

pub fn value_frombind(value: &Mem<'_>) -> bool {
    value.is_from_bind()
}

pub fn value_nochange(value: &Mem<'_>) -> bool {
    value.is_no_change()
}

pub fn value_pointer<T: Any, R>(
    value: &Mem<'_>,
    tag: &[u8],
    access: impl FnOnce(&T) -> R,
) -> Option<R> {
    value.with_pointer(tag, access)
}

pub fn value_dup(value: Option<&Mem<'_>>) -> DbResult<Option<Mem<'static>>> {
    let Some(value) = value else { return Ok(None) };
    let mut copy = Mem::default();
    copy.copy_from(value)?;
    if copy.is_null() {
        // Drop a possible pointer payload without discarding other NULL markers.
        if !copy.is_no_change() && !copy.is_cleared_null() {
            copy.set_null();
            copy.change_encoding(value.encoding())?;
            if value.is_from_bind() {
                copy.mark_from_bind();
            }
        }
        copy.set_subtype(None);
    } else {
        copy.make_writeable()?;
    }
    Ok(Some(copy))
}

impl Statement {
    pub fn column_count(&self) -> u32 {
        match self.code.explain {
            None => self.code.vm.program().layout().result_columns,
            Some(ExplainMode::Bytecode) => 8,
            Some(ExplainMode::QueryPlan { .. }) => 4,
        }
    }

    pub fn data_count(&mut self) -> usize {
        self.row_mut().map_or(0, |row| row.len())
    }

    fn column_mem(&mut self, index: i32) -> DbResult<&mut Mem<'static>> {
        self.row_mut()
            .and_then(|row| row.get_mut(index as usize))
            .ok_or_else(|| range("column index out of range"))
    }

    /// Borrow the live result cell without converting it or changing its flags.
    pub fn borrow_column_value(&self, index: usize) -> DbResult<FunctionValue<'_>> {
        let row = match &self.listing {
            Some(listing) if listing.on_row => Some(listing.cells.as_slice()),
            Some(_) => None,
            None => self.code.vm.current_row(),
        };
        row.and_then(|row| row.get(index))
            .map(Mem::callback_value)
            .ok_or_else(|| range("column index out of range"))
    }

    fn read_column<'a, T>(
        &'a mut self,
        host: &mut dyn StatementHost,
        index: i32,
        read: impl FnOnce(&'a mut Mem<'static>) -> DbResult<T>,
    ) -> DbResult<T> {
        // Lend a live row cell, preserving its cached representations. OOM
        // is recorded separately so an error needs no second borrow of it.
        let (vm, listing, column_oom) =
            (&mut self.code.vm, &mut self.listing, &mut self.column_oom);
        let row = match listing {
            Some(listing) if listing.on_row => Some(listing.cells.as_mut_slice()),
            Some(_) => None,
            None => vm.current_row_mut(),
        };
        let result = row
            .and_then(|row| row.get_mut(index as usize))
            .ok_or_else(|| range("column index out of range"))
            .and_then(read);
        if let Err(error) = &result {
            if error.code == ResultCode::NOMEM {
                *column_oom = true;
                host.column_malloc_failure();
            } else {
                host.set_api_result(error.code, Some(error));
            }
        }
        result
    }

    pub fn column_value(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
    ) -> DbResult<&mut Mem<'static>> {
        self.column_mem(index).inspect_err(|error| {
            host.set_api_result(error.code, Some(error));
        })
    }

    pub fn column_blob(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
    ) -> DbResult<Option<&[u8]>> {
        self.read_column(host, index, value_blob)
    }

    pub fn column_text(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        encoding: Encoding,
    ) -> DbResult<Option<&[u8]>> {
        self.read_column(host, index, |value| value_text(value, encoding))
    }

    /// Like column_text, but includes the terminator in the returned slice.
    pub fn column_terminated_text(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        encoding: Encoding,
    ) -> DbResult<Option<&[u8]>> {
        self.read_column(host, index, |value| value.terminated_text(encoding))
    }

    pub fn column_bytes(
        &mut self,
        host: &mut dyn StatementHost,
        index: i32,
        encoding: Encoding,
    ) -> DbResult<usize> {
        self.read_column(host, index, |value| value_bytes(value, encoding))
    }

    pub fn column_double(&mut self, host: &mut dyn StatementHost, index: i32) -> DbResult<f64> {
        self.read_column(host, index, value_double)
    }

    pub fn column_int(&mut self, host: &mut dyn StatementHost, index: i32) -> DbResult<i32> {
        self.read_column(host, index, |value| Ok(value_int(value)))
    }

    pub fn column_int64(&mut self, host: &mut dyn StatementHost, index: i32) -> DbResult<i64> {
        self.read_column(host, index, |value| Ok(value_int64(value)))
    }

    pub fn column_type(&mut self, host: &mut dyn StatementHost, index: i32) -> DbResult<ValueType> {
        self.read_column(host, index, |value| value_type(value))
    }

    pub fn column_name(&self, index: i32, slot: ColumnNameSlot) -> Option<&[u8]> {
        let index = usize::try_from(index).ok()?;
        if let Some(mode) = self.code.explain {
            if slot != ColumnNameSlot::Name {
                return None;
            }
            return explain_column_names(mode).get(index).copied();
        }
        self.code.columns.name(index, slot)
    }

    pub fn column_name16(&self, index: i32, slot: ColumnNameSlot) -> DbResult<Option<Vec<u8>>> {
        self.column_name(index, slot)
            .map(|name| {
                let mut cell = Mem::default();
                cell.set_text(
                    Some(ByteSource::Transient(name)),
                    ByteLength::Exact(name.len()),
                )?;
                let bytes = cell
                    .value_text(SQLITE_UTF16NATIVE)?
                    .ok_or_else(|| misuse("column name conversion produced NULL"))?;
                copy_bytes(bytes)
            })
            .transpose()
    }
}

fn explain_column_names(mode: ExplainMode) -> &'static [&'static [u8]] {
    const BYTECODE: &[&[u8]] = &[
        b"addr", b"opcode", b"p1", b"p2", b"p3", b"p4", b"p5", b"comment",
    ];
    const QUERY_PLAN: &[&[u8]] = &[b"id", b"parent", b"notused", b"detail"];
    match mode {
        ExplainMode::Bytecode => BYTECODE,
        ExplainMode::QueryPlan { .. } => QUERY_PLAN,
    }
}

/// A callback-scoped result cell. The ABI layer owns foreign destructor
/// sentinels, and lends only safe sources and typed destructor guards here.
pub struct FunctionResult<'a, 'value> {
    value: &'a mut Mem<'value>,
    encoding: Encoding,
    memory: Option<&'a ConnectionMemory>,
    error: Option<ResultCode>,
    oom: bool,
}

pub enum StringResult<'a, A> {
    Copy(&'a StrAccum<A>),
    Transfer(&'a mut StrAccum<A>),
    Finish(StrAccum<A>),
}

impl<'a, 'value> FunctionResult<'a, 'value> {
    pub fn new(
        value: &'a mut Mem<'value>,
        encoding: Encoding,
        memory: Option<&'a ConnectionMemory>,
    ) -> Self {
        Self {
            value,
            encoding,
            memory,
            error: None,
            oom: false,
        }
    }

    pub fn finish(self) -> DbResult<()> {
        if self.oom {
            return Err(out_of_memory());
        }
        if let Some(code) = self.error {
            let message = self.value.value_text(Encoding::Utf8)?.unwrap_or_default();
            return Err(DbError::from_bytes(
                code,
                copy_bytes(&message[..strlen30(Some(message))])?,
            ));
        }
        Ok(())
    }

    fn capture(&mut self, result: DbResult<()>) {
        if let Err(error) = result {
            match error.code {
                ResultCode::NOMEM => self.error_nomem(),
                ResultCode::TOOBIG => self.error_toobig(),
                code => {
                    self.value.set_null();
                    self.error = Some(code);
                }
            }
        }
    }

    fn normalize(&mut self) -> DbResult<()> {
        self.value.change_encoding(self.encoding)?;
        if self.value.too_big() {
            Err(too_big())
        } else {
            Ok(())
        }
    }

    fn set_result_str_or_error(
        &mut self,
        input: Option<InputBytes<'value>>,
        length: ByteLength,
        encoding: Option<Encoding>,
    ) {
        let result =
            set_bytes(self.value, input, length, encoding, false).and_then(|()| self.normalize());
        self.capture(result);
    }

    pub fn blob(&mut self, input: Option<InputBytes<'value>>, length: u64) {
        if length > i32::MAX as u64 {
            drop(input);
            self.error_toobig();
        } else {
            self.set_result_str_or_error(input, ByteLength::Exact(length as usize), None);
        }
    }

    pub fn text(
        &mut self,
        input: Option<InputBytes<'value>>,
        length: ByteLength,
        enc: TextEncoding,
    ) {
        let encoding = enc.encoding();
        self.set_result_str_or_error(input, text_length(length, encoding), Some(encoding));
        if matches!(enc, TextEncoding::Utf8Terminated) {
            self.value.zero_terminate_if_able();
        }
    }

    pub fn text64(&mut self, input: Option<InputBytes<'value>>, length: u64, enc: TextEncoding) {
        let length = if enc.encoding() == Encoding::Utf8 {
            length
        } else {
            length & !1
        };
        if length > i32::MAX as u64 {
            drop(input);
            self.error_toobig();
        } else {
            self.text(input, ByteLength::Exact(length as usize), enc);
            self.value.zero_terminate_if_able();
        }
    }

    pub fn error_message(
        &mut self,
        input: Option<ByteSource<'value>>,
        length: ByteLength,
        encoding: Encoding,
    ) {
        self.error = Some(ResultCode::ERROR);
        let result = self.value.set_str(input, length, Some(encoding), false);
        if let Err(error) = result {
            if error.code == ResultCode::NOMEM {
                self.error_nomem();
            } else {
                self.value.set_null();
            }
        }
    }

    /// `message` is the canonical connection error string for `code`.
    pub fn error_code(&mut self, code: ResultCode, message: &'static [u8]) {
        self.error = (code != ResultCode::OK).then_some(code);
        if self.value.is_null() {
            self.set_result_str_or_error(
                Some(InputBytes::Bytes(ByteSource::Static(message))),
                ByteLength::Exact(message.len()),
                Some(Encoding::Utf8),
            );
        }
    }

    pub fn error_toobig(&mut self) {
        const MESSAGE: &[u8] = b"string or blob too big";
        self.error = Some(ResultCode::TOOBIG);
        if self
            .value
            .set_str(
                Some(ByteSource::Static(MESSAGE)),
                ByteLength::Exact(MESSAGE.len()),
                Some(Encoding::Utf8),
                false,
            )
            .is_err_and(|error| error.code == ResultCode::NOMEM)
        {
            self.error_nomem();
        }
    }

    pub fn error_nomem(&mut self) {
        self.value.set_null();
        self.oom = true;
        if let Some(memory) = self.memory {
            memory.oom_fault();
        }
    }

    pub fn int64(&mut self, value: i64) {
        self.value.set_int64(value);
    }

    pub fn int(&mut self, value: i32) {
        self.int64(i64::from(value));
    }

    pub fn int_real(&mut self) {
        self.value.retag_int_as_int_real();
    }

    pub fn double(&mut self, value: f64) {
        self.value.set_double(value);
    }

    pub fn null(&mut self) {
        self.value.set_null();
    }

    pub fn vtab_nochange(&self) -> bool {
        self.value.is_no_change()
    }

    pub fn subtype(&mut self, subtype: u32) {
        self.value.set_subtype(Some(subtype as u8));
    }

    pub fn pointer<T: Any + Send + Sync>(
        &mut self,
        value: T,
        tag: &[u8],
        destructor: Option<FuncDestructor>,
    ) {
        self.value.set_null();
        let result = self.value.set_pointer(value, tag, destructor);
        self.capture(result);
    }

    pub fn value(&mut self, source: &Mem<'_>) {
        let result = self.value.copy_from(source).and_then(|()| self.normalize());
        self.capture(result);
    }

    pub fn zeroblob64(&mut self, length: u64) -> DbResult<()> {
        if length > self.value.length_limit() as u64 {
            self.error_toobig();
            return Err(too_big());
        }
        self.value.set_value(Value::ZeroBlob(length));
        self.value.change_encoding(self.encoding)
    }

    pub fn zeroblob(&mut self, length: i32) {
        if let Err(error) = self.zeroblob64(length.max(0) as u64) {
            self.capture(Err(error));
        }
    }

    pub fn string(&mut self, source: StringResult<'_, impl AccumulatorAllocator>) {
        let result = (|| {
            match source {
                StringResult::Copy(source) => {
                    if let Some(code) = source.error() {
                        return Err(DbError::new(code, "string accumulator failed"));
                    }
                    if source.text().len() > self.value.length_limit() {
                        return Err(too_big());
                    }
                    self.value.set_text(
                        Some(ByteSource::Owned(copy_bytes(source.text())?)),
                        ByteLength::Exact(source.text().len()),
                    )?;
                }
                StringResult::Transfer(source) => self.transfer_string(source)?,
                StringResult::Finish(mut source) => self.transfer_string(&mut source)?,
            }
            self.normalize()
        })();
        self.capture(result);
    }

    fn transfer_string(
        &mut self,
        source: &mut StrAccum<impl AccumulatorAllocator>,
    ) -> DbResult<()> {
        match source.take_text()? {
            Some(text) => self.value.adopt_formatted_text(text),
            None => {
                sqlite3_str_reset(source);
                self.value
                    .set_text(Some(ByteSource::Static(b"")), ByteLength::Exact(0))
            }
        }
    }
}

pub fn reset_statement(
    statement: Option<&mut Statement>,
    host: &mut dyn StatementHost,
) -> DbResult<()> {
    statement.map_or(Ok(()), |stmt| stmt.reset(host))
}

pub fn finalize_statement(
    statement: Option<Statement>,
    host: &mut dyn StatementHost,
) -> DbResult<()> {
    statement.map_or(Ok(()), |stmt| stmt.finalize(host))
}

pub fn step_statement<'a>(
    statement: Option<&'a mut Statement>,
    id: Option<StatementId>,
    host: &mut dyn StatementHost,
) -> DbResult<Step<'a>> {
    vdbe_safety(statement, id, host)?.step(host)
}

pub struct FunctionInvocation<'a> {
    pub connection: ConnectionId,
    pub registered_data: Option<&'a (dyn Any + Send + Sync)>,
    pub aggregate_steps: u32,
}

impl FunctionInvocation<'_> {
    pub fn user_data<T: Any>(&self) -> Option<&T> {
        self.registered_data?.downcast_ref()
    }

    pub fn aggregate_count(&self) -> i32 {
        self.aggregate_steps as i32
    }
}

pub fn get_auxdata(context: &mut dyn FunctionContext, key: i32) -> Option<&mut (dyn Any + Send)> {
    if key < 0 {
        context.statement_aux_data()?.get_mut(key)
    } else {
        context.argument_aux_data()?.get_mut(key as usize)
    }
}

pub fn set_auxdata(
    context: &mut dyn FunctionContext,
    key: i32,
    value: Box<dyn Any + Send>,
) -> DbResult<()> {
    let result = if key < 0 {
        context
            .statement_aux_data()
            .ok_or_else(|| misuse("no statement auxiliary data scope"))?
            .insert(key, value)
    } else {
        context
            .argument_aux_data()
            .ok_or_else(|| misuse("no function argument auxiliary data scope"))?
            .insert(key as usize, value)
    };
    if result
        .as_ref()
        .is_err_and(|error| error.code == ResultCode::NOMEM)
    {
        context.set_error_nomem();
    }
    result
}

pub fn stmt_current_time(context: &mut dyn FunctionContext) -> i64 {
    context.stmt_current_time().unwrap_or(0)
}

struct AggregateBytes(Vec<u8>);

pub fn aggregate_context(
    context: &mut dyn FunctionContext,
    size: i32,
) -> DbResult<Option<&mut [u8]>> {
    // Reserve before borrowing the context again on error so the OOM is
    // sticky and no partially initialized aggregate state is installed.
    if context.aggregate_state().is_none() {
        if size <= 0 {
            return Ok(None);
        }
        let mut bytes = Vec::new();
        if let Err(error) = bytes.try_reserve_exact(size as usize) {
            context.set_error_nomem();
            return Err(error.into());
        }
        bytes.resize(size as usize, 0);
        *context.aggregate_state() = Some(Box::new(AggregateBytes(bytes)));
    }
    context
        .aggregate_state()
        .as_mut()
        .and_then(|state| state.downcast_mut::<AggregateBytes>())
        .map(|state| Some(state.0.as_mut_slice()))
        .ok_or_else(|| misuse("aggregate already has non-byte state"))
}

fn value_from_value_list<'a>(
    value: Option<&'a mut VirtualFilterArg<'_>>,
    first: bool,
) -> DbResult<Option<&'a mut Mem<'static>>> {
    match value {
        None => Err(misuse("missing virtual-table IN argument")),
        Some(VirtualFilterArg::Value(_)) => Err(DbError::new(
            ResultCode::ERROR,
            "argument is not an IN list",
        )),
        Some(VirtualFilterArg::InList(list)) => {
            if first {
                list.first()
            } else {
                list.advance()
            }
        }
    }
}

pub fn vtab_in_first<'a>(
    value: Option<&'a mut VirtualFilterArg<'_>>,
) -> DbResult<Option<&'a mut Mem<'static>>> {
    value_from_value_list(value, true)
}

pub fn vtab_in_next<'a>(
    value: Option<&'a mut VirtualFilterArg<'_>>,
) -> DbResult<Option<&'a mut Mem<'static>>> {
    value_from_value_list(value, false)
}

pub fn preupdate_count(event: Option<&PreUpdate<'_>>) -> u16 {
    event.map_or(0, |event| event.column_count)
}

pub fn preupdate_depth(event: Option<&PreUpdate<'_>>) -> u32 {
    event.map_or(0, |event| event.trigger_depth)
}

pub fn preupdate_blobwrite(event: Option<&PreUpdate<'_>>) -> i32 {
    event
        .and_then(|event| event.blob_write_column)
        .map_or(-1, i32::from)
}

pub fn preupdate_old<'a>(event: Option<&'a PreUpdate<'_>>, column: i32) -> DbResult<&'a Value> {
    let event = event
        .filter(|event| event.op != ChangeOp::Insert)
        .ok_or_else(|| misuse("preupdate_old requires a DELETE or UPDATE callback"))?;
    event
        .values
        .old(preupdate_column(event, column, event.old_rowid.is_none())?)
}

pub fn preupdate_new<'a>(event: Option<&'a PreUpdate<'_>>, column: i32) -> DbResult<Mem<'a>> {
    let event = event
        .filter(|event| event.op != ChangeOp::Delete)
        .ok_or_else(|| misuse("preupdate_new requires an INSERT or UPDATE callback"))?;
    event.values.new_cell(preupdate_column(
        event,
        column,
        event.op == ChangeOp::Insert && event.new_rowid.is_none(),
    )?)
}

fn preupdate_column(event: &PreUpdate<'_>, column: i32, indexed: bool) -> DbResult<u16> {
    if column >= i32::from(event.column_count) {
        if indexed {
            return Err(range("preupdate column has no indexed field"));
        }
        return Err(misuse("preupdate column exceeds table column count"));
    }
    u16::try_from(column).map_err(|_| range("preupdate column is negative"))
}

pub fn unpack_preupdate_record(info: &KeyInfo, bytes: &[u8]) -> DbResult<Vec<Value>> {
    let mut record = alloc_unpacked_record(info)?;
    record_unpack(info, bytes, &mut record)?;
    Ok(record)
}

/// The connection supplies storage-column mapping and a scoped record
/// reader. An ALTER TABLE default is evaluated only if a requested old
/// field is absent from the record.
pub struct PreUpdateColumn<'a> {
    pub old_slot: Option<u16>,
    pub new_slot: Option<u16>,
    pub real_affinity: bool,
    pub old_default: Option<&'a dyn Fn() -> DbResult<Value>>,
}

pub enum PreUpdateRow<'a> {
    Packed(&'a dyn Fn() -> DbResult<Vec<u8>>),
    UpdatedRegisters(&'a [Mem<'static>]),
    UpdatedColumns(crate::exec::transaction_cursor::UpdatedColumns<'a>),
}

pub struct PreUpdateRows<'a> {
    pub columns: &'a [PreUpdateColumn<'a>],
    pub rowid_alias: Option<u16>,
    pub old: Option<PreUpdateSide<'a>>,
    pub new: Option<PreUpdateSide<'a>>,
}

pub struct PreUpdateSide<'a> {
    source: PreUpdateRow<'a>,
    info: &'a KeyInfo,
    field_count: u16,
    column_count: u16,
    rowid: Option<i64>,
    record: OnceCell<Vec<Value>>,
    cells: OnceCell<Vec<OnceCell<Value>>>,
}

impl<'a> PreUpdateSide<'a> {
    pub fn new(
        source: PreUpdateRow<'a>,
        info: &'a KeyInfo,
        field_count: u16,
        rowid: Option<i64>,
        column_count: u16,
    ) -> Self {
        Self {
            source,
            info,
            field_count,
            column_count,
            rowid,
            record: OnceCell::new(),
            cells: OnceCell::new(),
        }
    }

    fn cache_cell(&self, column: u16) -> DbResult<&OnceCell<Value>> {
        cached(&self.cells, || {
            let count = usize::from(self.column_count);
            let mut cells = Vec::new();
            cells.try_reserve_exact(count)?;
            cells.resize_with(count, OnceCell::new);
            Ok(cells)
        })?
        .get(usize::from(column))
        .ok_or_else(|| range("preupdate column index is outside the result cache"))
    }

    fn packed(&self, read: &dyn Fn() -> DbResult<Vec<u8>>) -> DbResult<&[Value]> {
        cached(&self.record, || {
            unpack_preupdate_record(self.info, &read()?)
        })
        .map(Vec::as_slice)
    }

    fn updated_cell(&self, slot: u16) -> DbResult<Mem<'_>> {
        let source = match &self.source {
            PreUpdateRow::UpdatedRegisters(registers) => registers
                .get(usize::from(slot))
                .ok_or_else(|| range("preupdate register index is out of range"))?,
            PreUpdateRow::UpdatedColumns(columns) => columns.column(slot)?,
            PreUpdateRow::Packed(_) => return Err(misuse("preupdate row is not register-backed")),
        };
        let mut copy = source.callback_value().copy_cell()?;
        copy.expand_blob()?;
        Ok(copy)
    }

    fn column(
        &self,
        column: u16,
        slot: Option<u16>,
        rowid_alias: bool,
        real: bool,
        old: bool,
        default: Option<&dyn Fn() -> DbResult<Value>>,
    ) -> DbResult<&Value> {
        let slot = slot
            .filter(|&slot| slot < self.field_count)
            .ok_or_else(|| range("preupdate column has no stored field"))?;
        if rowid_alias {
            if !old {
                if let PreUpdateRow::Packed(read) = self.source {
                    self.packed(read)?;
                }
            }
            let rowid = self
                .rowid
                .ok_or_else(|| misuse("preupdate rowid is unavailable"))?;
            return cached(self.cache_cell(column)?, || Ok(Value::Integer(rowid)));
        }
        match self.source {
            PreUpdateRow::UpdatedRegisters(_) | PreUpdateRow::UpdatedColumns(_) => {
                cached(self.cache_cell(column)?, || {
                    self.updated_cell(slot)?.into_value()
                })
            }
            PreUpdateRow::Packed(read) => {
                let record = self.packed(read)?;
                match record.get(usize::from(slot)) {
                    Some(Value::Integer(n) | Value::IntReal(n)) if real => {
                        cached(self.cache_cell(column)?, || Ok(Value::Real(*n as f64)))
                    }
                    Some(value) => Ok(value),
                    None => match default {
                        Some(evaluate) => cached(self.cache_cell(column)?, evaluate),
                        None => Ok(&Value::Null),
                    },
                }
            }
        }
    }
}

impl PreUpdateRows<'_> {
    /// Copy the callback's new cell, preserving SQLite value metadata and
    /// keeping conversions separate from the VM register.
    pub fn new_cell(&self, column: u16) -> DbResult<Mem<'_>> {
        let side = self
            .new
            .as_ref()
            .ok_or_else(|| misuse("preupdate has no new row"))?;
        let mapping = self
            .columns
            .get(usize::from(column))
            .ok_or_else(|| misuse("column exceeds table column count"))?;
        if self.rowid_alias != Some(column) && !matches!(side.source, PreUpdateRow::Packed(_)) {
            let slot = mapping
                .new_slot
                .filter(|&slot| slot < side.field_count)
                .ok_or_else(|| range("preupdate column has no stored field"))?;
            return side.updated_cell(slot);
        }
        let value = match self.new_value(column)? {
            Value::Text { bytes, encoding } => Value::Text {
                bytes: copy_bytes(bytes)?,
                encoding: *encoding,
            },
            Value::Blob(bytes) => Value::Blob(copy_bytes(bytes)?),
            Value::BlobWithZeros { prefix, tail } => Value::BlobWithZeros {
                prefix: copy_bytes(prefix)?,
                tail: *tail,
            },
            value => value.clone(),
        };
        Ok(Mem::from_value(value, Default::default()))
    }
}

fn cached<T>(cell: &OnceCell<T>, make: impl FnOnce() -> DbResult<T>) -> DbResult<&T> {
    if let Some(value) = cell.get() {
        return Ok(value);
    }
    let value = make()?;
    cell.set(value)
        .map_err(|_| misuse("recursive preupdate value initialization"))?;
    cell.get()
        .ok_or_else(|| misuse("preupdate value was not initialized"))
}

impl PreUpdateValues for PreUpdateRows<'_> {
    fn new_cell(&self, column: u16) -> DbResult<Mem<'_>> {
        PreUpdateRows::new_cell(self, column)
    }

    fn old(&self, column: u16) -> DbResult<&Value> {
        let side = self
            .old
            .as_ref()
            .ok_or_else(|| misuse("preupdate has no old row"))?;
        let info = self
            .columns
            .get(usize::from(column))
            .ok_or_else(|| misuse("column exceeds table column count"))?;
        side.column(
            column,
            info.old_slot,
            self.rowid_alias == Some(column),
            info.real_affinity,
            true,
            info.old_default,
        )
    }

    fn new_value(&self, column: u16) -> DbResult<&Value> {
        let side = self
            .new
            .as_ref()
            .ok_or_else(|| misuse("preupdate has no new row"))?;
        let info = self
            .columns
            .get(usize::from(column))
            .ok_or_else(|| misuse("column exceeds table column count"))?;
        side.column(
            column,
            info.new_slot,
            self.rowid_alias == Some(column),
            info.real_affinity,
            false,
            None,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opcodes::Opcode;
    use crate::program::{Instruction, ProgramBuilder, ProgramLayout};
    use crate::vdbe::{
        FinalizationRun, HaltContext, HaltOutcome, LockedRun, TriggerCounters, VirtualCursorId,
    };
    use crate::vdbeaux::part_02::StatementMetadata;
    use crate::vdbeint::{ValueListCursor, PREPARE_SAVESQL};
    use core::printf::{sqlite3_str_append, sqlite3_str_new};
    use core::sqliteint::{
        ArgumentAuxDataStore, DbId, DbMask, InterruptFlag, PrepareFlags, ResultCode,
        StatementAuxDataStore, VirtualTableId,
    };
    use core::vdbemem::{ScalarInvocation, ValueSettings};
    use std::{
        cell::Cell,
        sync::{
            atomic::{AtomicUsize, Ordering},
            Arc,
        },
    };

    struct TestHost {
        interrupt: InterruptFlag,
        memory: Option<core::malloc::DbMemory>,
        depth: usize,
        clock: i64,
        events: Vec<&'static str>,
        wal: [u32; 2],
        wal_error: Option<ResultCode>,
        reprepares: usize,
        prepare_error: Option<DbError>,
        api_code: ResultCode,
        api_message: Option<Vec<u8>>,
        trigger_eqp: bool,
        abort_logs: Vec<DbError>,
        progress: Option<fn() -> bool>,
        lock_failure: Option<DbError>,
        locked: bool,
        open_cursor: Option<VirtualCursorId>,
        terminal_halts: usize,
    }

    impl Default for TestHost {
        fn default() -> Self {
            Self {
                interrupt: InterruptFlag::default(),
                memory: None,
                depth: 0,
                clock: 10,
                events: Vec::new(),
                wal: [0; 2],
                wal_error: None,
                reprepares: 0,
                prepare_error: None,
                api_code: ResultCode::OK,
                api_message: None,
                trigger_eqp: false,
                abort_logs: Vec::new(),
                progress: None,
                lock_failure: None,
                locked: false,
                open_cursor: None,
                terminal_halts: 0,
            }
        }
    }

    impl VmHost for TestHost {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }
        fn connection_memory(&self) -> Option<core::malloc::ConnectionMemory> {
            self.memory.as_ref().map(core::malloc::DbMemory::memory)
        }
        fn progress_hook(&mut self) -> Option<crate::vdbe::ProgressHook<'_>> {
            Some((std::num::NonZeroU32::MIN, self.progress.as_mut()?))
        }
        fn report_abort(&mut self, _: crate::vdbe::VmSite, error: &DbError) {
            self.abort_logs.push(error.clone());
        }
        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }
        fn publish_trigger_changes(&mut self, _: i64) {}
        fn restore_trigger_counters(&mut self, _: TriggerCounters) {}
        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }

        fn with_btree_locks(&mut self, mask: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
            assert!(mask.test(DbId::MAIN));
            if let Some(error) = &self.lock_failure {
                return Err(error.clone());
            }
            self.locked = true;
            run(self);
            self.locked = false;
            Ok(())
        }

        fn open_virtual_cursor(&mut self, table: VirtualTableId) -> DbResult<VirtualCursorId> {
            assert!(self.locked && self.open_cursor.is_none());
            let id = VirtualCursorId(u64::from(table.0));
            self.open_cursor = Some(id);
            Ok(id)
        }

        fn close_virtual_cursor_with_status(
            &mut self,
            id: VirtualCursorId,
        ) -> DbResult<ResultCode> {
            assert!(self.locked);
            assert_eq!(self.open_cursor.take(), Some(id));
            Ok(ResultCode::ERROR)
        }
    }

    impl VmFinalizationHost for TestHost {
        fn with_finalization_locks(&mut self, mask: DbMask, run: &mut FinalizationRun<'_>) {
            assert!(mask.test(DbId::MAIN) && !self.locked);
            self.locked = true;
            run(self);
            self.locked = false;
        }

        fn dispose_virtual_cursor(&mut self, _: VirtualCursorId) {
            panic!("terminal admission allows xClose to run normally");
        }

        fn discard_statement(&mut self, halt: HaltContext<'_>) -> DbResult<()> {
            assert!(self.locked && self.open_cursor.is_none());
            assert!(halt.statement_journal.is_none());
            self.terminal_halts += 1;
            Ok(())
        }
    }

    impl StatementHost for TestHost {
        fn set_api_result(&mut self, code: ResultCode, error: Option<&DbError>) {
            self.api_code = self.memory.as_mut().map_or(code, |db| db.allocator().api_exit(code));
            self.api_message = error.map(|error| error.message_bytes().to_vec());
        }
        fn set_api_code(&mut self, code: ResultCode) {
            self.api_code = code;
        }
        fn trigger_eqp(&self) -> bool {
            self.trigger_eqp
        }
        fn log_misuse(&mut self, _: &DbError, _: Option<&[u8]>) {
            self.events.push("misuse");
        }
        fn active_statement_count(&self) -> usize {
            self.depth
        }
        fn enter_execution(&mut self) {
            self.depth += 1;
        }
        fn leave_execution(&mut self) {
            self.depth -= 1;
        }
        fn profile_enabled(&self) -> bool {
            true
        }
        fn profile_clock(&mut self) -> Option<i64> {
            self.clock += 5;
            Some(self.clock)
        }
        fn legacy_profile(&mut self, sql: &[u8], elapsed_ns: i64) {
            assert_eq!(sql, b"SELECT ?");
            assert_eq!(elapsed_ns, 5_000_000);
            self.events.push("profile");
        }
        fn trace_profile(&mut self, id: StatementId, elapsed_ns: i64) {
            assert_eq!(id, StatementId(1));
            assert_eq!(elapsed_ns, 5_000_000);
            self.events.push("trace");
        }
        fn autocommit(&self) -> bool {
            true
        }
        fn wal_database_count(&self) -> usize {
            self.wal.len()
        }
        fn take_wal_frames(&mut self, index: usize) -> u32 {
            self.events.push(if index == 0 {
                "drain main"
            } else {
                "drain attached"
            });
            mem::take(&mut self.wal[index])
        }
        fn wal_callback(&mut self, _: usize, _: u32) -> DbResult<()> {
            self.events.push("wal");
            if let Some(code) = self.wal_error {
                Err(DbError::new(code, "WAL hook failed"))
            } else {
                Ok(())
            }
        }
        fn reprepare(
            &mut self,
            input: ReprepareInput<'_>,
            bindings: &[Mem<'static>],
            explain: Option<ExplainMode>,
        ) -> DbResult<PreparedCode> {
            self.reprepares += 1;
            assert_eq!(input.sql, b"SELECT ?");
            assert_eq!(bindings.len(), 1);
            if let Some(error) = &self.prepare_error {
                return Err(error.clone());
            }
            Ok(code(true, explain))
        }
        fn display_p4(&mut self, _: &P4) -> DbResult<Option<Vec<u8>>> {
            Err(misuse("test program has no host-resolved operand"))
        }
        fn column_malloc_failure(&mut self) {
            self.events.push("oom");
        }
    }

    fn code(save_sql: bool, explain: Option<ExplainMode>) -> PreparedCode {
        let mut builder = ProgramBuilder::new(ProgramLayout {
            registers: 10,
            result_columns: 1,
            parameters: 1,
            ..ProgramLayout::default()
        });
        builder.metadata.sql = Some(Arc::from(&b"SELECT ?"[..]));
        if matches!(explain, Some(ExplainMode::QueryPlan { .. })) {
            let mut op = Instruction::new(Opcode::Explain, 0, 0, 0);
            op.p4 = P4::Bytes(Arc::from(&b"SCAN CONSTANT ROW"[..]));
            builder.emit(op).unwrap();
        }
        for op in [
            Instruction::new(Opcode::Variable, 1, 1, 0),
            Instruction::new(Opcode::ResultRow, 1, 1, 0),
            Instruction::new(Opcode::Halt, 0, 0, 0),
        ] {
            builder.emit(op).unwrap();
        }
        PreparedCode {
            program: Arc::new(builder.finish().unwrap()),
            columns: Default::default(),
            variable_names: Default::default(),
            metadata: StatementMetadata::new(PrepareFlags(if save_sql {
                u32::from(PREPARE_SAVESQL)
            } else {
                0
            })),
            reprepare_on_bind: ReprepareOnBind::default(),
            uses_statement_journal: false,
            max_arguments: 0,
            explain,
        }
    }

    fn statement(host: &TestHost, save_sql: bool) -> Statement {
        Statement::new(
            StatementId(1),
            ConnectionId(5),
            code(save_sql, None).into_ready(host).unwrap(),
        )
    }

    fn error_code(result: DbResult<impl Sized>) -> ResultCode {
        result.err().expect("expected an error").code
    }

    #[test]
    fn statement_reprepares_bound_plan_and_auto_resets_after_done() {
        let mut host = TestHost::default();
        let mut stmt = statement(&host, true);
        stmt.code.reprepare_on_bind.register(1, true).unwrap();
        stmt.bind_int(&mut host, 1, 8).unwrap();
        assert!(!stmt.expired());
        stmt.bind_int(&mut host, 1, 1).unwrap();
        assert!(stmt.expired());
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(row) if row[0].int_value() == 1));
        assert!(stmt.busy());
        assert_eq!(stmt.data_count(), 1);
        assert_eq!(host.reprepares, 1);
        assert_eq!(error_code(stmt.bind_null(&mut host, 1)), ResultCode::MISUSE);
        assert_eq!(
            error_code(stmt.column_int(&mut host, -1)),
            ResultCode::RANGE
        );
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Done));
        assert_eq!(stmt.data_count(), 0);
        assert_eq!(
            host.events,
            ["misuse", "profile", "trace", "drain main", "drain attached"]
        );
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(row) if row[0].is_from_bind()));
        stmt.reset(&mut host).unwrap();
        stmt.bind_null(&mut host, 1).unwrap();
        assert_eq!(stmt.expanded_sql(1, 50).unwrap().unwrap(), b"SELECT NULL");
    }

    #[test]
    fn reset_keeps_the_reprepare_or_wal_error_and_wal_drains_all_databases() {
        let mut host = TestHost {
            wal: [4, 5],
            wal_error: Some(ResultCode::IOERR),
            api_message: Some(b"previous diagnostic".to_vec()),
            ..Default::default()
        };
        let mut stmt = statement(&host, true);
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
        assert_eq!(error_code(stmt.step(&mut host)), ResultCode::ERROR);
        assert_eq!(host.api_code, ResultCode::ERROR);
        assert_eq!(
            host.api_message.as_deref(),
            Some(&b"previous diagnostic"[..])
        );
        assert_eq!(
            host.events,
            ["profile", "trace", "drain main", "wal", "drain attached"]
        );
        assert_eq!(host.wal, [0, 0]);
        assert_eq!(error_code(stmt.reset(&mut host)), ResultCode::IOERR);
        assert_eq!(host.api_message, None);

        stmt.expiration = StatementExpiration::Immediate;
        host.prepare_error = Some(DbError::from_bytes(ResultCode::AUTH, &b"denied \xff"[..]));
        assert_eq!(error_code(stmt.step(&mut host)), ResultCode::AUTH);
        assert_eq!(
            stmt.reset(&mut host).unwrap_err().message_bytes(),
            b"denied \xff"
        );
    }

    #[test]
    fn legacy_expiration_reports_generic_step_error_but_reset_retains_schema_code() {
        let mut host = TestHost {
            api_code: ResultCode::AUTH,
            api_message: Some(b"previous diagnostic".to_vec()),
            ..Default::default()
        };
        let mut stmt = statement(&host, false);
        stmt.expiration = StatementExpiration::BeforeRestart;
        assert_eq!(error_code(stmt.step(&mut host)), ResultCode::ERROR);
        assert_eq!(host.reprepares, 0);
        assert_eq!(host.api_code, ResultCode::AUTH);
        assert_eq!(
            host.api_message.as_deref(),
            Some(&b"previous diagnostic"[..])
        );
        assert_eq!(error_code(stmt.reset(&mut host)), ResultCode::SCHEMA);
        assert_eq!(host.api_code, ResultCode::AUTH);
        assert_eq!(
            host.api_message.as_deref(),
            Some(&b"previous diagnostic"[..])
        );
        assert_eq!(error_code(stmt.step(&mut host)), ResultCode::ERROR);
        stmt.bind_int(&mut host, 1, 42).unwrap();
        assert_eq!(error_code(stmt.finalize(&mut host)), ResultCode::SCHEMA);
    }

    #[test]
    fn legacy_preexecution_reset_and_finalize_publish_sticky_oom() {
        for finalize in [false, true] {
            let mut host = TestHost {
                api_code: ResultCode::AUTH,
                memory: Some(core::malloc::DbMemory::new(
                    core::malloc::Heap::new(true),
                    Arc::default(),
                )),
                ..Default::default()
            };
            let mut stmt = statement(&host, false);
            stmt.expiration = StatementExpiration::BeforeRestart;
            assert_eq!(error_code(stmt.step(&mut host)), ResultCode::ERROR);
            assert_eq!(host.api_code, ResultCode::AUTH);
            host.connection_memory().unwrap().oom_fault();
            let result = if finalize { stmt.finalize(&mut host) } else { stmt.reset(&mut host) };
            assert_eq!(error_code(result), ResultCode::NOMEM);
            assert_eq!(host.api_code, ResultCode::NOMEM);
            assert!(!host.connection_memory().unwrap().malloc_failed());
        }
    }

    #[test]
    fn legacy_step_publishes_generic_error_until_reset_transfers_the_constraint() {
        let constraint = ResultCode(2067);
        let mut program = ProgramBuilder::new(ProgramLayout::default());
        let mut op = Instruction::new(Opcode::Halt, constraint.0, 2, 0);
        op.p4 = P4::Bytes(Arc::from(&b"UNIQUE constraint failed: t.x"[..]));
        program.emit(op).unwrap();
        let mut compiled = code(false, None);
        compiled.program = Arc::new(program.finish().unwrap());
        let mut host = TestHost {
            api_message: Some(b"previous diagnostic".to_vec()),
            ..Default::default()
        };
        let mut stmt = Statement::new(
            StatementId(1),
            ConnectionId(5),
            compiled.into_ready(&host).unwrap(),
        );

        let error = stmt.step(&mut host).err().unwrap();
        assert_eq!(error, legacy_execution_error());
        assert_eq!(host.api_code, ResultCode::ERROR);
        assert_eq!(
            host.api_message.as_deref(),
            Some(&b"previous diagnostic"[..])
        );

        let error = stmt.reset(&mut host).unwrap_err();
        assert_eq!(error.code, constraint);
        assert_eq!(error.message_bytes(), b"UNIQUE constraint failed: t.x");
        assert_eq!(host.api_code, constraint);
        assert_eq!(host.api_message.as_deref(), Some(error.message_bytes()));
    }

    #[test]
    fn finalize_closes_a_yielded_virtual_cursor_after_normal_admission_fails() {
        let mut program = ProgramBuilder::new(ProgramLayout {
            registers: 1,
            cursors: 1,
            result_columns: 1,
            ..ProgramLayout::default()
        });
        program.metadata.databases.set(DbId::MAIN);
        program.metadata.lock_mask.set(DbId::MAIN);
        let mut open = Instruction::new(Opcode::VOpen, 0, 0, 0);
        open.p4 = P4::VirtualTable(VirtualTableId(7));
        program.emit(open).unwrap();
        program
            .emit(Instruction::new(Opcode::Integer, 1, 1, 0))
            .unwrap();
        program
            .emit(Instruction::new(Opcode::ResultRow, 1, 1, 0))
            .unwrap();
        let mut compiled = code(true, None);
        compiled.program = Arc::new(program.finish().unwrap());
        let mut host = TestHost::default();
        let mut stmt = Statement::new(
            StatementId(1),
            ConnectionId(5),
            compiled.into_ready(&host).unwrap(),
        );

        assert!(matches!(stmt.step(&mut host), Ok(Step::Row(_))));
        assert_eq!(host.open_cursor, Some(VirtualCursorId(7)));
        let failure = DbError::new(ResultCode::LOCKED, "normal admission unavailable");
        host.lock_failure = Some(failure.clone());
        assert_eq!(stmt.reset(&mut host), Err(failure.clone()));
        assert_eq!(host.open_cursor, Some(VirtualCursorId(7)));
        assert!(stmt.busy());

        assert_eq!(stmt.finalize(&mut host), Err(failure));
        assert!(host.open_cursor.is_none());
        assert_eq!(host.terminal_halts, 1);
        assert!(!host.locked);
    }

    #[test]
    fn wal_ioerr_nomem_is_mapped_at_the_statement_api_boundary() {
        for (save_sql, expected_step) in [(true, ResultCode::NOMEM), (false, ResultCode::ERROR)] {
            let mut host = TestHost {
                wal: [1, 0],
                wal_error: Some(ResultCode::IOERR_NOMEM),
                ..Default::default()
            };
            let mut stmt = statement(&host, save_sql);
            assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
            assert_eq!(error_code(stmt.step(&mut host)), expected_step);
            assert_eq!(host.api_code, ResultCode::NOMEM);
            assert_eq!(error_code(stmt.reset(&mut host)), ResultCode::NOMEM);
        }
    }

    #[test]
    fn plain_wal_nomem_preserves_the_connection_diagnostic_until_reset() {
        for (save_sql, expected_step) in
            [(true, out_of_memory()), (false, legacy_execution_error())]
        {
            let mut host = TestHost {
                wal: [1, 0],
                wal_error: Some(ResultCode::NOMEM),
                api_message: Some(b"previous diagnostic".to_vec()),
                ..Default::default()
            };
            let mut stmt = statement(&host, save_sql);
            assert!(matches!(stmt.step(&mut host), Ok(Step::Row(_))));
            assert_eq!(stmt.step(&mut host).err(), Some(expected_step));
            assert_eq!(host.api_code, ResultCode::ERROR);
            assert_eq!(
                host.api_message.as_deref(),
                Some(&b"previous diagnostic"[..])
            );
            assert_eq!(error_code(stmt.reset(&mut host)), ResultCode::NOMEM);
            assert_eq!(host.api_code, ResultCode::NOMEM);
            assert_eq!(host.api_message, None);
        }
    }

    #[test]
    fn column_oom_survives_api_exit_and_is_reported_by_step_and_finalize() {
        let mut host = TestHost::default();
        let mut stmt = statement(&host, true);
        let Step::Row(row) = stmt.step(&mut host).unwrap() else {
            panic!("expected a row");
        };
        row[0].set_value(Value::ZeroBlob(u64::MAX));
        assert_eq!(
            error_code(stmt.column_blob(&mut host, 0)),
            ResultCode::NOMEM
        );
        assert_eq!(host.events, ["oom"]);
        assert_eq!(error_code(stmt.step(&mut host)), ResultCode::NOMEM);
        assert_eq!(error_code(stmt.finalize(&mut host)), ResultCode::NOMEM);
    }

    #[test]
    fn explain_reprepares_query_plan_and_does_not_run_the_program() {
        let mut host = TestHost::default();
        let mut stmt = statement(&host, true);
        stmt.explain(&mut host, 2, false).unwrap();
        assert_eq!(host.reprepares, 1);
        assert_eq!(stmt.column_count(), 4);
        assert_eq!(
            stmt.column_name(3, ColumnNameSlot::Name),
            Some(&b"detail"[..])
        );
        assert!(stmt.column_name(4, ColumnNameSlot::Name).is_none());
        assert!(stmt.column_name(0, ColumnNameSlot::DeclaredType).is_none());
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
        assert_eq!(
            stmt.column_text(&mut host, 3, Encoding::Utf8).unwrap(),
            Some(&b"SCAN CONSTANT ROW"[..])
        );
        assert_eq!(
            error_code(stmt.explain(&mut host, 0, false)),
            ResultCode::BUSY
        );
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Done));
        assert!(stmt.busy());
        assert_eq!(stmt.data_count(), 0);
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Done));
        assert_eq!(
            error_code(stmt.explain(&mut host, 0, false)),
            ResultCode::BUSY
        );
        assert_eq!(stmt.status(4, false).unwrap(), 0);
        stmt.reset(&mut host).unwrap();
        assert!(!stmt.busy());
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
    }

    #[test]
    fn failed_explain_reprepare_publishes_the_error_without_changing_the_mode() {
        let mut host = TestHost {
            prepare_error: Some(DbError::new(ResultCode::AUTH, "denied")),
            ..Default::default()
        };
        let mut stmt = statement(&host, true);
        assert_eq!(
            error_code(stmt.explain(&mut host, 2, false)),
            ResultCode::AUTH
        );
        assert_eq!(host.api_code, ResultCode::AUTH);
        assert_eq!(stmt.is_explain(), 0);
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
    }

    #[test]
    fn explain_switch_preserves_original_alias_and_lists_the_rewritten_string() {
        let mut host = TestHost {
            prepare_error: Some(DbError::new(ResultCode::AUTH, "denied")),
            ..Default::default()
        };
        let mut parse = core::sqliteint::Parse::default();
        parse.tail.explain = 1;
        let mut draft = crate::vdbeaux::part_01::VdbeBuilder::new(&mut parse, 16).unwrap();
        draft
            .set_sql(b"SELECT ?", PrepareFlags(u32::from(PREPARE_SAVESQL)))
            .unwrap();
        draft.set_num_columns(1).unwrap();
        draft
            .result_columns()
            .set_name(0, ColumnNameSlot::Name, Some(b"answer"))
            .unwrap();
        draft.code().layout.registers = 1;
        draft
            .code()
            .emit_op4(
                Opcode::String8,
                0,
                1,
                0,
                P4::Bytes(Arc::from(&b"literal"[..])),
            )
            .unwrap();
        draft.code().emit_op2(Opcode::ResultRow, 1, 1).unwrap();
        draft.code().emit_op0(Opcode::Halt).unwrap();
        let mut stmt = Statement::new(
            StatementId(1),
            ConnectionId(5),
            draft.make_ready(&host, false, false).unwrap(),
        );
        assert_eq!(stmt.column_count(), 8);
        stmt.explain(&mut host, 0, false).unwrap();
        assert_eq!(stmt.column_count(), 1);
        assert_eq!(
            stmt.column_name(0, ColumnNameSlot::Name),
            Some(&b"answer"[..])
        );
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
        stmt.reset(&mut host).unwrap();
        stmt.explain(&mut host, 1, false).unwrap();
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
        assert_eq!(
            stmt.column_text(&mut host, 1, Encoding::Utf8).unwrap(),
            Some(&b"String"[..])
        );
        assert_eq!(stmt.column_int(&mut host, 2).unwrap(), 7);
        assert_eq!(host.reprepares, 0);
    }

    #[test]
    fn query_plan_samples_trigger_listing_between_rows() {
        let mut host = TestHost {
            trigger_eqp: true,
            ..Default::default()
        };
        let mut root = ProgramBuilder::new(ProgramLayout {
            registers: 1,
            ..Default::default()
        });
        let mut child = ProgramBuilder::new(ProgramLayout::default());
        child.emit_op0(Opcode::Init).unwrap();
        child.emit_op0(Opcode::Halt).unwrap();
        let child = root
            .add_subprogram(crate::program::SubProgram {
                program: Arc::new(child.finish_subprogram().unwrap()),
                trigger: None,
            })
            .unwrap();
        root.emit_op4(Opcode::Program, 0, 0, 1, P4::SubProgram(child))
            .unwrap();
        root.emit_op4(Opcode::Explain, 5, 0, 0, P4::Bytes(Arc::from(&b"root"[..])))
            .unwrap();
        root.emit_op0(Opcode::Halt).unwrap();
        let mut code = code(
            true,
            Some(ExplainMode::QueryPlan {
                include_triggers: true,
            }),
        );
        code.program = Arc::new(root.finish().unwrap());
        let mut stmt = Statement::new(
            StatementId(1),
            ConnectionId(5),
            code.into_ready(&host).unwrap(),
        );
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
        host.trigger_eqp = false;
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Done));
        stmt.reset(&mut host).unwrap();
        host.trigger_eqp = true;
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
        assert!(matches!(stmt.step(&mut host).unwrap(), Step::Row(_)));
    }

    #[test]
    fn transferred_pointer_outlives_source_and_clear_during_row_yield_releases_it() {
        let mut host = TestHost::default();
        let mut source = statement(&host, true);
        let mut target = statement(&host, true);
        let released = Arc::new(AtomicUsize::new(0));
        let release = Arc::clone(&released);
        source
            .bind_pointer(
                &mut host,
                1,
                42,
                b"tag",
                Some(FuncDestructor::new(move || {
                    release.fetch_add(1, Ordering::SeqCst);
                })),
            )
            .unwrap();
        source.transfer_bindings_to(&mut target, false).unwrap();
        assert!(source.code.vm.bindings()[0].is_null());
        assert_eq!(released.load(Ordering::SeqCst), 0);
        assert!(matches!(target.step(&mut host).unwrap(), Step::Row(row)
                        if value_pointer(&row[0], b"tag", |value: &i32| *value) == Some(42)));
        target.clear_bindings().unwrap();
        assert_eq!(released.load(Ordering::SeqCst), 1);
        assert_eq!(
            value_pointer(
                target.column_value(&mut host, 0).unwrap(),
                b"tag",
                |v: &i32| *v
            ),
            None
        );
        target.reset(&mut host).unwrap();
    }

    #[test]
    fn binding_errors_drop_owned_input_and_zeroblob64_leaves_the_old_value() {
        let mut host = TestHost::default();
        let mut stmt = statement(&host, true);
        stmt.bind_int64(&mut host, 1, i64::MAX).unwrap();
        assert_eq!(
            error_code(stmt.bind_zeroblob64(&mut host, 1, u64::MAX)),
            ResultCode::TOOBIG
        );
        assert_eq!(stmt.code.vm.bindings()[0].as_integer(), Some(i64::MAX));
        let released = Arc::new(AtomicUsize::new(0));
        let release = Arc::clone(&released);
        let input = InputBytes::Managed(
            vec![1],
            FuncDestructor::new(move || {
                release.fetch_add(1, Ordering::SeqCst);
            }),
        );
        assert_eq!(
            error_code(stmt.bind_blob(&mut host, 1, Some(input), i32::MAX as u64)),
            ResultCode::TOOBIG
        );
        assert_eq!(released.load(Ordering::SeqCst), 1);
        assert!(stmt.code.vm.bindings()[0].is_null());
    }

    #[test]
    fn result_setters_preserve_utf16_bom_byte_lengths_and_extended_errors() {
        let mut cell = Mem::default();
        let mut result = FunctionResult::new(&mut cell, Encoding::Utf8, None);
        let input = InputBytes::Bytes(ByteSource::Static(&[0xfe, 0xff, 0, b'A', 0xff]));
        result.text64(Some(input), 5, TextEncoding::Utf16Le);
        result.finish().unwrap();
        assert_eq!(
            value_text(&mut cell, Encoding::Utf8).unwrap(),
            Some(&b"A"[..])
        );

        let mut result = FunctionResult::new(&mut cell, Encoding::Utf8, None);
        result.error_message(
            Some(ByteSource::Static(b"bad \xff")),
            ByteLength::Exact(5),
            Encoding::Utf8,
        );
        result.error_code(ResultCode::CONSTRAINT_TRIGGER, b"constraint failed");
        let error = result.finish().unwrap_err();
        assert_eq!(error.code, ResultCode::CONSTRAINT_TRIGGER);
        assert_eq!(error.message_bytes(), b"bad \xff");
        let mut result = FunctionResult::new(&mut cell, Encoding::Utf8, None);
        result.error_message(
            Some(ByteSource::Static(b"discarded")),
            ByteLength::Exact(9),
            Encoding::Utf8,
        );
        result.null();
        let error = result.finish().unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"");
        let mut result = FunctionResult::new(&mut cell, Encoding::Utf8, None);
        assert_eq!(error_code(result.zeroblob64(u64::MAX)), ResultCode::TOOBIG);
        assert_eq!(
            result.finish().unwrap_err().message_bytes(),
            b"string or blob too big"
        );
    }

    #[test]
    fn abort_publishes_an_explicit_empty_diagnostic_but_defaults_an_absent_one() {
        use core::sqliteint::{FuncDef, FunctionImplementation};
        for explicit in [true, false] {
            let mut host = TestHost {
                progress: if explicit { None } else { Some(|| true) },
                ..Default::default()
            };
            let mut build = ProgramBuilder::new(ProgramLayout {
                registers: 1,
                ..Default::default()
            });
            build.metadata.sql = Some(Arc::from(&b"SELECT ?"[..]));
            if explicit {
                let function = Arc::new(FuncDef {
                    implementation: FunctionImplementation::Scalar(Arc::new(|ctx, _| {
                        ctx.set_error(DbError::new(ResultCode::ERROR, ""));
                    })),
                    ..FuncDef::disabled(Arc::from(&b"empty_error"[..]), 0, Encoding::Utf8)
                });
                build
                    .emit_op4(
                        Opcode::Function,
                        0,
                        0,
                        1,
                        P4::FunctionCall { argc: 0, function },
                    )
                    .unwrap();
            }
            build.emit_op0(Opcode::Halt).unwrap();
            let mut prepared = code(true, None);
            prepared.program = Arc::new(build.finish().unwrap());
            let mut stmt = Statement::new(
                StatementId(1),
                ConnectionId(5),
                prepared.into_ready(&host).unwrap(),
            );
            let expected = if explicit {
                DbError::new(ResultCode::ERROR, "")
            } else {
                DbError::new(ResultCode::INTERRUPT, "interrupted")
            };
            assert_eq!(stmt.step(&mut host).err(), Some(expected.clone()));
            assert_eq!(host.abort_logs, std::slice::from_ref(&expected));
            assert_eq!(host.api_code, expected.code);
            assert_eq!(host.api_message.as_deref(), Some(expected.message_bytes()));
        }
    }

    #[test]
    fn result_string_transfer_retains_embedded_nul_and_value_dup_does_not_own_pointers() {
        let mut string = sqlite3_str_new(Some(15));
        sqlite3_str_append(&mut string, b"a\0b").unwrap();
        let mut cell = Mem::default();
        let mut result = FunctionResult::new(&mut cell, Encoding::Utf8, None);
        result.string(StringResult::Transfer(&mut string));
        result.finish().unwrap();
        assert!(string.text().is_empty());
        assert_eq!(
            value_text(&mut cell, Encoding::Utf8).unwrap(),
            Some(&b"a\0b"[..])
        );
        cell.set_pointer(7i32, b"tag", None).unwrap();
        let copy = value_dup(Some(&cell)).unwrap().unwrap();
        assert_eq!(value_type(&copy).unwrap(), ValueType::Null);
        assert_eq!(value_subtype(&copy), 0);
        assert_eq!(value_pointer(&copy, b"tag", |v: &i32| *v), None);
        assert_eq!(value_pointer(&cell, b"tag", |v: &i32| *v), Some(7));
    }

    #[test]
    fn value_dup_keeps_null_markers_but_drops_null_subtypes() {
        let mut cell = Mem::default();
        cell.set_cleared_null();
        cell.change_encoding(Encoding::Utf16Be).unwrap();
        cell.set_subtype(Some(42));
        cell.mark_from_bind();

        let copy = value_dup(Some(&cell)).unwrap().unwrap();
        assert!(copy.is_cleared_null());
        assert!(value_frombind(&copy));
        assert_eq!(value_encoding(&copy), Encoding::Utf16Be);
        assert_eq!(value_subtype(&copy), 0);
    }

    #[test]
    fn function_state_keeps_separate_auxdata_keys_and_reuses_zeroed_aggregate_context() {
        let mut stmt_data = StatementAuxDataStore::default();
        let mut args_data = ArgumentAuxDataStore::default();
        let mut out = Mem::default();
        let mut clock = || Some(1234);
        out.call_scoped_callback(
            |context, _| {
                assert!(aggregate_context(context, 0)?.is_none());
                let bytes = aggregate_context(context, 4)?.unwrap();
                assert_eq!(bytes, [0; 4]);
                bytes[1] = 18;
                assert_eq!(aggregate_context(context, 100)?.unwrap(), [0, 18, 0, 0]);
                set_auxdata(context, -1, Box::new(5i32))?;
                set_auxdata(context, 0, Box::new(6i32))?;
                assert_eq!(
                    get_auxdata(context, -1).unwrap().downcast_ref::<i32>(),
                    Some(&5)
                );
                assert_eq!(
                    get_auxdata(context, 0).unwrap().downcast_ref::<i32>(),
                    Some(&6)
                );
                assert_eq!(stmt_current_time(context), 1234);
                Ok(())
            },
            &[],
            None,
            ScalarInvocation {
                statement_aux_data: Some(&mut stmt_data),
                stmt_current_time: Some(&mut clock),
                ..Default::default()
            },
            None,
            Some(&mut args_data),
        )
        .unwrap();
    }

    #[test]
    fn preupdate_reads_old_fields_lazily_and_returns_rowid_real_and_missing_defaults() {
        let reads = Cell::new(0);
        let read = || {
            reads.set(reads.get() + 1);
            Ok(vec![3, 0, 1, 12])
        };
        let defaults = Cell::new(0);
        let default = || {
            defaults.set(defaults.get() + 1);
            Ok(Value::Integer(99))
        };
        let columns = [
            PreUpdateColumn {
                old_slot: Some(0),
                new_slot: Some(0),
                real_affinity: false,
                old_default: None,
            },
            PreUpdateColumn {
                old_slot: Some(1),
                new_slot: Some(1),
                real_affinity: true,
                old_default: None,
            },
            PreUpdateColumn {
                old_slot: Some(2),
                new_slot: Some(2),
                real_affinity: false,
                old_default: Some(&default),
            },
        ];
        let info = KeyInfo::PreUpdate {
            encoding: Encoding::Utf8,
            key_fields: 3,
        };
        let rows = PreUpdateRows {
            columns: &columns,
            rowid_alias: Some(0),
            old: Some(PreUpdateSide::new(
                PreUpdateRow::Packed(&read),
                &info,
                3,
                Some(-9),
                3,
            )),
            new: None,
        };
        let event = PreUpdate {
            op: ChangeOp::Delete,
            database: b"main",
            table: b"t",
            old_rowid: Some(-9),
            new_rowid: None,
            column_count: 3,
            trigger_depth: 1,
            blob_write_column: Some(2),
            values: &rows,
        };
        assert_eq!(preupdate_old(Some(&event), 0).unwrap(), &Value::Integer(-9));
        assert_eq!(reads.get(), 0);
        assert_eq!(preupdate_old(Some(&event), 1).unwrap(), &Value::Real(12.0));
        for _ in 0..2 {
            assert_eq!(preupdate_old(Some(&event), 2).unwrap(), &Value::Integer(99));
        }
        assert_eq!((reads.get(), defaults.get()), (1, 1));
        assert_eq!(preupdate_blobwrite(Some(&event)), 2);
        assert_eq!(
            error_code(preupdate_new(Some(&event), 0)),
            ResultCode::MISUSE
        );
        assert_eq!(
            error_code(preupdate_old(Some(&event), -1)),
            ResultCode::RANGE
        );
    }

    #[test]
    fn preupdate_copies_new_registers_without_expanding_the_live_cell() {
        let registers = [
            Mem::from_value(
                Value::BlobWithZeros {
                    prefix: vec![1, 2],
                    tail: 2,
                },
                ValueSettings::default(),
            ),
            Mem::from_value(Value::ZeroBlob(u64::MAX), ValueSettings::default()),
        ];
        let info = KeyInfo::PreUpdate {
            encoding: Encoding::Utf8,
            key_fields: 2,
        };
        let columns = [0, 1].map(|slot| PreUpdateColumn {
            old_slot: Some(slot),
            new_slot: Some(slot),
            real_affinity: false,
            old_default: None,
        });
        let rows = PreUpdateRows {
            columns: &columns,
            rowid_alias: None,
            old: None,
            new: Some(PreUpdateSide::new(
                PreUpdateRow::UpdatedRegisters(&registers),
                &info,
                2,
                Some(1),
                2,
            )),
        };
        assert_eq!(rows.new_value(0).unwrap(), &Value::Blob(vec![1, 2, 0, 0]));
        assert!(matches!(
            registers[0].value_ref().unwrap(),
            ValueRef::Blob { zero_tail: 2, .. }
        ));
        assert_eq!(error_code(rows.new_value(1)), ResultCode::NOMEM);
        assert_eq!(rows.new_value(0).unwrap(), &Value::Blob(vec![1, 2, 0, 0]));
    }

    #[test]
    fn virtual_in_accepts_only_scoped_iterators_and_rewinds_them() {
        struct List([Mem<'static>; 2], usize);
        impl ValueListCursor for List {
            fn first(&mut self) -> DbResult<Option<&mut Mem<'static>>> {
                self.1 = 1;
                Ok(self.0.first_mut())
            }
            fn next(&mut self) -> DbResult<Option<&mut Mem<'static>>> {
                let at = self.1;
                self.1 += 1;
                Ok(self.0.get_mut(at))
            }
        }
        let mut list = List(
            [
                Mem::default(),
                Mem::from_value(Value::Integer(2), ValueSettings::default()),
            ],
            0,
        );
        let mut arg = VirtualFilterArg::in_list(&mut list);
        assert!(vtab_in_first(Some(&mut arg)).unwrap().unwrap().is_null());
        assert_eq!(
            vtab_in_next(Some(&mut arg)).unwrap().unwrap().as_integer(),
            Some(2)
        );
        assert!(vtab_in_next(Some(&mut arg)).unwrap().is_none());
        assert!(vtab_in_first(Some(&mut arg)).unwrap().unwrap().is_null());
        let mut scalar = Mem::default();
        let mut arg = VirtualFilterArg::Value(&mut scalar);
        assert_eq!(error_code(vtab_in_first(Some(&mut arg))), ResultCode::ERROR);
    }
}
