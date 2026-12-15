//! Common return and abort paths for the execution spine.

use core::sqliteint::{DbError, DbId, DbResult, ResultCode};

use crate::opcodes::Opcode;
use crate::vdbe::{VmHost, VmSite};

const IOERR_CORRUPTFS: ResultCode = ResultCode(ResultCode::IOERR.0 | (33 << 8));

pub struct Progress {
    prior_steps: u32,
    steps: u64,
    next: Option<u64>,
}

impl Progress {
    pub fn new(prior_steps: u32, host: &mut dyn VmHost) -> Self {
        Self {
            prior_steps,
            steps: 0,
            next: host.progress_interval().map(|interval| {
                let interval = interval.get();
                u64::from(interval - prior_steps % interval)
            }),
        }
    }

    pub fn record_step(&mut self) {
        self.steps += 1;
    }

    pub fn check_interrupt(&mut self, host: &mut dyn VmHost) -> DbResult<()> {
        if self.is_interrupted(host) {
            Err(interrupted(None))
        } else {
            Ok(())
        }
    }

    pub(crate) fn is_interrupted(&mut self, host: &mut dyn VmHost) -> bool {
        host.interrupt_flag().load() || self.check(host)
    }

    fn check(&mut self, host: &mut dyn VmHost) -> bool {
        while let Some(next) = self.next.filter(|&next| self.steps >= next) {
            let Some((interval, interrupt)) = host.invoke_progress() else {
                break;
            };
            self.next = next.checked_add(u64::from(interval.get()));
            if interrupt {
                self.next = None;
                return true;
            }
        }
        false
    }

    /// Complete a dispatch invocation inside the B-tree lock scope. On
    /// interruption the spine must discard the pending exit and abort, keeping
    /// any diagnostic already recorded on the statement. Store the returned
    /// cumulative step count before leaving the lock scope.
    pub fn finish_execution<T>(
        mut self,
        host: &mut dyn VmHost,
        result: T,
        abort: impl FnOnce(&mut dyn VmHost, T) -> T,
    ) -> (T, u32) {
        let result = if self.check(host) {
            abort(host, result)
        } else {
            result
        };
        (result, self.prior_steps.wrapping_add(self.steps as u32))
    }
}

pub struct AbortReturn<T> {
    /// The internal execution return code, independent of the statement's
    /// detailed result (which halt can replace).
    pub code: ResultCode,
    pub outcome: T,
    pub(crate) pending: AbortEffects,
}

#[derive(Default)]
pub(crate) struct AbortEffects {
    oom_fault: bool,
    protect_transaction: bool,
    reset_schema: Option<(DbId, VmSite)>,
}

impl AbortEffects {
    pub(crate) fn merge(&mut self, later: Self) {
        self.oom_fault |= later.oom_fault;
        self.protect_transaction |= later.protect_transaction;
        self.reset_schema = later.reset_schema.or(self.reset_schema);
    }

    pub(crate) fn finish(self, host: &mut dyn VmHost) {
        if self.oom_fault {
            if let Some(memory) = host.connection_memory() {
                memory.oom_fault();
            }
        }
        if self.protect_transaction {
            host.protect_corrupt_transaction();
        }
        if let Some((db, site)) = self.reset_schema {
            if let Err(error) = host.reset_schema(db) {
                host.report_abort(site, &error);
            }
        }
    }
}

/// Run the common abort path inside the current B-tree lock scope.
/// `finalize` installs the detailed statement error and halts only if the VM
/// is still running. A BUSY return here does not itself create a continuation.
/// The callback returns false when cursor cleanup prevented host halt.
pub fn abort_execution<T>(
    host: &mut dyn VmHost,
    site: VmSite,
    error: impl Into<AbortError>,
    reset_schema_on_fault: Option<DbId>,
    finalize: impl FnOnce(&mut dyn VmHost, DbError) -> (T, bool),
) -> AbortReturn<T> {
    abort_execution_with(host, site, error, reset_schema_on_fault, |host, error| {
        report_execution_abort(host, site, &error);
        finalize(host, error)
    })
}

/// Run the same abort effects with caller-supplied reporting and finalization.
pub(crate) fn abort_execution_with<T>(
    host: &mut dyn VmHost,
    site: VmSite,
    error: impl Into<AbortError>,
    reset_schema_on_fault: Option<DbId>,
    report_and_finalize: impl FnOnce(&mut dyn VmHost, DbError) -> (T, bool),
) -> AbortReturn<T> {
    let error = prepare_error(host, error.into());
    let code = error.code;
    if code != ResultCode::IOERR_NOMEM
        && matches!(code.primary(), ResultCode::IOERR | ResultCode::CANTOPEN)
    {
        host.capture_system_error(code);
    }
    let (outcome, reached_halt) = report_and_finalize(host, error);
    // Halt must see the I/O error before the OOM fault is recorded.
    let mut pending = AbortEffects {
        oom_fault: code == ResultCode::IOERR_NOMEM,
        protect_transaction: code == ResultCode::CORRUPT,
        reset_schema: reset_schema_on_fault.map(|db| (db, site)),
    };
    if reached_halt {
        std::mem::take(&mut pending).finish(host);
    }

    AbortReturn {
        code: if code.primary() == ResultCode::BUSY {
            code
        } else {
            ResultCode::ERROR
        },
        outcome,
        pending,
    }
}

pub(crate) fn report_execution_abort(host: &mut dyn VmHost, site: VmSite, error: &DbError) {
    if should_report_abort(site, error) {
        host.report_abort(site, error);
    }
}

pub(crate) fn should_report_abort(site: VmSite, error: &DbError) -> bool {
    error.code.primary() != ResultCode::BUSY || site.opcode != Opcode::Transaction
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AbortError {
    Code(ResultCode),
    Diagnostic(DbError),
}

impl AbortError {
    pub(crate) fn code(&self) -> ResultCode {
        match self {
            Self::Code(code) => *code,
            Self::Diagnostic(error) => error.code,
        }
    }

    pub(crate) fn set_code(&mut self, code: ResultCode) {
        match self {
            Self::Code(current) => *current = code,
            Self::Diagnostic(error) => error.code = code,
        }
    }

    pub(crate) fn into_detail(self) -> DbError {
        match self {
            Self::Code(code) => DbError::new(code, ""),
            Self::Diagnostic(error) => error,
        }
    }
}

impl From<DbError> for AbortError {
    fn from(error: DbError) -> Self {
        Self::Diagnostic(error)
    }
}

impl From<ResultCode> for AbortError {
    fn from(code: ResultCode) -> Self {
        Self::Code(code)
    }
}

fn prepare_error(host: &mut dyn VmHost, error: AbortError) -> DbError {
    let mut code = error.code();
    debug_assert_ne!(code, ResultCode::OK);
    if let Some(memory) = host.connection_memory() {
        if code == ResultCode::NOMEM {
            memory.oom_fault();
        }
        if memory.malloc_failed() {
            code = ResultCode::NOMEM;
        }
    }
    if code == IOERR_CORRUPTFS {
        host.report_corrupt_filesystem();
        code = ResultCode::CORRUPT;
    }
    match error {
        AbortError::Diagnostic(mut error) => {
            error.code = code;
            error
        }
        AbortError::Code(_) if code == ResultCode::IOERR_NOMEM => DbError::new(code, ""),
        AbortError::Code(_) => DbError::new(code, default_error_message(code)),
    }
}

pub fn interrupted(previous: Option<DbError>) -> DbError {
    let mut error = previous.unwrap_or_else(|| DbError::new(ResultCode::INTERRUPT, "interrupted"));
    error.code = ResultCode::INTERRUPT;
    error
}

pub(crate) fn default_error_message(code: ResultCode) -> &'static str {
    const ABORT_ROLLBACK: ResultCode = ResultCode(ResultCode::ABORT.0 | (2 << 8));
    match code {
        ABORT_ROLLBACK => "abort due to ROLLBACK",
        ResultCode::ROW => "another row available",
        ResultCode::DONE => "no more rows available",
        _ => match code.primary() {
            ResultCode::OK => "not an error",
            ResultCode::ERROR => "SQL logic error",
            ResultCode::PERM => "access permission denied",
            ResultCode::ABORT => "query aborted",
            ResultCode::BUSY => "database is locked",
            ResultCode::LOCKED => "database table is locked",
            ResultCode::NOMEM => "out of memory",
            ResultCode::READONLY => "attempt to write a readonly database",
            ResultCode::INTERRUPT => "interrupted",
            ResultCode::IOERR => "disk I/O error",
            ResultCode::CORRUPT => "database disk image is malformed",
            ResultCode::NOTFOUND => "unknown operation",
            ResultCode::FULL => "database or disk is full",
            ResultCode::CANTOPEN => "unable to open database file",
            ResultCode::PROTOCOL => "locking protocol",
            ResultCode::SCHEMA => "database schema has changed",
            ResultCode::TOOBIG => "string or blob too big",
            ResultCode::CONSTRAINT => "constraint failed",
            ResultCode::MISMATCH => "datatype mismatch",
            ResultCode::MISUSE => "bad parameter or other API misuse",
            ResultCode::AUTH => "authorization denied",
            ResultCode::RANGE => "column index out of range",
            ResultCode::NOTADB => "file is not a database",
            ResultCode::NOTICE => "notification message",
            ResultCode::WARNING => "warning message",
            _ => "unknown error",
        },
    }
}

#[cfg(test)]
mod tests {
    use std::{
        cell::{Cell, RefCell},
        num::NonZeroU32,
        rc::Rc,
    };

    use core::malloc::{ConnectionMemory, DbMemory};
    use core::sqliteint::{ConflictAction, DbMask, InterruptFlag, Pc};

    use crate::program::{Instruction, Program, ProgramBuilder, ProgramLayout};
    use crate::vdbe::{HaltContext, HaltOutcome, LockedRun, ProgressHook, TriggerCounters};

    use super::*;

    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        CorruptFilesystem,
        SystemError(ResultCode),
        Abort(DbError),
        Halt(ResultCode, bool),
        ProtectTransaction,
        ResetSchema(DbId),
    }

    struct Hooks {
        memory: ConnectionMemory,
        events: Rc<RefCell<Vec<Event>>>,
    }

    impl Default for Hooks {
        fn default() -> Self {
            Self {
                memory: DbMemory::default().memory(),
                events: Rc::default(),
            }
        }
    }

    #[derive(Default)]
    struct Host {
        interrupt: InterruptFlag,
        hooks: Hooks,
        progress: Option<(NonZeroU32, Box<dyn FnMut() -> bool>)>,
        locked: bool,
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn connection_memory(&self) -> Option<ConnectionMemory> {
            Some(self.hooks.memory.clone())
        }

        fn capture_system_error(&mut self, code: ResultCode) {
            assert!(self.locked);
            self.hooks
                .events
                .borrow_mut()
                .push(Event::SystemError(code));
        }

        fn report_corrupt_filesystem(&mut self) {
            self.hooks
                .events
                .borrow_mut()
                .push(Event::CorruptFilesystem);
        }

        fn protect_corrupt_transaction(&mut self) {
            self.hooks
                .events
                .borrow_mut()
                .push(Event::ProtectTransaction);
        }

        fn progress_hook(&mut self) -> Option<ProgressHook<'_>> {
            let (interval, callback) = self.progress.as_mut()?;
            assert!(self.locked);
            Some((*interval, &mut **callback))
        }

        fn with_btree_locks(&mut self, mask: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
            assert!(mask.test(DbId::MAIN));
            assert!(!self.locked);
            self.locked = true;
            run(self);
            self.locked = false;
            Ok(())
        }

        fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome {
            assert!(self.locked);
            self.hooks.events.borrow_mut().push(Event::Halt(
                halt.error.map_or(ResultCode::OK, |error| error.code),
                self.hooks.memory.malloc_failed(),
            ));
            HaltOutcome::Complete
        }

        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }

        fn publish_trigger_changes(&mut self, _: i64) {
            unreachable!("exit-helper tests do not return from trigger frames");
        }

        fn restore_trigger_counters(&mut self, _counters: TriggerCounters) {}

        fn report_abort(&mut self, _site: VmSite, error: &DbError) {
            assert!(self.locked);
            self.hooks
                .events
                .borrow_mut()
                .push(Event::Abort(error.clone()));
        }

        fn reset_schema(&mut self, db: DbId) -> DbResult<()> {
            assert!(self.locked);
            self.hooks.events.borrow_mut().push(Event::ResetSchema(db));
            Ok(())
        }
    }

    fn program() -> Program {
        let mut builder = ProgramBuilder::new(ProgramLayout::default());
        builder.metadata.databases.set(DbId::MAIN);
        builder.metadata.lock_mask.set(DbId::MAIN);
        builder
            .emit(Instruction::new(Opcode::Halt, 0, 0, 0))
            .unwrap();
        builder.finish().unwrap()
    }

    fn site(opcode: Opcode) -> VmSite {
        VmSite {
            pc: Pc(0),
            opcode,
            frame_depth: 0,
        }
    }

    fn locked<T>(host: &mut Host, run: impl FnOnce(&mut dyn VmHost) -> T) -> T {
        let mut mask = DbMask::default();
        mask.set(DbId::MAIN);
        let mut run = Some(run);
        let mut result = None;
        host.with_btree_locks(mask, &mut |host| {
            result = Some(run.take().unwrap()(host));
        })
        .unwrap();
        assert!(!host.locked);
        result.unwrap()
    }

    fn halt(host: &mut dyn VmHost, program: &Program, error: DbError) -> (DbError, bool) {
        let outcome = host.finish_statement(HaltContext {
            program,
            error: Some(&error),
            action: ConflictAction::Abort,
            statement_journal: None,
            changes: 0,
        });
        assert!(matches!(outcome, HaltOutcome::Complete));
        (error, true)
    }

    fn abort(
        host: &mut Host,
        opcode: Opcode,
        error: impl Into<AbortError>,
        reset_schema: bool,
    ) -> AbortReturn<DbError> {
        let program = program();
        locked(host, |host| {
            abort_execution(
                host,
                site(opcode),
                error,
                reset_schema.then_some(DbId::TEMP),
                |host, error| halt(host, &program, error),
            )
        })
    }

    #[test]
    fn return_progress_catches_up_and_counts_steps_once_after_a_halted_error() {
        let calls = Rc::new(Cell::new(0));
        let count = Rc::clone(&calls);
        let mut host = Host {
            progress: Some((
                NonZeroU32::new(2).unwrap(),
                Box::new(move || {
                    count.set(count.get() + 1);
                    count.get() == 2
                }),
            )),
            ..Host::default()
        };
        let diagnostic = b"explicit \xff error";
        let failure = DbError::from_bytes(ResultCode::ERROR, diagnostic.as_slice());
        let program = program();
        let site = site(Opcode::Halt);
        let schema = Some(DbId::TEMP);
        let (result, steps) = locked(&mut host, |host| {
            let mut progress = Progress::new(u32::MAX - 1, host);
            for _ in 0..4 {
                progress.record_step();
            }
            let failure = abort_execution(host, site, failure, schema, |host, error| {
                halt(host, &program, error)
            });
            progress.finish_execution(host, failure, |host, previous| {
                abort_execution(
                    host,
                    site,
                    interrupted(Some(previous.outcome)),
                    schema,
                    |_, error| (error, true),
                )
            })
        });
        let error = DbError::from_bytes(ResultCode::INTERRUPT, diagnostic.as_slice());
        assert_eq!(result.code, ResultCode::ERROR);
        assert_eq!(result.outcome, error);
        assert_eq!(
            *host.hooks.events.borrow(),
            [
                Event::Abort(DbError::from_bytes(
                    ResultCode::ERROR,
                    diagnostic.as_slice()
                )),
                Event::Halt(ResultCode::ERROR, false),
                Event::ResetSchema(DbId::TEMP),
                Event::Abort(error),
                Event::ResetSchema(DbId::TEMP),
            ]
        );
        assert_eq!(calls.get(), 2);
        assert_eq!(steps, 2);
    }

    #[test]
    fn interrupting_progress_at_a_jump_is_not_called_again_at_return() {
        let calls = Rc::new(Cell::new(0));
        let count = Rc::clone(&calls);
        let mut host = Host {
            progress: Some((
                NonZeroU32::MIN,
                Box::new(move || {
                    count.set(count.get() + 1);
                    true
                }),
            )),
            ..Host::default()
        };
        let program = program();
        let site = site(Opcode::Goto);
        let (result, steps) = locked(&mut host, |host| {
            let mut progress = Progress::new(0, host);
            progress.record_step();
            progress.record_step();
            let error = progress.check_interrupt(host).unwrap_err();
            let failure = abort_execution(host, site, error, None, |host, error| {
                halt(host, &program, error)
            });
            progress.finish_execution(host, failure, |_, _| panic!("progress interrupted twice"))
        });
        assert_eq!(result.code, ResultCode::ERROR);
        assert_eq!(
            result.outcome,
            DbError::new(ResultCode::INTERRUPT, "interrupted")
        );
        assert_eq!(calls.get(), 1);
        assert_eq!(steps, 2);
    }

    #[test]
    fn return_progress_cancels_busy_retry_and_respects_sticky_oom() {
        for (oom, code, message) in [
            (false, ResultCode::INTERRUPT, "interrupted"),
            (true, ResultCode::NOMEM, "out of memory"),
        ] {
            let mut host = Host::default();
            let memory = host.hooks.memory.clone();
            host.progress = Some((
                NonZeroU32::MIN,
                Box::new(move || {
                    if oom {
                        memory.oom_fault();
                    }
                    true
                }),
            ));
            let program = program();
            let site = site(Opcode::Transaction);
            let (result, steps) = locked(&mut host, |host| {
                let mut progress = Progress::new(0, host);
                progress.record_step();
                let busy = AbortReturn {
                    code: ResultCode::BUSY,
                    outcome: DbError::new(ResultCode::BUSY, "database is locked"),
                    pending: AbortEffects::default(),
                };
                progress.finish_execution(host, busy, |host, _| {
                    abort_execution(host, site, ResultCode::INTERRUPT, None, |host, error| {
                        halt(host, &program, error)
                    })
                })
            });
            let error = DbError::new(code, message);
            assert_eq!(result.code, ResultCode::ERROR);
            assert_eq!(result.outcome, error);
            assert_eq!(
                *host.hooks.events.borrow(),
                [Event::Abort(error), Event::Halt(code, oom)]
            );
            assert_eq!(steps, 1);
        }
    }

    #[test]
    fn return_progress_uses_cumulative_steps_across_calls() {
        let calls = Rc::new(Cell::new(0));
        let count = Rc::clone(&calls);
        let mut host = Host {
            progress: Some((
                NonZeroU32::new(3).unwrap(),
                Box::new(move || {
                    count.set(count.get() + 1);
                    false
                }),
            )),
            ..Host::default()
        };
        let mut total = 1;
        for (steps, expected_calls) in [(1, 0), (4, 2)] {
            let (exit, cumulative) = locked(&mut host, |host| {
                let mut progress = Progress::new(total, host);
                for _ in 0..steps {
                    progress.record_step();
                }
                progress.finish_execution(host, ResultCode::ROW, |_, _| panic!("unexpected abort"))
            });
            assert_eq!(exit, ResultCode::ROW);
            assert_eq!(calls.get(), expected_calls);
            total = cumulative;
        }
        assert_eq!(total, 6);
    }

    #[test]
    fn abort_fills_default_diagnostics_without_overwriting_schema_busy() {
        for (error, message) in [
            (
                AbortError::Code(ResultCode::TOOBIG),
                "string or blob too big",
            ),
            (
                AbortError::Code(ResultCode::SCHEMA),
                "database schema has changed",
            ),
            (
                AbortError::Diagnostic(DbError::new(
                    ResultCode::ERROR,
                    "cannot change the schema while another statement is being prepared",
                )),
                "cannot change the schema while another statement is being prepared",
            ),
            (
                AbortError::Diagnostic(DbError::new(ResultCode::ERROR, "")),
                "",
            ),
        ] {
            let mut host = Host::default();
            let code = match &error {
                AbortError::Code(code) => *code,
                AbortError::Diagnostic(error) => error.code,
            };
            let expected = DbError::new(code, message);
            let result = abort(&mut host, Opcode::Column, error, false);
            assert_eq!(result.code, ResultCode::ERROR);
            assert_eq!(result.outcome, expected);
        }
    }

    #[test]
    fn corruption_is_remapped_before_halt_and_resets_schema_after_halt() {
        let mut host = Host::default();
        let error = DbError::new(ResultCode::CORRUPT, "database disk image is malformed");
        let result = abort(&mut host, Opcode::Column, IOERR_CORRUPTFS, true);
        assert_eq!(result.code, ResultCode::ERROR);
        assert_eq!(result.outcome, error);
        assert_eq!(
            *host.hooks.events.borrow(),
            [
                Event::CorruptFilesystem,
                Event::Abort(error),
                Event::Halt(ResultCode::CORRUPT, false),
                Event::ProtectTransaction,
                Event::ResetSchema(DbId::TEMP),
            ]
        );
    }

    #[test]
    fn ioerr_nomem_fault_is_recorded_only_after_halt_and_becomes_sticky() {
        let mut host = Host::default();
        let io_error = DbError::new(ResultCode::IOERR_NOMEM, "");
        let result = abort(&mut host, Opcode::Column, io_error.clone(), false);
        assert_eq!(result.code, ResultCode::ERROR);
        assert_eq!(result.outcome, io_error);
        assert!(host.hooks.memory.malloc_failed());
        let oom = DbError::new(ResultCode::NOMEM, "out of memory");
        let result = abort(&mut host, Opcode::Column, IOERR_CORRUPTFS, false);
        assert_eq!(result.code, ResultCode::ERROR);
        assert_eq!(result.outcome, oom);
        assert_eq!(
            *host.hooks.events.borrow(),
            [
                Event::Abort(io_error),
                Event::Halt(ResultCode::IOERR_NOMEM, false),
                Event::Abort(oom),
                Event::Halt(ResultCode::NOMEM, true),
            ]
        );
    }

    #[test]
    fn extended_io_failure_captures_system_error_before_logging_and_halt() {
        let mut host = Host::default();
        let ioerr_read = ResultCode(ResultCode::IOERR.0 | (1 << 8));
        let error = DbError::new(ioerr_read, "disk I/O error");
        let result = abort(&mut host, Opcode::Column, ioerr_read, false);
        assert_eq!(result.code, ResultCode::ERROR);
        assert_eq!(result.outcome, error);
        assert_eq!(
            *host.hooks.events.borrow(),
            [
                Event::SystemError(ioerr_read),
                Event::Abort(error),
                Event::Halt(ioerr_read, false),
            ]
        );
    }

    #[test]
    fn only_transaction_busy_suppresses_abort_logging() {
        let busy = ResultCode(517);
        let error = DbError::new(busy, "database is locked");
        let mut host = Host::default();
        for opcode in [Opcode::Transaction, Opcode::Column] {
            let result = abort(&mut host, opcode, busy, false);
            assert_eq!(result.code, busy);
            assert_eq!(result.outcome, error);
        }
        assert_eq!(
            *host.hooks.events.borrow(),
            [
                Event::Halt(busy, false),
                Event::Abort(error),
                Event::Halt(busy, false),
            ]
        );
    }

    #[test]
    fn halt_outcome_does_not_change_the_abort_return_code() {
        let mut host = Host::default();
        let error = DbError::new(ResultCode::SCHEMA, "schema changed");
        let retry = DbError::new(ResultCode::BUSY, "commit lock not available");
        let result = locked(&mut host, |host| {
            abort_execution(
                host,
                site(Opcode::Column),
                error.clone(),
                None,
                |_, failure| {
                    assert_eq!(failure, error);
                    (HaltOutcome::Retry(retry.clone()), true)
                },
            )
        });
        assert_eq!(result.code, ResultCode::ERROR);
        assert!(matches!(result.outcome, HaltOutcome::Retry(actual) if actual == retry));
    }
}
