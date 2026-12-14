use std::{
    cell::Cell,
    collections::VecDeque,
    num::NonZeroU16,
    rc::Rc,
    sync::atomic::{AtomicUsize, Ordering as AtomicOrdering},
};

use core::malloc::{ConnectionMemory, DbMemory, Heap};
use core::sqliteint::{
    ArgumentAuxData, BuiltinFunction, CollationComparator, DbMask, Encoding, FuncDef,
    FunctionImplementation, FunctionValue, InterruptFlag, KeyCollation, KeyField, KeyInfo,
    ResolvedCollation, Schema, SortFlags, Value, VirtualTableId, OPFLAG_PERMUTE,
};
use core::vdbemem::ValueSettings;

use crate::vdbeint::{IndexSorterCursor, SorterHost};
use crate::{Operand, ProgramBuilder, ProgramLayout, SubProgram, P4};

use super::*;

#[derive(Default)]
struct Host {
    interrupt: InterruptFlag,
    memory: Option<ConnectionMemory>,
    progress: Option<(NonZeroU32, Box<dyn FnMut() -> bool>)>,
    locked: bool,
    lock_scopes: usize,
    finish_once: Option<HaltOutcome>,
    deferred_halt_error_once: Option<DbError>,
    rows: usize,
    statement_traces: Vec<Vec<u8>>,
    finished: Vec<(ConflictAction, Option<ResultCode>, i64)>,
    finished_journals: Vec<Option<NonZeroU32>>,
    released_journals: Vec<NonZeroU32>,
    release_error: Option<DbError>,
    counters: TriggerCounters,
    total_changes: i64,
    counter_restores: Vec<TriggerCounters>,
    virtual_cursors: Vec<VirtualCursorId>,
    virtual_closes: Vec<(VirtualCursorId, TriggerCounters)>,
    virtual_close_status: Option<ResultCode>,
    virtual_close_setup_error: Option<DbError>,
    first_cursor_close_error: Option<DbError>,
    virtual_rowid: Option<i64>,
    sorter_opens: Vec<(Arc<KeyInfo>, Option<NonZeroU16>, usize)>,
    sorter_closes: Arc<AtomicUsize>,
    sorter_error: Option<DbError>,
    sorter_compare_error: Option<DbError>,
    sorter_close_error: Option<DbError>,
    real_sorter: bool,
    errors: Vec<(Pc, DbError)>,
    schemas: [Schema; 3],
    schema_resets: Vec<DbId>,
    internal_scalar_calls: Vec<(Vec<u8>, Vec<i64>)>,
    internal_scalar_results: VecDeque<DbResult<Option<Value>>>,
    collation_lookups: Vec<(Vec<u8>, Encoding)>,
    abort_events: Vec<AbortEvent>,
    transaction_open: bool,
    close_transaction_on_halt: bool,
    corrupt_readonly: bool,
    retained_journal: Option<NonZeroU32>,
    discarded_journals: Vec<NonZeroU32>,
}

#[derive(Debug, PartialEq, Eq)]
enum AbortEvent {
    Capture(ResultCode),
    CorruptFilesystem,
    Report(ResultCode),
    Halt(ResultCode, bool),
    ProtectTransaction,
}

impl VmHost for Host {
    fn interrupt_flag(&self) -> &InterruptFlag {
        &self.interrupt
    }

    fn connection_memory(&self) -> Option<ConnectionMemory> {
        self.memory.clone()
    }

    fn capture_system_error(&mut self, code: ResultCode) {
        assert!(!self.transaction_open || self.locked);
        self.abort_events.push(AbortEvent::Capture(code));
    }

    fn report_corrupt_filesystem(&mut self) {
        assert!(!self.transaction_open || self.locked);
        self.abort_events.push(AbortEvent::CorruptFilesystem);
    }

    fn protect_corrupt_transaction(&mut self) {
        assert!(!self.transaction_open || self.locked);
        self.abort_events.push(AbortEvent::ProtectTransaction);
        self.corrupt_readonly |= self.transaction_open;
    }

    fn progress_hook(&mut self) -> Option<ProgressHook<'_>> {
        let (interval, callback) = self.progress.as_mut()?;
        Some((*interval, &mut **callback))
    }

    fn with_btree_locks(&mut self, mask: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
        assert!(mask.test(DbId::MAIN));
        assert!(!self.locked);
        self.locked = true;
        self.lock_scopes += 1;
        run(self);
        self.locked = false;
        Ok(())
    }

    fn transaction_cursor_host(&mut self) -> DbResult<&mut dyn TransactionCursorHost> {
        assert!(self.locked);
        Ok(self)
    }

    fn sorter_host(&mut self) -> DbResult<&mut dyn SorterHost> {
        Ok(self)
    }

    fn invoke_internal_scalar(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
    ) -> DbResult<Option<Value>> {
        assert!(self.locked);
        self.internal_scalar_calls.push((
            function.name.to_vec(),
            args.iter().map(|arg| arg.int_value()).collect(),
        ));
        self.internal_scalar_results
            .pop_front()
            .expect("unexpected internal scalar call")
    }

    fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome {
        if !halt.program.metadata().lock_mask.is_empty() {
            assert!(self.locked);
        }
        self.finished.push((
            halt.action,
            halt.error.map(|error| error.code),
            halt.changes,
        ));
        self.finished_journals.push(halt.statement_journal);
        self.abort_events.push(AbortEvent::Halt(
            halt.error.map_or(ResultCode::OK, |error| error.code),
            self.memory
                .as_ref()
                .is_some_and(ConnectionMemory::malloc_failed),
        ));
        if self.close_transaction_on_halt {
            self.transaction_open = false;
        }
        self.finish_once.take().unwrap_or(HaltOutcome::Complete)
    }

    fn finalize_statement(
        &mut self,
        halt: HaltContext<'_>,
    ) -> Result<HaltOutcome, NonterminalError> {
        if let Some(error) = self.deferred_halt_error_once.take() {
            assert!(self.locked);
            assert!(self.virtual_cursors.is_empty());
            self.retained_journal = halt.statement_journal;
            return Err(NonterminalError {
                error,
                action: ConflictAction::Abort,
            });
        }
        let token = halt.statement_journal;
        let outcome = self.finish_statement(halt);
        if matches!(outcome, HaltOutcome::Retry(_) | HaltOutcome::RetryWithMessage(_)) {
            self.retained_journal = token;
        }
        Ok(outcome)
    }

    fn release_statement_journal(&mut self, token: NonZeroU32) -> DbResult<()> {
        self.released_journals.push(token);
        self.release_error.take().map_or(Ok(()), Err)
    }

    fn schema(&self, db: DbId) -> DbResult<&Schema> {
        self.schemas
            .get(db.index())
            .ok_or_else(|| invalid("unknown database"))
    }

    fn reset_schema(&mut self, db: DbId) -> DbResult<()> {
        self.schema_resets.push(db);
        Ok(())
    }

    fn resolve_collation(
        &mut self,
        name: &[u8],
        encoding: Encoding,
    ) -> DbResult<ResolvedCollation<'_>> {
        self.collation_lookups.push((name.to_vec(), encoding));
        let compare: &CollationComparator = match name {
            b"ascending" => &<[u8]>::cmp,
            b"descending" => &|left, right| right.cmp(left),
            _ => {
                return Err(DbError::new(
                    ResultCode::ERROR_MISSING_COLLSEQ,
                    "no such collation sequence",
                ))
            }
        };
        Ok(ResolvedCollation {
            name: &self.collation_lookups.last().unwrap().0,
            encoding,
            aligned: false,
            compare,
        })
    }

    fn trigger_counters(&self) -> TriggerCounters {
        self.counters
    }

    fn publish_trigger_changes(&mut self, changes: i64) {
        self.counters.changes = changes;
        self.total_changes = self.total_changes.wrapping_add(changes);
    }

    fn restore_trigger_counters(&mut self, counters: TriggerCounters) {
        self.counter_restores.push(counters);
        self.counters = counters;
    }

    fn open_virtual_cursor(&mut self, table: VirtualTableId) -> DbResult<VirtualCursorId> {
        let id = VirtualCursorId(u64::from(table.0));
        assert!(!self.virtual_cursors.contains(&id));
        self.virtual_cursors.push(id);
        Ok(id)
    }

    fn close_virtual_cursor_with_status(
        &mut self,
        cursor: VirtualCursorId,
    ) -> DbResult<ResultCode> {
        if cursor == VirtualCursorId(7) {
            if let Some(error) = self.first_cursor_close_error.take() {
                return Err(error);
            }
        }
        if let Some(error) = &self.virtual_close_setup_error {
            return Err(error.clone());
        }
        let index = self
            .virtual_cursors
            .iter()
            .position(|&open| open == cursor)
            .expect("cursor must still be open");
        self.virtual_cursors.swap_remove(index);
        self.virtual_closes.push((cursor, self.counters));
        Ok(self.virtual_close_status.unwrap_or(ResultCode::OK))
    }

    fn virtual_rowid(&mut self, cursor: VirtualCursorId) -> DbResult<i64> {
        assert!(self.virtual_cursors.contains(&cursor));
        Ok(self.virtual_rowid.take().expect("unexpected xRowid call"))
    }

    fn trace(&mut self, event: Trace<'_>) {
        match event {
            Trace::Row(_) => self.rows += 1,
            Trace::Statement(sql) => self.statement_traces.push(sql.to_vec()),
        }
    }

    fn report_abort(&mut self, site: VmSite, error: &DbError) {
        self.abort_events.push(AbortEvent::Report(error.code));
        self.errors.push((site.pc, error.clone()));
    }
}

impl VmFinalizationHost for Host {
    fn with_finalization_locks(&mut self, mask: DbMask, run: &mut FinalizationRun<'_>) {
        assert!(mask.test(DbId::MAIN));
        assert!(!self.locked);
        self.locked = true;
        run(self);
        self.locked = false;
    }

    fn dispose_virtual_cursor(&mut self, cursor: VirtualCursorId) {
        assert!(self.locked);
        self.virtual_close_setup_error = None;
        self.close_virtual_cursor_with_status(cursor).unwrap();
    }

    fn discard_statement(&mut self, halt: HaltContext<'_>) -> DbResult<()> {
        assert!(self.locked && self.virtual_cursors.is_empty());
        assert_eq!(halt.action, ConflictAction::Abort);
        assert_eq!(halt.statement_journal, self.retained_journal.take());
        self.discarded_journals.extend(halt.statement_journal);
        Ok(())
    }
}

impl TransactionCursorHost for Host {}

impl SorterHost for Host {
    fn open_sorter(
        &mut self,
        key: Arc<KeyInfo>,
        stable_prefix: Option<NonZeroU16>,
    ) -> DbResult<Box<dyn IndexSorterCursor>> {
        self.sorter_opens.push((
            Arc::clone(&key),
            stable_prefix,
            self.sorter_closes.load(AtomicOrdering::Relaxed),
        ));
        if let Some(error) = self.sorter_error.take() {
            return Err(error);
        }
        if self.real_sorter {
            use crate::vdbesort::{SorterConfig, VdbeSorter};
            use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

            return Ok(Box::new(VdbeSorter::new(
                key,
                stable_prefix,
                SorterConfig {
                    temp_in_memory: true,
                    ..SorterConfig::default()
                },
                Arc::new(UnixVfs::new(b"vm-sorter-test", LockingStyle::None)),
                None,
            )?));
        }
        Ok(Box::new(TestSorter {
            closes: Arc::clone(&self.sorter_closes),
            compare_error: self.sorter_compare_error.take(),
            close_error: self.sorter_close_error.take(),
        }))
    }
}

struct TestSorter {
    closes: Arc<AtomicUsize>,
    compare_error: Option<DbError>,
    close_error: Option<DbError>,
}

impl SorterCursor for TestSorter {
    fn write(&mut self, _: &Mem<'_>) -> DbResult<()> {
        panic!("unexpected sorter write")
    }

    fn rewind(&mut self) -> DbResult<bool> {
        assert!(self.compare_error.is_some(), "unexpected sorter rewind");
        Ok(true)
    }

    fn next(&mut self) -> DbResult<bool> {
        panic!("unexpected sorter advance")
    }

    fn row_key(&mut self, _: &mut Mem<'_>) -> DbResult<()> {
        panic!("unexpected sorter key read")
    }

    fn reset(&mut self) {
        panic!("unexpected sorter reset")
    }

    fn close(self: Box<Self>) -> DbResult<()> {
        self.closes.fetch_add(1, AtomicOrdering::Relaxed);
        self.close_error.map_or(Ok(()), Err)
    }
}

impl IndexSorterCursor for TestSorter {
    fn compare_prefix(&mut self, _: &Mem<'_>, _: NonZeroU16) -> DbResult<Ordering> {
        Err(self
            .compare_error
            .take()
            .expect("unexpected sorter comparison"))
    }
}

fn builder(layout: ProgramLayout, ops: &[(Opcode, i32, i32, i32)]) -> ProgramBuilder {
    let mut builder = ProgramBuilder::new(layout);
    for &(opcode, p1, p2, p3) in ops {
        builder.emit(Instruction::new(opcode, p1, p2, p3)).unwrap();
    }
    builder
}

fn scalar_layout() -> ProgramLayout {
    ProgramLayout {
        registers: 1,
        result_columns: 1,
        ..ProgramLayout::default()
    }
}

fn row_value(vm: &mut VmState, host: &mut Host) -> i64 {
    let Step::Row(row) = vm.step(host).unwrap() else {
        panic!("expected a row");
    };
    assert_eq!(row.len(), 1);
    row[0].int_value()
}

fn collation(name: &[u8], encoding: Encoding) -> P4 {
    P4::Collation {
        name: Arc::from(name),
        encoding,
    }
}

fn compare_function() -> Arc<FuncDef> {
    Arc::new(FuncDef::builtin(
        Arc::from(&b"compare"[..]),
        -1,
        BuiltinFunction::Volatile {
            needs_collation: true,
        },
        FunctionImplementation::Scalar(Arc::new(|ctx, args| {
            let coll = ctx.collation().expect("expected the call site's collation");
            let left = args[0].int_value().to_be_bytes();
            let right = args[1].int_value().to_be_bytes();
            ctx.set_result(Value::Integer((coll.compare)(&left, &right) as i64));
        })),
    ))
}

#[test]
fn scalar_callbacks_borrow_only_their_own_collation() {
    use Opcode::*;
    let layout = ProgramLayout {
        registers: 6,
        result_columns: 4,
        ..ProgramLayout::default()
    };
    let mut build = builder(
        layout,
        &[
            (Integer, 9, 1, 0),
            (Integer, 2, 5, 0),
            (Integer, 7, 6, 0),
            (CollSeq, 1, 0, 0),
            (Function, 0, 5, 2),
            (Goto, 0, 7, 0),
            (CollSeq, 0, 0, 0),
            (PureFunc, 0, 5, 3),
            (CollSeq, 0, 0, 0),
            (Function, 0, 0, 4),
            (ResultRow, 1, 4, 0),
            (Halt, 0, 0, 0),
        ],
    );
    let compare = compare_function();
    for (pc, p4) in [
        (3, collation(b"descending", Encoding::Utf8)),
        (6, collation(b"ascending", Encoding::Utf16Le)),
        (8, collation(b"unused", Encoding::Utf8)),
        (
            4,
            P4::FunctionCall {
                function: compare.clone(),
                argc: 2,
            },
        ),
        (
            7,
            P4::FunctionCall {
                function: compare,
                argc: 2,
            },
        ),
        (
            9,
            P4::Function(Arc::new(FuncDef::builtin(
                Arc::from(&b"no_collation"[..]),
                0,
                BuiltinFunction::Volatile {
                    needs_collation: false,
                },
                FunctionImplementation::Scalar(Arc::new(|ctx, _| {
                    assert!(ctx.collation().is_none());
                    ctx.set_result(Value::Integer(1));
                })),
            ))),
        ),
    ] {
        build.instruction_mut(Pc(pc)).unwrap().p4 = p4;
    }

    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    let Step::Row(row) = vm.step(&mut host).unwrap() else {
        panic!("expected scalar results");
    };
    assert_eq!(
        row.iter().map(Mem::int_value).collect::<Vec<_>>(),
        [0, 1, -1, 1]
    );
    assert_eq!(
        host.collation_lookups,
        [
            (b"descending".to_vec(), Encoding::Utf8),
            (b"ascending".to_vec(), Encoding::Utf16Le),
        ]
    );
    assert!(matches!(vm.step(&mut host).unwrap(), Step::Done));
}

#[test]
fn internal_scalars_use_the_admitted_host_or_delegate_to_the_callback() {
    use Opcode::*;
    let mut build = builder(
        ProgramLayout {
            registers: 6,
            result_columns: 4,
            ..ProgramLayout::default()
        },
        &[
            (Integer, 71, 5, 0),
            (Integer, 23, 6, 0),
            (Integer, -1, 2, 0),
            (Function, 0, 5, 1),
            (PureFunc, 0, 0, 2),
            (Function, 0, 5, 3),
            (Function, 0, 5, 4),
            (ResultRow, 1, 4, 0),
            (Halt, 0, 0, 0),
        ],
    );
    build.metadata.lock_mask.set(DbId::MAIN);
    let handled = FunctionImplementation::Scalar(Arc::new(|_, _| {
        panic!("handled internal scalars must not call the registered callback");
    }));
    let fallback = FunctionImplementation::Scalar(Arc::new(|ctx, args| {
        ctx.set_result(Value::Integer(args[0].int_value() - args[1].int_value()));
    }));
    for (pc, name, arity, flavor, implementation) in [
        (
            3,
            &b"host_text"[..],
            2,
            BuiltinFunction::Internal,
            handled.clone(),
        ),
        (4, &b"host_null"[..], 0, BuiltinFunction::Internal, handled),
        (
            5,
            &b"fallback"[..],
            2,
            BuiltinFunction::Internal,
            fallback.clone(),
        ),
        (
            6,
            &b"ordinary"[..],
            2,
            BuiltinFunction::Volatile {
                needs_collation: false,
            },
            fallback,
        ),
    ] {
        build.instruction_mut(Pc(pc)).unwrap().p4 = P4::Function(Arc::new(FuncDef::builtin(
            Arc::from(name),
            arity,
            flavor,
            implementation,
        )));
    }

    let mut host = Host {
        internal_scalar_results: [
            Ok(Some(Value::Text {
                bytes: vec![0, b'o', 0, b'k'],
                encoding: Encoding::Utf16Be,
            })),
            Ok(Some(Value::Null)),
            Ok(None),
        ]
        .into(),
        ..Host::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    let Step::Row(row) = vm.step(&mut host).unwrap() else {
        panic!("expected scalar results");
    };
    assert_eq!(row[0].cached_text(), Some((&b"ok"[..], Encoding::Utf8)));
    assert!(row[1].is_null());
    assert_eq!(row[2].as_integer(), Some(48));
    assert_eq!(row[3].as_integer(), Some(48));
    assert_eq!(
        host.internal_scalar_calls,
        [
            (b"host_text".to_vec(), vec![71, 23]),
            (b"host_null".to_vec(), vec![]),
            (b"fallback".to_vec(), vec![71, 23]),
        ]
    );
    assert!(!host.locked);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
}

#[test]
fn internal_scalar_errors_abort_at_the_call() {
    let mut build = builder(scalar_layout(), &[(Opcode::Function, 0, 0, 1)]);
    build.metadata.lock_mask.set(DbId::MAIN);
    build.instruction_mut(Pc(0)).unwrap().p4 = P4::Function(Arc::new(FuncDef::builtin(
        Arc::from(&b"host_error"[..]),
        0,
        BuiltinFunction::Internal,
        FunctionImplementation::Scalar(Arc::new(|_, _| panic!("must not fall back on error"))),
    )));
    let program = Arc::new(build.finish().unwrap());
    let host_error = DbError::new(ResultCode::CONSTRAINT_TRIGGER, "internal scalar failed");
    for (result, expected) in [
        (Err(host_error.clone()), host_error),
        (
            Ok(Some(Value::ZeroBlob(128))),
            DbError::new(ResultCode::TOOBIG, "string or blob too big"),
        ),
    ] {
        let mut host = Host {
            internal_scalar_results: [result].into(),
            ..Host::default()
        };
        let mut vm = VmState::new(program.clone(), &host).unwrap();
        *vm.register_mut(Register(1)).unwrap() = Mem::new(ValueSettings {
            length_limit: 64,
            ..ValueSettings::default()
        });
        assert_eq!(vm.step(&mut host).err(), Some(expected.clone()));
        assert_eq!(host.errors, [(Pc(0), expected)]);
        assert!(!host.locked);
    }
}

#[test]
fn scalar_collation_errors_abort_at_the_call() {
    use Opcode::*;
    for (preceding_opcode, expected, lookups) in [
        (Noop, ResultCode::INTERNAL, 0),
        (CollSeq, ResultCode::ERROR_MISSING_COLLSEQ, 1),
    ] {
        let mut build = builder(
            ProgramLayout {
                registers: 3,
                ..ProgramLayout::default()
            },
            &[
                (CollSeq, 0, 0, 0),
                (preceding_opcode, 0, 0, 0),
                (Function, 0, 1, 3),
            ],
        );
        build.instruction_mut(Pc(0)).unwrap().p4 = collation(b"ascending", Encoding::Utf8);
        build.instruction_mut(Pc(1)).unwrap().p4 = collation(b"missing", Encoding::Utf8);
        build.instruction_mut(Pc(2)).unwrap().p4 = P4::FunctionCall {
            function: compare_function(),
            argc: 2,
        };

        let mut host = Host::default();
        let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
        let error = vm.step(&mut host).err().unwrap();
        assert_eq!(error.code, expected);
        assert_eq!(host.collation_lookups.len(), lookups);
        assert_eq!(host.errors[0].0, Pc(2));
    }
}

#[test]
fn aggregate_step_uses_collation_and_updates_the_skip_register() {
    use Opcode::*;
    let mut build = builder(
        ProgramLayout {
            registers: 3,
            ..scalar_layout()
        },
        &[
            (Integer, 9, 2, 0),
            (CollSeq, 1, 0, 0),
            (AggStep, 0, 2, 3),
            (ResultRow, 1, 1, 0),
            (CollSeq, 1, 0, 0),
            (AggStep1, 0, 2, 3),
            (ResultRow, 1, 1, 0),
            (Halt, 0, 0, 0),
        ],
    );
    let function = Arc::new(FuncDef::builtin(
        Arc::from(&b"skip"[..]),
        1,
        BuiltinFunction::Aggregate {
            needs_collation: true,
            flags: 0,
        },
        FunctionImplementation::Aggregate {
            step: Arc::new(|ctx, args| {
                let coll = ctx.collation().expect("expected the step's collation");
                if (coll.compare)(&args[0].int_value().to_be_bytes(), &0i64.to_be_bytes()).is_lt() {
                    ctx.skip_accumulator_load();
                }
            }),
            finalize: Arc::new(|_| {}),
            window: None,
        },
    ));
    for (pc, name) in [(1, &b"descending"[..]), (4, &b"ascending"[..])] {
        build.instruction_mut(Pc(pc)).unwrap().p4 = collation(name, Encoding::Utf8);
        let step = build.instruction_mut(Pc(pc + 1)).unwrap();
        step.p4 = P4::Function(function.clone());
        step.p5 = 1;
    }

    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    assert_eq!(row_value(&mut vm, &mut host), 1);
    assert_eq!(row_value(&mut vm, &mut host), 0);
    assert!(matches!(vm.step(&mut host).unwrap(), Step::Done));
}

fn busy_snapshot() -> DbError {
    DbError::new(ResultCode(517), "busy snapshot")
}

fn commit_busy() -> DbError {
    DbError::new(ResultCode::BUSY, "database is locked")
}

fn advance_at(vm: &mut VmState, host: &mut Host, flow: Flow, entry: Pc) -> Option<Exit> {
    let site = vm.site();
    let mut progress = Progress::new(vm.vm_steps(), host);
    progress.record_step();
    vm.advance(flow, host, site, &mut progress, entry).unwrap()
}

fn enter_frame(vm: &mut VmState, host: &mut Host, child: Arc<Program>, ignore: Option<Pc>) {
    let pc = vm.frame.pc;
    assert!(advance_at(
        vm,
        host,
        Flow::EnterFrame {
            program: child,
            ignore
        },
        pc
    )
    .is_none());
}

fn open_virtual_cursor(vm: &mut VmState, host: &mut Host, table: u32) -> VirtualCursorId {
    let table = VirtualTableId(table);
    let cursor = host.open_virtual_cursor(table).unwrap();
    *vm.cursor_slot(CursorId(0)).unwrap() = Some(CursorSlot {
        cursor: VmCursor::Virtual { table, cursor },
        null_row: false,
        sequence: 0,
        execution: CursorExecution::default(),
    });
    cursor
}

#[test]
fn labels_and_relative_jumps_freeze_to_validated_addresses() {
    use Opcode::*;
    let mut build = builder(scalar_layout(), &[(Init, 0, 0, 0)]);
    let end = build.new_label().unwrap();
    build.instruction_mut(Pc(0)).unwrap().p2 = Operand::Label(end);
    let start = build
        .emit_relative(&[(Goto, 0, 1, 0), (Halt, 0, 0, 0)])
        .unwrap();
    assert_eq!(start, Pc(1));
    build.resolve_label(end).unwrap();
    assert!(build.resolve_label(end).is_err());
    let program = build.finish().unwrap();
    assert_eq!(program.instructions()[0].p2, Operand::Address(Pc(3)));
    assert_eq!(program.instructions()[1].p2, Operand::Address(Pc(2)));

    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(vm.vm_steps(), 2);

    let mut unresolved = builder(scalar_layout(), &[(Goto, 0, 1, 0), (Halt, 0, 0, 0)]);
    let label = unresolved.new_label().unwrap();
    unresolved.instruction_mut(Pc(0)).unwrap().p2 = Operand::Label(label);
    assert!(unresolved.finish().is_err());
    assert!(builder(scalar_layout(), &[(Integer, 0, 2, 0)])
        .finish()
        .is_err());
}

#[test]
fn gosub_returns_after_the_call_and_optional_return_falls_through() {
    use Opcode::*;
    let program = builder(
        ProgramLayout {
            registers: 2,
            ..scalar_layout()
        },
        &[
            (Return, 1, 0, 1),
            (Gosub, 1, 4, 0),
            (ResultRow, 2, 1, 0),
            (Halt, 0, 0, 0),
            (Integer, 42, 2, 0),
            (Return, 1, 4, 0),
        ],
    )
    .finish()
    .unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    assert_eq!(row_value(&mut vm, &mut host), 42);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
}

#[test]
fn end_coroutine_uses_each_callers_yield_target_even_after_exhaustion() {
    use Opcode::*;
    let program = builder(
        ProgramLayout {
            registers: 2,
            ..scalar_layout()
        },
        &[
            (InitCoroutine, 1, 5, 1),
            (Integer, 7, 2, 0),
            (Yield, 1, 0, 0),
            (Integer, 9, 2, 0),
            (EndCoroutine, 1, 0, 0),
            (Yield, 1, 8, 0),
            (ResultRow, 2, 1, 0),
            (Goto, 0, 5, 0),
            (ResultRow, 2, 1, 0),
            (Yield, 1, 11, 0),
            (Integer, -1, 2, 0),
            (ResultRow, 2, 1, 0),
            (Halt, 0, 0, 0),
        ],
    )
    .finish()
    .unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    assert_eq!(row_value(&mut vm, &mut host), 7);
    assert_eq!(row_value(&mut vm, &mut host), 9);
    assert_eq!(row_value(&mut vm, &mut host), 9);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
}

#[test]
fn freeze_checks_integer_and_typed_operands_against_opcode_roles() {
    use Opcode::*;
    let layout = ProgramLayout {
        cursors: 1,
        ..scalar_layout()
    };
    for (opcode, p1, p2, p3) in [
        (OpenPseudo, 99, 0, 0),
        (OpenPseudo, 0, 2, 0),
        (OpenDup, 0, 1, 0),
        (DeferredSeek, 0, 0, 1),
        (IfNullRow, 0, 1, 2),
        (InitCoroutine, 2, 0, 1),
        (InitCoroutine, 1, 0, 2),
        (Column, 0, 0, 2),
        (IsType, -1, 1, 2),
    ] {
        assert!(
            builder(layout, &[(opcode, p1, p2, p3), (Halt, 0, 0, 0)])
                .finish()
                .is_err(),
            "{opcode:?} accepted an out-of-range operand"
        );
    }
    let mut bad_cursor = builder(layout, &[(OpenPseudo, 0, 0, 0)]);
    bad_cursor.instruction_mut(Pc(0)).unwrap().p1 = Operand::Cursor(CursorId(1));
    assert!(bad_cursor.finish().is_err());

    let mut bad_register = builder(layout, &[(OpenPseudo, 0, 0, 0)]);
    bad_register.instruction_mut(Pc(0)).unwrap().p2 = Operand::Cursor(CursorId(0));
    assert!(bad_register.finish().is_err());

    let mut valid = builder(
        layout,
        &[
            (OpenPseudo, 0, -1, 1),
            (OpenPseudo, 0, 1, 1),
            (IsType, -1, 1, 1),
            (InitCoroutine, 1, 0, 0),
        ],
    );
    let entry = valid.new_label().unwrap();
    valid.instruction_mut(Pc(3)).unwrap().p3 = Operand::Label(entry);
    valid.resolve_label(entry).unwrap();
    valid.emit(Instruction::new(Halt, 0, 0, 0)).unwrap();
    assert_eq!(
        valid.finish().unwrap().instructions()[3].p3,
        Operand::Address(Pc(4))
    );
    assert!(builder(ProgramLayout::default(), &[(OpenPseudo, 99, 0, 0)])
        .finish()
        .is_err());
}

#[test]
fn freeze_checks_entire_register_spans() {
    use Opcode::*;
    let layout = ProgramLayout {
        registers: 4,
        ..ProgramLayout::default()
    };
    for (opcode, p1, p2, p3, valid) in [
        (Copy, 1, 4, 0, true),
        (Copy, 1, 4, 1, false),
        (Copy, 4, 1, 1, false),
        (Copy, 1, 2, -1, false),
        (Copy, 1, 4, i32::MAX, false),
        (Move, 1, 3, 2, true),
        (Move, 1, 4, 2, false),
        (Move, 1, 3, 0, false),
        (Compare, 1, 3, 2, true),
        (Compare, 1, 3, 3, false),
        (Affinity, 3, 2, 0, true),
        (TypeCheck, 4, 2, 0, false),
        (MakeRecord, 3, 3, 1, false),
        (ReleaseReg, 4, 2, 0, false),
        (VUpdate, 0, 2, 4, false),
        (IntegrityCk, 1, 2, 4, false),
    ] {
        assert_eq!(
            builder(layout, &[(opcode, p1, p2, p3)]).finish().is_ok(),
            valid,
            "{opcode:?} {p1} {p2} {p3}"
        );
    }
}

#[test]
fn freeze_checks_register_spans_from_extended_operands() {
    use Opcode::*;
    let layout = ProgramLayout {
        registers: 4,
        cursors: 1,
        ..ProgramLayout::default()
    };
    let variadic = Arc::new(FuncDef::disabled(Arc::from(&b"f"[..]), -1, Encoding::Utf8));
    for first in [3, 4] {
        for (opcode, p2, p3, p4, p5) in [
            (Found, 1, first, P4::Int32(2), 0),
            (AggStep, first, 1, P4::None, 2),
            (
                Function,
                first,
                1,
                P4::FunctionCall {
                    function: variadic.clone(),
                    argc: 2,
                },
                0,
            ),
        ] {
            let mut build = builder(layout, &[(opcode, 0, p2, p3), (Halt, 0, 0, 0)]);
            let op = build.instruction_mut(Pc(0)).unwrap();
            op.p4 = p4;
            op.p5 = p5;
            assert_eq!(build.finish().is_ok(), first == 3, "{opcode:?} r{first}");
        }
    }
}

#[test]
fn freeze_uses_permuted_compare_offsets_and_rejects_overflow() {
    use Opcode::*;
    let layout = ProgramLayout {
        registers: 4,
        ..ProgramLayout::default()
    };
    for (first, last_offset, valid) in [(2, 2, true), (3, 2, false), (1, u32::MAX, false)] {
        let mut build = builder(layout, &[(Permutation, 0, 0, 0), (Compare, first, 1, 2)]);
        build.instruction_mut(Pc(0)).unwrap().p4 = P4::IntArray(Arc::from([2, 0, last_offset]));
        build.instruction_mut(Pc(1)).unwrap().p5 = u16::from(OPFLAG_PERMUTE);
        assert_eq!(build.finish().is_ok(), valid);
    }
}

#[test]
fn freeze_distinguishes_zero_only_and_nonpositive_register_sentinels() {
    use Opcode::*;
    let layout = ProgramLayout {
        registers: 4,
        cursors: 1,
        ..ProgramLayout::default()
    };
    for (first, compare, valid) in [(3, 0, true), (3, 4, true), (3, -1, false), (4, 0, false)] {
        let mut build = builder(layout, &[(IdxDelete, 0, first, compare)]);
        build.instruction_mut(Pc(0)).unwrap().p5 = 2;
        assert_eq!(build.finish().is_ok(), valid, "IdxDelete {first} {compare}");
    }
    assert!(builder(layout, &[(OpenPseudo, 0, -1, 0)]).finish().is_ok());
}

#[test]
fn freeze_checks_vacuum_registers_and_variable_parameter_indexes() {
    use Opcode::*;
    let layout = ProgramLayout {
        registers: 4,
        parameters: 1,
        cursors: 1,
        ..ProgramLayout::default()
    };
    for (opcode, p1, p2, valid) in [
        (Vacuum, 0, -1, false),
        (Vacuum, 0, 0, true),
        (Vacuum, 0, 1, true),
        (Vacuum, 0, 4, true),
        (Vacuum, 0, 5, false),
        (Variable, -1, 1, false),
        (Variable, 0, 1, false),
        (Variable, 1, 1, true),
        (Variable, 2, 1, false),
    ] {
        assert_eq!(
            builder(layout, &[(opcode, p1, p2, 0)]).finish().is_ok(),
            valid,
            "{opcode:?} {p1} {p2}"
        );
    }
}

#[test]
fn new_rowid_register_bounds_are_checked_when_installing_the_root_program() {
    use Opcode::*;
    let root = ProgramLayout {
        registers: 4,
        cursors: 1,
        ..ProgramLayout::default()
    };
    let child = ProgramLayout {
        registers: 1,
        ..root
    };
    let host = Host::default();
    assert!(builder(child, &[(NewRowid, 0, 1, -1)]).finish().is_err());
    let original = Arc::new(builder(root, &[(Halt, 0, 0, 0)]).finish().unwrap());
    let mut vm = VmState::new(original, &host).unwrap();
    for (p3, valid) in [(0, true), (1, true), (4, true), (5, false)] {
        let program = builder(root, &[(NewRowid, 0, 1, p3)]).finish();
        assert_eq!(program.is_ok(), valid, "root P3={p3}");

        let mut build = builder(root, &[(Halt, 0, 0, 0)]);
        build
            .add_subprogram(SubProgram {
                program: Arc::new(
                    builder(child, &[(NewRowid, 0, 1, p3)])
                        .finish_subprogram()
                        .unwrap(),
                ),
                trigger: None,
            })
            .unwrap();
        let program = build.finish();
        assert_eq!(program.is_ok(), valid, "child P3={p3}");
        if let Ok(program) = program {
            vm.replace_program(Arc::new(program), &host).unwrap();
        }
    }
}

#[test]
fn nested_new_rowid_registers_use_the_root_not_the_parent_layout() {
    use Opcode::*;
    let layout = |registers| ProgramLayout {
        registers,
        cursors: 1,
        ..ProgramLayout::default()
    };
    let freeze = |registers, op| {
        Arc::new(
            builder(layout(registers), &[op])
                .finish_subprogram()
                .unwrap(),
        )
    };
    let mut host = Host::default();
    let root = builder(layout(4), &[(Halt, 0, 0, 0)]).finish().unwrap();
    let mut vm = VmState::new(Arc::new(root), &host).unwrap();
    let parent = freeze(1, (Halt, 0, 0, 0));
    enter_frame(&mut vm, &mut host, parent.clone(), None);

    let site = vm.site();
    let mut progress = Progress::new(vm.vm_steps(), &mut host);
    progress.record_step();
    let rejected = vm.advance(
        Flow::EnterFrame {
            program: freeze(5, (NewRowid, 0, 1, 5)),
            ignore: None,
        },
        &mut host,
        site,
        &mut progress,
        site.pc,
    );
    assert!(matches!(rejected, Err(error) if error.code == ResultCode::INTERNAL));
    assert!(Arc::ptr_eq(&vm.frame.program, &parent));

    enter_frame(&mut vm, &mut host, freeze(1, (NewRowid, 0, 1, 4)), None);
}

#[test]
fn row_resume_and_once_generations_do_not_modify_the_shared_program() {
    use Opcode::*;
    let program = Arc::new(
        builder(
            scalar_layout(),
            &[
                (Init, 0, 1, 0),
                (Once, 0, 4, 0),
                (Integer, 42, 1, 0),
                (Goto, 0, 1, 0),
                (ResultRow, 1, 1, 0),
                (Halt, 0, 0, 0),
            ],
        )
        .finish()
        .unwrap(),
    );
    let mut host = Host::default();
    let mut first = VmState::new(program.clone(), &host).unwrap();
    let mut second = VmState::new(program.clone(), &host).unwrap();

    assert!(!first.has_active_instruction_rewrite());
    assert_eq!(row_value(&mut first, &mut host), 42);
    assert!(!first.has_active_instruction_rewrite());
    assert!(!second.has_active_instruction_rewrite());
    assert_eq!(row_value(&mut second, &mut host), 42);
    assert_eq!(first.vm_steps(), 6);
    assert!(matches!(first.step(&mut host), Ok(Step::Done)));
    first.reset(&mut host).unwrap();
    assert_eq!(row_value(&mut first, &mut host), 42);
    assert_eq!(first.run_count(), 2);
    assert_eq!(program.instructions()[0].p1, Operand::Int(0));
    assert_eq!(program.instructions()[1].p1, Operand::Int(0));

    assert!(matches!(first.step(&mut host), Ok(Step::Done)));
    first.reset(&mut host).unwrap();
    let mut init = first.active_instruction(Pc(0)).unwrap().clone();
    init.p1 = Operand::Int(host.once_reset_threshold());
    first.rewrite_active_instruction(init).unwrap();
    first.frame.pc = Pc(1);
    let mut once = first.active_instruction(Pc(1)).unwrap().clone();
    once.p1 = Operand::Int(1);
    first.rewrite_active_instruction(once).unwrap();
    assert!(first.has_active_instruction_rewrite());
    first.frame.pc = Pc(0);
    assert_eq!(row_value(&mut first, &mut host), 42);
}

#[test]
fn current_row_borrows_live_registers_only_while_yielded() {
    use Opcode::*;
    let program = builder(
        ProgramLayout {
            registers: 3,
            result_columns: 2,
            ..ProgramLayout::default()
        },
        &[
            (Integer, 10, 1, 0),
            (Integer, 20, 2, 0),
            (Integer, 30, 3, 0),
            (ResultRow, 2, 2, 0),
            (ResultRow, 1, 2, 0),
            (Halt, 0, 0, 0),
        ],
    )
    .finish()
    .unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    assert!(vm.current_row_mut().is_none());

    let Step::Row(row) = vm.step(&mut host).unwrap() else {
        panic!("expected the first row");
    };
    row[0].set_int64(21);
    let row = vm.current_row_mut().unwrap();
    assert_eq!(row.iter().map(Mem::int_value).collect::<Vec<_>>(), [21, 30]);
    row[0].set_int64(22);

    let Step::Row(row) = vm.step(&mut host).unwrap() else {
        panic!("expected the second row");
    };
    assert_eq!(row.iter().map(Mem::int_value).collect::<Vec<_>>(), [10, 22]);
    let row = vm.current_row_mut().unwrap();
    assert_eq!(row.iter().map(Mem::int_value).collect::<Vec<_>>(), [10, 22]);

    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert!(vm.current_row_mut().is_none());
    vm.reset(&mut host).unwrap();
    assert!(matches!(vm.step(&mut host), Ok(Step::Row(_))));
    assert!(vm.current_row_mut().is_some());
    vm.reset(&mut host).unwrap();
    assert!(vm.current_row_mut().is_none());
}

#[test]
fn resuming_after_a_row_clears_execution_scratch() {
    use Opcode::*;
    let program = builder(
        scalar_layout(),
        &[(Integer, 42, 1, 0), (ResultRow, 1, 1, 0)],
    )
    .finish()
    .unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    let initial_generation = vm.cache_generation();
    assert_eq!(row_value(&mut vm, &mut host), 42);
    assert_ne!(vm.cache_generation(), initial_generation);
    *vm.comparison_mut() = Some(Ordering::Less);
    vm.with_function_frame(|_, _, _, time| *time = Some(1));
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(*vm.comparison_mut(), None);
    vm.with_function_frame(|_, _, _, time| assert_eq!(*time, None));
    vm.reset(&mut host).unwrap();
    assert_eq!(vm.cache_generation(), initial_generation);
}

#[test]
fn column_oom_is_reported_on_step_or_reset_without_dispatching_again() {
    use Opcode::*;
    let mut build = builder(
        scalar_layout(),
        &[
            (Integer, 42, 1, 0),
            (ResultRow, 1, 1, 0),
            (ResultRow, 1, 1, 0),
        ],
    );
    build.metadata.databases.set(DbId::MAIN);
    build.metadata.lock_mask.set(DbId::MAIN);
    let program = Arc::new(build.finish().unwrap());
    let oom = DbError::new(ResultCode::NOMEM, "out of memory");

    for reset_first in [false, true] {
        let mut memory = DbMemory::default();
        let mut host = Host {
            memory: Some(memory.memory()),
            ..Host::default()
        };
        let mut vm = VmState::new(Arc::clone(&program), &host).unwrap();
        assert_eq!(vm.record_column_oom().unwrap_err().code, ResultCode::MISUSE);
        assert_eq!(row_value(&mut vm, &mut host), 42);
        vm.record_column_oom().unwrap();
        assert!(host.finished.is_empty());

        if !reset_first {
            vm.statement_time = Some(123);
            vm.comparison = Some(Ordering::Less);
            vm.reset_schema_on_fault = Some(DbId::MAIN);
            host.interrupt.store(true);
            assert_eq!(vm.step(&mut host).err(), Some(oom.clone()));
            assert!(memory.memory().malloc_failed());
            assert_eq!(
                memory.allocator().api_exit(ResultCode::OK),
                ResultCode::NOMEM
            );
            host.interrupt.store(false);
            assert_eq!(vm.statement_time, Some(123));
            assert_eq!(vm.comparison, None);
            assert!(host.schema_resets.is_empty());
            assert_eq!(host.errors, [(Pc(0), oom.clone())]);
            assert_eq!(vm.record_column_oom().unwrap_err().code, ResultCode::MISUSE);
        }

        assert_eq!(vm.reset(&mut host), Err(oom.clone()));
        assert!(vm.is_ready());
        assert_eq!(vm.vm_steps(), 2);
        assert_eq!(host.rows, 1);
        assert_eq!(
            host.finished,
            [(ConflictAction::Abort, Some(ResultCode::NOMEM), 0)]
        );
        assert_eq!(host.lock_scopes, 2);
        assert_eq!(row_value(&mut vm, &mut host), 42);
    }
}

#[test]
fn argument_auxdata_is_discarded_with_its_own_frame() {
    use Opcode::*;

    struct DropCount(Arc<AtomicUsize>);
    impl Drop for DropCount {
        fn drop(&mut self) {
            self.0.fetch_add(1, AtomicOrdering::Relaxed);
        }
    }

    let mut host = Host::default();
    let root = builder(
        scalar_layout(),
        &[(Noop, 0, 0, 0), (ResultRow, 1, 1, 0), (Halt, 0, 0, 0)],
    )
    .finish()
    .unwrap();
    let child = builder(ProgramLayout::default(), &[(Halt, 0, 0, 0)])
        .finish()
        .unwrap();
    let mut vm = VmState::new(Arc::new(root), &host).unwrap();
    let root_drops = Arc::new(AtomicUsize::new(0));
    let child_drops = Arc::new(AtomicUsize::new(0));
    let cache_argument = |vm: &mut VmState, drops: &Arc<AtomicUsize>| {
        vm.with_function_frame(|frame, _, args, _| {
            assert!(args.is_empty());
            let mut entry = ArgumentAuxDataStore::default();
            entry.insert(0, Box::new(DropCount(drops.clone()))).unwrap();
            args.push((frame.pc, entry));
        });
    };
    cache_argument(&mut vm, &root_drops);
    enter_frame(&mut vm, &mut host, Arc::new(child), None);
    cache_argument(&mut vm, &child_drops);

    assert!(matches!(vm.step(&mut host), Ok(Step::Row(_))));
    assert_eq!(child_drops.load(AtomicOrdering::Relaxed), 1);
    assert_eq!(root_drops.load(AtomicOrdering::Relaxed), 0);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(root_drops.load(AtomicOrdering::Relaxed), 1);
}

#[test]
fn statement_trace_is_suppressed_only_for_the_internal_write_format() {
    use Opcode::*;
    let sql = &b"-- nested statement"[..];
    let mut build = builder(
        ProgramLayout {
            cursors: 1,
            ..ProgramLayout::default()
        },
        &[
            (OpenWrite, 0, 2, 0),
            (Trace, i32::MAX, 2, 0),
            (Halt, 0, 0, 0),
        ],
    );
    build.instruction_mut(Pc(1)).unwrap().p4 = P4::Bytes(Arc::from(sql));
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    for (format, traced) in [(254, false), (4, true)] {
        host.schemas[0].file_format = format;
        assert!(advance_at(&mut vm, &mut host, Flow::Next, Pc(0)).is_none());
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
        assert_eq!(
            host.statement_traces.pop().as_deref(),
            traced.then_some(sql)
        );
        vm.reset(&mut host).unwrap();
    }
}

#[test]
fn successful_write_cursors_lower_the_format_until_rewind() {
    use Opcode::*;
    let program = builder(
        ProgramLayout {
            cursors: 1,
            ..ProgramLayout::default()
        },
        &[
            (OpenWrite, 0, 2, 0),
            (OpenWrite, 0, 2, 2),
            (OpenWrite, 0, 2, 0),
            (Halt, 0, 0, 0),
        ],
    )
    .finish()
    .unwrap();
    let mut host = Host::default();
    host.schemas[0].file_format = 4;
    host.schemas[2].file_format = 2;
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    assert!(matches!(
        advance_at(
            &mut vm,
            &mut host,
            Flow::Retry {
                error: busy_snapshot(),
                action: ConflictAction::Abort,
            },
            Pc(0),
        ),
        Some(Exit::Busy(_))
    ));
    assert_eq!(vm.frame.pc, Pc(0));
    assert_eq!(vm.min_write_file_format(), u8::MAX);
    for (pc, expected) in [(Pc(0), 4), (Pc(1), 2), (Pc(2), 2)] {
        assert_eq!(vm.frame.pc, pc);
        assert!(advance_at(&mut vm, &mut host, Flow::Next, pc).is_none());
        assert_eq!(vm.min_write_file_format(), expected);
    }
    assert!(matches!(
        advance_at(
            &mut vm,
            &mut host,
            Flow::Halt {
                error: None,
                action: ConflictAction::None,
            },
            Pc(3),
        ),
        Some(Exit::Done)
    ));
    vm.reset(&mut host).unwrap();
    assert_eq!(vm.min_write_file_format(), u8::MAX);
}

#[test]
fn locks_leave_at_yield_and_busy_retry_repeats_only_halt() {
    use Opcode::*;
    let mut build = builder(
        scalar_layout(),
        &[(Integer, 11, 1, 0), (ResultRow, 1, 1, 0), (Halt, 0, 0, 0)],
    );
    build.metadata.databases.set(DbId::MAIN);
    build.metadata.lock_mask.set(DbId::MAIN);
    let mut host = Host {
        finish_once: Some(HaltOutcome::Retry(commit_busy())),
        ..Host::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();

    assert_eq!(row_value(&mut vm, &mut host), 11);
    assert!(!host.locked);
    let Ok(Step::Busy(busy)) = vm.step(&mut host) else {
        panic!("expected BUSY")
    };
    assert_eq!(busy.code, ResultCode::BUSY);
    assert!(vm.is_active());
    assert!(!host.locked);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(host.lock_scopes, 3);
    assert_eq!(host.rows, 1);
    assert_eq!(host.finished, [(ConflictAction::None, None, 0); 2]);
    assert_eq!(vm.vm_steps(), 4);
}

#[test]
fn only_transaction_busy_skips_logging_in_the_spine_abort_path() {
    for (opcode, error, logged) in [
        (Opcode::Transaction, busy_snapshot(), false),
        (
            Opcode::Transaction,
            DbError::new(ResultCode::LOCKED, "database table is locked"),
            true,
        ),
        (Opcode::Noop, busy_snapshot(), true),
    ] {
        let program = builder(ProgramLayout::default(), &[(opcode, 0, 0, 0)])
            .finish()
            .unwrap();
        let mut host = Host::default();
        let mut vm = VmState::new(Arc::new(program), &host).unwrap();
        vm.status = Status::Running;
        let site = vm.site();

        assert!(matches!(
            vm.abort(&mut host, site, error.clone()),
            Exit::Failure(AbortError::Diagnostic(actual), code) if actual == error && code == if error.code.primary() == ResultCode::BUSY {
                error.code
            } else {
                ResultCode::ERROR
            }
        ));
        assert_eq!(
            host.finished,
            [(ConflictAction::Abort, Some(error.code), 0)]
        );
        assert!(!vm.is_active());
        if logged {
            assert_eq!(host.errors, [(site.pc, error)]);
        } else {
            assert!(host.errors.is_empty());
        }
    }
}

#[test]
fn transaction_lock_scope_lends_the_admitted_host_and_propagates_errors() {
    let error = busy_snapshot();
    let token = NonZeroU32::new(2).unwrap();
    let mut mask = DbMask::default();
    mask.set(DbId::MAIN);
    let mut host = Host {
        release_error: Some(error.clone()),
        ..Host::default()
    };

    assert_eq!(
        host.with_transaction_btree_locks(mask, &mut |scope| {
            scope.release_statement_journal(token)
        }),
        Err(error)
    );
    assert_eq!(host.lock_scopes, 1);
    assert_eq!(host.released_journals, [token]);
    assert!(!host.locked);
}

#[test]
fn transaction_cursor_services_report_missing_capability() {
    let mut mask = DbMask::default();
    mask.set(DbId::MAIN);
    let mut host = Host::default();

    let error = host
        .with_transaction_btree_locks(mask, &mut |scope| {
            scope.transaction_cursor_services().map(|_| ())
        })
        .unwrap_err();
    assert_eq!(
        error,
        DbError::new(
            ResultCode::MISUSE,
            "VM host lacks transaction/cursor services"
        )
    );
    assert!(!host.locked);
}

#[test]
fn btree_with_busy_reports_missing_capability_through_scoped_host() {
    let mut host = Host::default();
    let mut mask = DbMask::default();
    mask.set(DbId::MAIN);

    host.with_btree_locks(mask, &mut |scope| {
        let error = scope
            .btree_with_busy(BtreeSource::Database(DbId::MAIN))
            .map(|_| ())
            .unwrap_err();
        assert_eq!(
            error,
            DbError::new(
                ResultCode::MISUSE,
                "VM host lacks B-tree access with busy handler"
            )
        );
    })
    .unwrap();
}

#[test]
fn deferred_seek_replaces_the_btree_moveto_target_and_invalidates_the_cache() {
    let mut execution = CursorExecution::default();
    for rowid in [i64::MAX, i64::MIN] {
        execution.cache_generation = Some(3);
        execution.record_deferred_seek(DeferredSeek {
            rowid,
            index: CursorId(1),
            map: None,
        });
        assert_eq!(execution.btree.moveto_target(), rowid);
        assert_eq!(execution.deferred.as_ref().unwrap().rowid, rowid);
        assert_eq!(execution.cache_generation, None);
    }
}

#[test]
fn register_frame_loan_keeps_bindings_shared_and_registers_frame_local() {
    use Opcode::*;
    let root = builder(
        ProgramLayout {
            parameters: 1,
            ..scalar_layout()
        },
        &[(Noop, 0, 0, 0), (ResultRow, 1, 1, 0), (Halt, 0, 0, 0)],
    )
    .finish()
    .unwrap();
    let child = builder(
        ProgramLayout {
            cursors: 1,
            ..scalar_layout()
        },
        &[(Halt, 0, 0, 0)],
    )
    .finish()
    .unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(root), &host).unwrap();
    let (frame, bindings) = vm.register_frame_mut();
    frame.registers[0].set_int64(20);
    bindings[0].set_int64(40);

    enter_frame(&mut vm, &mut host, Arc::new(child), None);
    let (mut frame, bindings) = vm.register_frame_mut();
    assert!(frame.cursor_slot(CursorId(0)).unwrap().is_none());
    assert_eq!(bindings[0].int_value(), 40);
    frame.registers[0].set_int64(55);
    bindings[0].set_int64(80);

    assert_eq!(row_value(&mut vm, &mut host), 20);
    assert_eq!(vm.bindings()[0].int_value(), 80);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
}

#[test]
fn transaction_frame_loan_uses_the_effective_next_opcode_and_root_registers() {
    use Opcode::*;
    let program = builder(
        scalar_layout(),
        &[(Noop, 0, 0, 0), (ResultRow, 1, 1, 0), (Halt, 0, 0, 0)],
    )
    .finish()
    .unwrap();
    let child = builder(scalar_layout(), &[(Noop, 0, 0, 0), (Integer, 17, 1, 0)])
        .finish()
        .unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    vm.with_transaction_cursor(|frame, root, next, _| {
        assert!(root.is_none());
        assert_eq!(next.unwrap().opcode, ResultRow);
        frame.registers[0].set_int64(20);
    });
    enter_frame(&mut vm, &mut host, Arc::new(child), None);
    vm.frame
        .rewrite(Pc(1), Instruction::new(Integer, 83, 1, 0))
        .unwrap();
    assert!(!vm.has_active_instruction_rewrite());
    let token = NonZeroU32::new(3).unwrap();
    vm.with_transaction_cursor(|frame, root, next, journal| {
        let root = root.unwrap();
        assert_eq!(root[0].int_value(), 20);
        frame.registers[0].set_int64(55);
        root[0].set_int64(i64::from(next.unwrap().p1.as_i32().unwrap()));
        assert_eq!(frame.registers[0].int_value(), 55);
        *journal = Some(token);
    });
    assert!(advance_at(
        &mut vm,
        &mut host,
        Flow::ReturnFrame { ignore: false },
        Pc(0),
    )
    .is_none());
    assert_eq!(row_value(&mut vm, &mut host), 83);
    assert_eq!(host.released_journals, [token]);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
}

#[test]
fn reset_passes_the_saved_busy_and_action_to_halt() {
    let mut host = Host {
        finish_once: Some(HaltOutcome::Retry(commit_busy())),
        ..Host::default()
    };
    let program = builder(ProgramLayout::default(), &[(Opcode::Halt, 0, 2, 0)])
        .finish()
        .unwrap();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    assert!(matches!(vm.step(&mut host), Ok(Step::Busy(error)) if error == commit_busy()));
    assert!(vm.current_row_mut().is_none());
    assert_eq!(vm.reset(&mut host), Err(commit_busy()));
    assert!(vm.is_ready());
    assert_eq!(
        host.finished,
        [
            (ConflictAction::Abort, None, 0),
            (ConflictAction::Abort, Some(ResultCode::BUSY), 0),
        ]
    );
    assert_eq!(vm.vm_steps(), 1);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
}

#[test]
fn opcode_retry_keeps_registers_and_resumes_at_the_retrying_opcode() {
    use Opcode::*;
    let program = builder(
        scalar_layout(),
        &[(Integer, 17, 1, 0), (ResultRow, 1, 1, 0), (Halt, 0, 0, 0)],
    )
    .finish()
    .unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    vm.frame.pc = Pc(1);
    vm.register_mut(Register(1)).unwrap().set_int64(99);
    assert!(matches!(
        advance_at(&mut vm, &mut host, Flow::Retry {
            error: busy_snapshot(),
            action: ConflictAction::Abort,
        }, Pc(0)),
        Some(Exit::Busy(busy)) if busy == busy_snapshot()
    ));
    assert!(host.finished.is_empty());
    assert_eq!(row_value(&mut vm, &mut host), 99);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
}

#[test]
fn deferred_foreign_key_exit_does_not_halt_until_reset() {
    use Opcode::*;
    let error = DbError::new(ResultCode(787), "FOREIGN KEY constraint failed");
    let mut host = Host::default();
    let program = builder(
        scalar_layout(),
        &[
            (Integer, 17, 1, 0),
            (Savepoint, 1, 0, 0),
            (ResultRow, 1, 1, 0),
        ],
    )
    .finish()
    .unwrap();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    vm.frame.pc = Pc(1);
    vm.register_mut(Register(1)).unwrap().set_int64(99);
    let flow = || Flow::ReturnError {
        error: error.clone(),
        action: ConflictAction::Abort,
    };

    assert!(matches!(
        advance_at(&mut vm, &mut host, flow(), Pc(0)),
        Some(Exit::SuspendedError(AbortError::Diagnostic(saved))) if saved == error
    ));
    assert!(vm.is_active());
    assert!(host.errors.is_empty());
    assert!(host.finished.is_empty());
    assert_eq!(vm.register(Register(1)).unwrap().int_value(), 99);

    vm.frame
        .rewrite(Pc(1), Instruction::new(Noop, 0, 0, 0))
        .unwrap();
    assert_eq!(row_value(&mut vm, &mut host), 17);
    assert!(host.finished.is_empty());

    vm.frame.pc = Pc(1);
    vm.frame
        .rewrite(Pc(1), Instruction::new(AutoCommit, 1, 0, 0))
        .unwrap();
    assert!(matches!(
        advance_at(&mut vm, &mut host, flow(), Pc(0)),
        Some(Exit::SuspendedError(AbortError::Diagnostic(saved))) if saved == error
    ));
    assert_eq!(vm.reset(&mut host), Err(error.clone()));
    assert!(vm.is_ready());
    assert_eq!(
        host.finished,
        [(ConflictAction::Abort, Some(error.code), 0)]
    );
}

#[test]
fn deferred_foreign_key_finalization_keeps_the_vm_active() {
    let error = DbError::new(ResultCode(787), "FOREIGN KEY constraint failed");
    let token = NonZeroU32::new(1).unwrap();
    let mut build = builder(
        ProgramLayout {
            cursors: 1,
            ..ProgramLayout::default()
        },
        &[(Opcode::Noop, 0, 0, 0), (Opcode::Halt, 0, 0, 0)],
    );
    build.metadata.lock_mask.set(DbId::MAIN);
    let program = Arc::new(build.finish().unwrap());
    for reset in [false, true] {
        let mut host = Host {
            deferred_halt_error_once: Some(error.clone()),
            ..Host::default()
        };
        let mut vm = VmState::new(Arc::clone(&program), &host).unwrap();
        let cursor = open_virtual_cursor(&mut vm, &mut host, 7);
        vm.statement_journal = Some(token);
        vm.frame.changes = 3;

        assert_eq!(vm.step(&mut host).err(), Some(error.clone()));
        assert!(vm.is_active());
        assert!(!host.locked);
        assert!(host.finished.is_empty());
        assert!(host.errors.is_empty());
        assert_eq!(host.virtual_closes, [(cursor, TriggerCounters::default())]);
        assert_eq!(vm.vm_steps(), 2);

        if reset {
            assert_eq!(vm.reset(&mut host), Err(error.clone()));
            assert!(vm.is_ready());
            assert_eq!(
                host.finished,
                [(ConflictAction::Abort, Some(error.code), 3)]
            );
        } else {
            assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
            assert_eq!(vm.vm_steps(), 3);
            assert_eq!(host.finished, [(ConflictAction::None, None, 3)]);
        }
        assert!(!vm.is_active());
        assert_eq!(host.lock_scopes, 2);
        assert_eq!(host.finished_journals, [Some(token)]);
        assert_eq!(host.virtual_closes.len(), 1);
    }
}

#[test]
fn row_release_error_consumes_the_journal_without_exposing_a_row() {
    use Opcode::*;
    let token = NonZeroU32::new(1).unwrap();
    let error = DbError::new(ResultCode(2570), "release failed");
    let mut host = Host {
        release_error: Some(error.clone()),
        ..Host::default()
    };
    let program = builder(scalar_layout(), &[(Integer, 1, 1, 0), (ResultRow, 1, 1, 0)])
        .finish()
        .unwrap();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    vm.statement_journal = Some(token);

    assert_eq!(vm.step(&mut host).err(), Some(error.clone()));
    assert_eq!(host.rows, 0);
    assert_eq!(host.released_journals, [token]);
    assert_eq!(host.finished_journals, [None]);
    assert_eq!(
        host.finished,
        [(ConflictAction::Abort, Some(error.code), 0)]
    );
    assert_eq!(vm.reset(&mut host), Err(error));
    assert_eq!(host.released_journals, [token]);
}

#[test]
fn progress_abort_after_row_trace_does_not_expose_the_pending_row() {
    use Opcode::*;
    let mut build = builder(
        scalar_layout(),
        &[
            (Integer, 7, 1, 0),
            (ResultRow, 1, 1, 0),
            (ResultRow, 1, 1, 0),
            (Halt, 0, 0, 0),
        ],
    );
    build.metadata.databases.set(DbId::MAIN);
    build.metadata.lock_mask.set(DbId::MAIN);
    let calls = Rc::new(Cell::new(0));
    let count = calls.clone();
    let mut host = Host {
        progress: Some((
            NonZeroU32::new(3).unwrap(),
            Box::new(move || {
                count.set(count.get() + 1);
                true
            }),
        )),
        ..Host::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    assert_eq!(row_value(&mut vm, &mut host), 7);
    let error = vm.step(&mut host).err().unwrap();
    assert_eq!(error.code, ResultCode::INTERRUPT);
    assert!(vm.current_row_mut().is_none());
    assert_eq!(vm.vm_steps(), 3);
    assert_eq!(calls.get(), 1);
    assert_eq!(host.rows, 2);
    assert_eq!(
        host.finished,
        [(ConflictAction::Abort, Some(ResultCode::INTERRUPT), 0)]
    );
    assert_eq!(host.errors[0].0, Pc(2));
    assert!(!host.locked);
}

#[test]
fn return_progress_preserves_a_halted_statement_diagnostic_without_halting_again() {
    let code = ResultCode::CONSTRAINT_TRIGGER;
    let message = &b"trigger diagnostic: \xff"[..];
    let mut build = builder(ProgramLayout::default(), &[(Opcode::Halt, code.0, 2, 0)]);
    build.instruction_mut(Pc(0)).unwrap().p4 = P4::Bytes(Arc::from(message));
    build.metadata.databases.set(DbId::MAIN);
    build.metadata.lock_mask.set(DbId::MAIN);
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
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();

    let interrupted = DbError::from_bytes(ResultCode::INTERRUPT, message);
    assert_eq!(vm.step(&mut host).err(), Some(interrupted.clone()));
    assert_eq!(vm.reset(&mut host), Err(interrupted.clone()));
    assert_eq!(
        host.errors,
        [
            (Pc(0), DbError::from_bytes(code, message)),
            (Pc(0), interrupted)
        ]
    );
    assert_eq!(host.finished, [(ConflictAction::Abort, Some(code), 0)]);
    assert_eq!(calls.get(), 1);
    assert_eq!(vm.vm_steps(), 1);
    assert_eq!(host.lock_scopes, 1);
}

#[test]
fn statement_status_resets_selected_counts_without_restarting_execution() {
    use Opcode::*;
    let program = builder(
        scalar_layout(),
        &[
            (Init, 0, 0, 0),
            (Integer, 42, 1, 0),
            (ResultRow, 1, 1, 0),
            (Halt, 0, 0, 0),
        ],
    )
    .finish()
    .unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    assert_eq!(row_value(&mut vm, &mut host), 42);

    vm.count_bloom_filter(true);
    vm.count_bloom_filter(false);
    vm.count_bloom_filter(true);
    assert_eq!(vm.statement_status(VmCounter::FilterHit, true), 2);
    assert_eq!(vm.statement_status(VmCounter::FilterHit, false), 0);
    assert_eq!(vm.statement_status(VmCounter::FilterMiss, false), 1);
    assert_eq!(vm.statement_status(VmCounter::VmStep, false), 3);
    assert_eq!(vm.statement_status(VmCounter::VmStep, true), 3);
    assert_eq!(vm.statement_status(VmCounter::Run, false), 1);

    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    vm.reset(&mut host).unwrap();
    assert_eq!(vm.statement_status(VmCounter::Run, true), 1);
    assert_eq!(vm.statement_status(VmCounter::VmStep, false), 1);
    assert_eq!(row_value(&mut vm, &mut host), 42);
    assert_eq!(vm.statement_status(VmCounter::Run, false), 1);
    assert_eq!(vm.statement_status(VmCounter::VmStep, false), 4);
}

#[test]
fn statement_status_memory_tracks_retained_program_and_binding_storage() {
    let layout = ProgramLayout {
        parameters: 1,
        ..ProgramLayout::default()
    };
    let halt = (Opcode::Halt, 0, 0, 0);
    let program = builder(layout, &[halt]).finish().unwrap();
    let host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    let initial = vm.statement_status(VmCounter::MemUsed, false);

    let blob = vec![0xAB; 4096];
    let blob_len = blob.len() as u32;
    vm.bind(
        1,
        Mem::from_value(
            Value::ZeroBlob(u64::from(blob_len)),
            ValueSettings::default(),
        ),
    )
    .unwrap();
    assert_eq!(vm.statement_status(VmCounter::MemUsed, false), initial);
    vm.bind(
        1,
        Mem::from_value(Value::Blob(blob), ValueSettings::default()),
    )
    .unwrap();
    let bound = vm.statement_status(VmCounter::MemUsed, true);
    assert!(bound >= initial + blob_len);
    assert_eq!(vm.statement_status(VmCounter::MemUsed, false), bound);
    assert_eq!(
        vm.bindings()[0]
            .callback_value()
            .borrowed_blob()
            .unwrap()
            .len(),
        blob_len as usize
    );

    let mut replacement = builder(layout, &[(Opcode::Noop, 0, 0, 0), halt]);
    let payload: Arc<[u8]> = Arc::from(vec![b'x'; 2048]);
    let payload_len = payload.len() as u32;
    replacement.instruction_mut(Pc(0)).unwrap().p4 = P4::Bytes(payload);
    vm.replace_program(Arc::new(replacement.finish().unwrap()), &host)
        .unwrap();
    assert!(vm.statement_status(VmCounter::MemUsed, false) >= bound + payload_len);
}

#[test]
fn schema_reprepare_retains_original_sql_and_bindings() {
    use Opcode::*;
    let layout = ProgramLayout {
        parameters: 1,
        ..ProgramLayout::default()
    };
    let sql = &b"select ? /* \xff */"[..];
    let trigger = &b"-- nested statement"[..];
    let mut build = builder(
        layout,
        &[(Init, 0, 0, 0), (Halt, ResultCode::SCHEMA.0, 2, 0)],
    );
    build.metadata.sql = Some(Arc::from(sql));
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    assert_eq!(
        vm.bind(0, Mem::default()).unwrap_err().code,
        ResultCode::RANGE
    );
    vm.bind(
        1,
        Mem::from_value(Value::Integer(-123), ValueSettings::default()),
    )
    .unwrap();
    assert!(
        matches!(vm.step(&mut host), Ok(Step::Reprepare(error)) if error.code == ResultCode::SCHEMA)
    );
    assert_eq!(host.statement_traces, [sql]);

    let invalid = builder(ProgramLayout::default(), &[(Halt, 0, 0, 0)])
        .finish()
        .unwrap();
    assert!(vm.replace_program(Arc::new(invalid), &host).is_err());
    assert_eq!(vm.statement_status(VmCounter::Reprepare, false), 0);

    let mut replacement = builder(
        layout,
        &[(Init, 0, 0, 0), (Trace, i32::MAX, 2, 0), (Halt, 0, 0, 0)],
    );
    replacement.metadata.sql = Some(Arc::from(&b"replacement"[..]));
    replacement.instruction_mut(Pc(1)).unwrap().p4 = P4::Bytes(Arc::from(trigger));
    vm.replace_program(Arc::new(replacement.finish().unwrap()), &host)
        .unwrap();
    vm.suppress_statement_trace_for_restart();
    assert_eq!(vm.saved_sql(), Some(sql));
    assert_eq!(vm.bindings()[0].int_value(), -123);
    assert!(vm.bindings()[0].is_from_bind());
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(host.statement_traces, [sql]);
    assert_eq!(vm.statement_status(VmCounter::Reprepare, true), 1);

    vm.reset(&mut host).unwrap();
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(host.statement_traces, [sql, sql, trigger]);
    assert_eq!(vm.statement_status(VmCounter::Reprepare, false), 0);
}

#[test]
fn binding_requires_reset_after_done_or_a_terminal_error() {
    let layout = ProgramLayout {
        parameters: 1,
        ..ProgramLayout::default()
    };
    for code in [ResultCode::OK, ResultCode::CONSTRAINT] {
        let program = builder(layout, &[(Opcode::Halt, code.0, 2, 0)])
            .finish()
            .unwrap();
        let mut host = Host::default();
        let mut vm = VmState::new(Arc::new(program), &host).unwrap();
        let integer = |n| Mem::from_value(Value::Integer(n), ValueSettings::default());
        vm.bind(1, integer(5)).unwrap();
        if code == ResultCode::OK {
            assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
        } else {
            assert!(matches!(vm.step(&mut host), Err(error) if error.code == code));
        }
        assert!(!vm.is_active());
        assert!(!vm.is_ready());
        assert_eq!(vm.bind(1, integer(9)).unwrap_err().code, ResultCode::MISUSE);
        assert_eq!(vm.bindings()[0].int_value(), 5);
        assert_eq!(
            vm.reset(&mut host).err().map(|e| e.code),
            (code != ResultCode::OK).then_some(code)
        );
        assert!(vm.is_ready());
        vm.bind(1, integer(9)).unwrap();
        assert_eq!(vm.bindings()[0].int_value(), 9);
    }
}

#[test]
fn trigger_ignore_restores_parent_registers_and_jumps_without_statement_halt() {
    use Opcode::*;
    let mut build = builder(
        scalar_layout(),
        &[
            (Program, 0, 2, 1),
            (Integer, 99, 1, 0),
            (ResultRow, 1, 1, 0),
            (Halt, 0, 0, 0),
        ],
    );
    let child = Arc::new(
        builder(scalar_layout(), &[(Integer, 11, 1, 0), (Halt, 0, 4, 0)])
            .finish()
            .unwrap(),
    );
    let subprogram = build
        .add_subprogram(SubProgram {
            program: child,
            trigger: None,
        })
        .unwrap();
    build.instruction_mut(Pc(0)).unwrap().p4 = P4::SubProgram(subprogram);
    let program = Arc::new(build.finish().unwrap());
    let child = program.subprogram(subprogram).unwrap().program.clone();
    let parent_counters = TriggerCounters {
        last_rowid: -7,
        changes: 19,
    };
    let mut host = Host {
        counters: parent_counters,
        ..Host::default()
    };
    let mut vm = VmState::new(program, &host).unwrap();
    vm.register_mut(Register(1)).unwrap().set_int64(55);
    vm.frame.changes = 8;
    enter_frame(&mut vm, &mut host, child, Some(Pc(2)));
    vm.frame.changes = 3;
    host.counters = TriggerCounters {
        last_rowid: 11,
        changes: 4,
    };
    assert_eq!(row_value(&mut vm, &mut host), 55);
    assert_eq!(host.counters, parent_counters);
    assert_eq!(host.total_changes, 3);
    assert_eq!(host.counter_restores, [parent_counters]);
    assert!(host.finished.is_empty());
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(host.finished, [(ConflictAction::None, None, 8)]);
}

#[test]
fn trigger_once_uses_the_effective_init_and_frame_local_visitation() {
    use Opcode::*;
    let mut host = Host::default();
    let root = builder(ProgramLayout::default(), &[(Halt, 0, 0, 0)])
        .finish()
        .unwrap();
    let child = Arc::new(
        builder(
            ProgramLayout::default(),
            &[(Init, 41, 1, 0), (Once, 0, 2, 0), (Halt, 0, 0, 0)],
        )
        .finish_subprogram()
        .unwrap(),
    );
    let mut vm = VmState::new(Arc::new(root), &host).unwrap();
    enter_frame(&mut vm, &mut host, child.clone(), None);
    for (visit, taken) in [(0, false), (1, true)] {
        vm.frame.pc = Pc(1);
        let op = vm.active_instruction(Pc(1)).unwrap().clone();
        assert_eq!(
            matches!(vm.dispatch(&op, &mut host).unwrap(), Flow::Jump(Pc(2))),
            taken,
            "visit {visit}"
        );
        assert_eq!(vm.active_instruction(Pc(1)).unwrap().p1, Operand::Int(41));
    }
}

#[test]
fn trigger_auxdata_drops_before_the_next_outer_row_but_child_result_survives() {
    use std::sync::Mutex;
    use Opcode::*;
    struct DropEvent(Arc<Mutex<Vec<&'static str>>>);
    impl Drop for DropEvent {
        fn drop(&mut self) {
            self.0.lock().unwrap().push("auxdata");
        }
    }
    let events = Arc::new(Mutex::new(Vec::new()));
    let callback_events = events.clone();
    let mut child = builder(scalar_layout(), &[(Function, 0, 0, 1), (Halt, 0, 0, 0)]);
    child.instruction_mut(Pc(0)).unwrap().p4 = P4::FunctionCall {
        argc: 0,
        function: Arc::new(FuncDef {
            implementation: FunctionImplementation::Scalar(Arc::new(move |ctx, _| {
                ctx.statement_aux_data()
                    .unwrap()
                    .insert(-1, Box::new(DropEvent(callback_events.clone())))
                    .unwrap();
                let events = callback_events.clone();
                ctx.set_result_pointer(
                    Box::new(42_i32),
                    b"child",
                    Some(core::sqliteint::FuncDestructor::new(move || {
                        events.lock().unwrap().push("result")
                    })),
                );
            })),
            ..FuncDef::disabled(Arc::from(&b"trigger_result"[..]), 0, Encoding::Utf8)
        }),
    };
    let child = Arc::new(child.finish_subprogram().unwrap());
    let root = builder(
        scalar_layout(),
        &[
            (Noop, 0, 0, 0),
            (Integer, 9, 1, 0),
            (ResultRow, 1, 1, 0),
            (Halt, 0, 0, 0),
        ],
    )
    .finish()
    .unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(root), &host).unwrap();
    enter_frame(&mut vm, &mut host, child, None);
    assert_eq!(row_value(&mut vm, &mut host), 9);
    assert_eq!(*events.lock().unwrap(), ["auxdata"]);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(*events.lock().unwrap(), ["auxdata", "result"]);
}

#[test]
fn nested_trigger_returns_publish_child_changes_before_closing_cursors() {
    use Opcode::*;
    let program = |code: ResultCode| {
        Arc::new(
            builder(
                ProgramLayout {
                    cursors: 1,
                    ..scalar_layout()
                },
                &[(Noop, 0, 0, 0), (Halt, code.0, 2, 0)],
            )
            .finish()
            .unwrap(),
        )
    };
    for code in [ResultCode::OK, ResultCode::CONSTRAINT] {
        let root = TriggerCounters {
            last_rowid: 31,
            changes: 41,
        };
        let outer = TriggerCounters {
            last_rowid: 32,
            changes: 42,
        };
        let inner = TriggerCounters {
            last_rowid: 33,
            changes: 43,
        };
        let mut host = Host {
            counters: root,
            total_changes: 50,
            ..Host::default()
        };
        let mut vm = VmState::new(program(ResultCode::OK), &host).unwrap();
        vm.frame.changes = 7;
        let root_cursor = open_virtual_cursor(&mut vm, &mut host, 7);
        enter_frame(&mut vm, &mut host, program(ResultCode::OK), None);
        vm.frame.changes = 2;
        host.counters = outer;
        let outer_cursor = open_virtual_cursor(&mut vm, &mut host, 8);
        enter_frame(&mut vm, &mut host, program(code), None);
        vm.frame.changes = 5;
        host.counters = inner;
        let inner_cursor = open_virtual_cursor(&mut vm, &mut host, 9);
        if code == ResultCode::OK {
            assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
            assert_eq!(host.counter_restores, [outer, root]);
            assert_eq!(host.total_changes, 57);
            assert_eq!(
                host.virtual_closes,
                [
                    (
                        inner_cursor,
                        TriggerCounters {
                            changes: 5,
                            ..inner
                        }
                    ),
                    (
                        outer_cursor,
                        TriggerCounters {
                            changes: 2,
                            ..outer
                        }
                    ),
                    (root_cursor, root),
                ]
            );
        } else {
            assert_eq!(vm.step(&mut host).err().unwrap().code, code);
            assert_eq!(host.counter_restores, [root]);
            assert_eq!(host.total_changes, 50);
            assert_eq!(
                host.virtual_closes,
                [
                    (inner_cursor, inner),
                    (root_cursor, root),
                    (outer_cursor, root)
                ]
            );
        }
        assert_eq!(host.counters, root);
        assert!(host.virtual_cursors.is_empty());
        assert_eq!(host.finished[0].2, 7);
    }
}

#[test]
fn preexisting_interrupt_aborts_before_dispatching_the_first_opcode() {
    let program = builder(ProgramLayout::default(), &[(Opcode::Halt, 0, 0, 0)])
        .finish()
        .unwrap();
    let mut host = Host::default();
    host.interrupt.store(true);
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    assert_eq!(
        vm.step(&mut host).err().unwrap().code,
        ResultCode::INTERRUPT
    );
    assert_eq!(vm.vm_steps(), 0);
    assert_eq!(
        host.finished,
        [(ConflictAction::Abort, Some(ResultCode::INTERRUPT), 0)]
    );
}

#[test]
fn abort_with_action_preserves_conflict_action_and_resets_schema() {
    let program = Arc::new(
        builder(ProgramLayout::default(), &[(Opcode::Noop, 0, 0, 0)])
            .finish()
            .unwrap(),
    );
    for action in [ConflictAction::Fail, ConflictAction::Rollback] {
        let mut host = Host::default();
        let mut vm = VmState::new(Arc::clone(&program), &host).unwrap();
        let journal = NonZeroU32::new(2).unwrap();
        vm.status = Status::Running;
        vm.frame.changes = 1;
        vm.statement_journal = Some(journal);
        vm.reset_schema_on_fault = Some(DbId::MAIN);

        let error = DbError::new(ResultCode(2067), "virtual table constraint failed");
        let flow = vm.abort_with_action(error.clone(), action);
        assert!(matches!(
            advance_at(&mut vm, &mut host, flow, Pc(0)),
            Some(Exit::Failure(AbortError::Diagnostic(actual), _)) if actual == error
        ));
        assert_eq!(host.finished, [(action, Some(error.code), 1)]);
        assert_eq!(host.finished_journals, [Some(journal)]);
        assert_eq!(host.errors, [(Pc(0), error.clone())]);
        assert_eq!(host.schema_resets, [DbId::MAIN]);
        assert_eq!(vm.reset(&mut host), Err(error));
    }
}

#[test]
fn halt_preserves_extended_constraint_code_and_non_utf8_detail() {
    let code = ResultCode(2067);
    let mut build = builder(ProgramLayout::default(), &[(Opcode::Halt, code.0, 3, 0)]);
    let op = build.instruction_mut(Pc(0)).unwrap();
    op.p4 = P4::Bytes(Arc::from(&b"t.\xff\0ignored"[..]));
    op.p5 = 2;
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    let error = vm.step(&mut host).err().unwrap();
    assert_eq!(error.code, code);
    assert_eq!(error.message_bytes(), b"UNIQUE constraint failed: t.\xff");
    assert_eq!(host.finished, [(ConflictAction::Fail, Some(code), 0)]);
    assert_eq!(host.errors, [(Pc(0), error.clone())]);
    assert_eq!(vm.reset(&mut host), Err(error));
}

#[test]
fn halt_replaces_fail_diagnostic_without_logging_another_abort() {
    let code = ResultCode(2067);
    let mut build = builder(ProgramLayout::default(), &[(Opcode::Halt, code.0, 3, 0)]);
    build.instruction_mut(Pc(0)).unwrap().p5 = 2;
    let message = b"xSync diagnostic: \xff";
    let mut host = Host {
        finish_once: Some(HaltOutcome::ReplaceMessage(message.to_vec().into())),
        ..Host::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();

    let error = vm.step(&mut host).err().unwrap();
    assert_eq!(error.code, code);
    assert_eq!(error.message_bytes(), message);
    assert_eq!(host.finished, [(ConflictAction::Fail, Some(code), 0)]);
    assert_eq!(
        host.errors,
        [(Pc(0), DbError::new(code, "UNIQUE constraint failed"))]
    );
    assert_eq!(vm.reset(&mut host), Err(error));
}

#[test]
fn return_progress_preserves_xsync_diagnostics_but_not_commit_busy_text() {
    for (outcome, message) in [
        (
            HaltOutcome::ReplaceMessage((&b"xSync diagnostic"[..]).into()),
            "xSync diagnostic",
        ),
        (HaltOutcome::Retry(commit_busy()), "interrupted"),
        (
            HaltOutcome::RetryWithMessage(DbError::new(ResultCode::BUSY, "xSync diagnostic")),
            "xSync diagnostic",
        ),
        (HaltOutcome::RetryWithMessage(DbError::new(ResultCode::BUSY, "")), ""),
    ] {
        let program = builder(ProgramLayout::default(), &[(Opcode::Halt, 0, 0, 0)])
            .finish()
            .unwrap();
        let mut host = Host {
            finish_once: Some(outcome),
            progress: Some((NonZeroU32::MIN, Box::new(|| true))),
            ..Host::default()
        };
        let mut vm = VmState::new(Arc::new(program), &host).unwrap();
        let error = DbError::new(ResultCode::INTERRUPT, message);
        assert_eq!(vm.step(&mut host).err(), Some(error.clone()));
        assert_eq!(host.errors, [(Pc(0), error)]);
    }
}

#[test]
fn halt_if_null_is_a_noop_for_non_null_and_formats_a_null_failure() {
    let code = ResultCode(1299);
    let mut build = builder(scalar_layout(), &[(Opcode::HaltIfNull, code.0, 2, 1)]);
    let op = build.instruction_mut(Pc(0)).unwrap();
    op.p4 = P4::Bytes(Arc::from(&b"t.x"[..]));
    op.p5 = 1;
    let program = Arc::new(build.finish().unwrap());
    let mut host = Host::default();
    let mut vm = VmState::new(program, &host).unwrap();
    vm.register_mut(Register(1)).unwrap().set_int64(42);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert!(host.errors.is_empty());

    vm.reset(&mut host).unwrap();
    let error = vm.step(&mut host).err().unwrap();
    assert_eq!(error.code, code);
    assert_eq!(error.message_bytes(), b"NOT NULL constraint failed: t.x");
    assert_eq!(host.errors, [(Pc(0), error)]);
}

#[test]
fn halt_message_allocation_failure_logs_original_code_but_finishes_with_nomem() {
    let code = ResultCode::CONSTRAINT_TRIGGER;
    let program = builder(scalar_layout(), &[(Opcode::Halt, code.0, 3, 1)])
        .finish()
        .unwrap();
    let heap = Heap::new(true);
    let db = DbMemory::new(heap.clone(), Arc::default());
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    *vm.register_mut(Register(1)).unwrap() = Mem::from_bound_value(
        Value::Text {
            bytes: [b'a', 0].repeat(16),
            encoding: Encoding::Utf16Le,
        },
        ValueSettings::default(),
    )
    .with_memory(db.memory());
    heap.set_allocation_fault(Some(Arc::new(|_| true)));

    let error = vm.step(&mut host).err().unwrap();
    assert!(db.malloc_failed());
    assert_eq!(error.code, ResultCode::NOMEM);
    assert_eq!(
        host.finished,
        [(ConflictAction::Fail, Some(ResultCode::NOMEM), 0)]
    );
    assert_eq!(host.errors, [(Pc(0), DbError::new(code, ""))]);
}

#[test]
fn halt_promotes_savepoint_close_error_but_not_a_secondary_cleanup_error() {
    let constraint = ResultCode(2067);
    let close_error = DbError::new(ResultCode(1034), "statement rollback write failed");
    for (prior, finish, expected) in [
        (
            constraint,
            HaltOutcome::ReplaceError(close_error.clone()),
            close_error.code,
        ),
        (
            ResultCode::CORRUPT,
            HaltOutcome::CleanupError(close_error.clone()),
            ResultCode::CORRUPT,
        ),
    ] {
        let program = builder(ProgramLayout::default(), &[(Opcode::Halt, prior.0, 2, 0)])
            .finish()
            .unwrap();
        let token = NonZeroU32::new(2).unwrap();
        let mut host = Host {
            finish_once: Some(finish),
            ..Host::default()
        };
        let mut vm = VmState::new(Arc::new(program), &host).unwrap();
        vm.statement_journal = Some(token);
        let error = vm.step(&mut host).err().unwrap();
        assert_eq!(error.code, expected);
        if expected == close_error.code {
            assert_eq!(error, close_error);
        }
        assert_eq!(host.finished, [(ConflictAction::Abort, Some(prior), 0)]);
        assert_eq!(host.finished_journals, [Some(token)]);
        assert_eq!(host.errors.last(), Some(&(Pc(0), close_error.clone())));
        assert_eq!(vm.reset(&mut host), Err(error));
    }
}

#[test]
fn close_and_halt_ignore_the_status_of_a_consumed_virtual_cursor() {
    for opcode in [Opcode::Close, Opcode::Halt] {
        let program = builder(
            ProgramLayout {
                cursors: 1,
                ..ProgramLayout::default()
            },
            &[(opcode, 0, 0, 0), (Opcode::Halt, 0, 0, 0)],
        )
        .finish()
        .unwrap();
        let mut host = Host {
            virtual_close_status: Some(ResultCode::ERROR),
            ..Host::default()
        };
        let mut vm = VmState::new(Arc::new(program), &host).unwrap();
        let cursor = open_virtual_cursor(&mut vm, &mut host, 7);
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
        assert!(host.virtual_cursors.is_empty());
        assert_eq!(host.virtual_closes, [(cursor, TriggerCounters::default())]);
        assert!(vm.cursor_slot(CursorId(0)).unwrap().is_none());
        vm.reset(&mut host).unwrap();
    }
}

#[test]
fn close_and_halt_retain_a_virtual_cursor_if_xclose_cannot_run() {
    for opcode in [Opcode::Close, Opcode::Halt] {
        let program = builder(
            ProgramLayout {
                cursors: 1,
                ..ProgramLayout::default()
            },
            &[(opcode, 0, 0, 0), (Opcode::Halt, 0, 0, 0)],
        )
        .finish()
        .unwrap();
        let failure = DbError::new(ResultCode::LOCKED, "xClose could not be invoked");
        let mut host = Host {
            virtual_close_setup_error: Some(failure.clone()),
            ..Host::default()
        };
        let mut vm = VmState::new(Arc::new(program), &host).unwrap();
        let cursor = open_virtual_cursor(&mut vm, &mut host, 7);
        assert_eq!(vm.step(&mut host).err(), Some(failure.clone()));
        assert!(vm.is_active());
        assert!(vm.cursor_slot(CursorId(0)).unwrap().is_some());
        assert_eq!(host.virtual_cursors, [cursor]);
        assert!(host.finished.is_empty());

        let steps = vm.vm_steps();
        host.virtual_close_setup_error = None;
        assert_eq!(vm.step(&mut host).err(), Some(failure));
        assert_eq!(vm.vm_steps(), steps);
        assert!(!vm.is_active());
        assert!(host.virtual_cursors.is_empty());
        assert_eq!(host.virtual_closes, [(cursor, TriggerCounters::default())]);
    }
}

#[test]
fn finalization_discards_the_retained_journal_after_retry_or_nonterminal_cleanup() {
    for retry in [false, true] {
        let mut build = builder(
            scalar_layout(),
            &[(Opcode::Integer, 1, 1, 0), (Opcode::ResultRow, 1, 1, 0)],
        );
        build.metadata.databases.set(DbId::MAIN);
        build.metadata.lock_mask.set(DbId::MAIN);
        let mut host = Host::default();
        let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
        assert_eq!(row_value(&mut vm, &mut host), 1);
        let token = NonZeroU32::new(2).unwrap();
        vm.statement_journal = Some(token);
        let failure = if retry {
            let busy = commit_busy();
            host.finish_once = Some(HaltOutcome::Retry(busy.clone()));
            busy
        } else {
            let fk = DbError::new(ResultCode(787), "FOREIGN KEY constraint failed");
            host.deferred_halt_error_once = Some(fk.clone());
            fk
        };
        assert_eq!(vm.finalize(&mut host), Err(failure));
        assert!(!vm.is_active());
        assert!(vm.statement_journal.is_none());
        assert_eq!(host.discarded_journals, [token]);
        assert!(!host.locked);
    }
}

#[test]
fn terminal_finalization_reclaims_a_virtual_cursor_if_ordinary_xclose_cannot_run() {
    let mut build = builder(
        ProgramLayout {
            cursors: 1,
            ..scalar_layout()
        },
        &[(Opcode::Integer, 1, 1, 0), (Opcode::ResultRow, 1, 1, 0)],
    );
    build.metadata.databases.set(DbId::MAIN);
    build.metadata.lock_mask.set(DbId::MAIN);
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    let cursor = open_virtual_cursor(&mut vm, &mut host, 7);
    assert_eq!(row_value(&mut vm, &mut host), 1);
    let failure = DbError::new(ResultCode::LOCKED, "xClose could not be invoked");
    host.virtual_close_setup_error = Some(failure.clone());
    assert_eq!(vm.finalize(&mut host), Err(failure));
    assert!(!vm.is_active());
    assert!(host.virtual_cursors.is_empty());
    assert_eq!(host.virtual_closes, [(cursor, TriggerCounters::default())]);
}

#[test]
fn step_uses_connection_abort_effects_in_order_under_admission() {
    use AbortEvent::*;
    const IOERR_READ: ResultCode = ResultCode(ResultCode::IOERR.0 | (1 << 8));
    const IOERR_CORRUPTFS: ResultCode = ResultCode(ResultCode::IOERR.0 | (33 << 8));
    for (failure, sticky_oom, closes_txn, result, events) in [
        (
            IOERR_READ,
            false,
            false,
            IOERR_READ,
            vec![
                Capture(IOERR_READ),
                Report(IOERR_READ),
                Halt(IOERR_READ, false),
            ],
        ),
        (
            IOERR_READ,
            true,
            false,
            ResultCode::NOMEM,
            vec![Report(ResultCode::NOMEM), Halt(ResultCode::NOMEM, true)],
        ),
        (
            ResultCode::IOERR_NOMEM,
            false,
            false,
            ResultCode::IOERR_NOMEM,
            vec![
                Report(ResultCode::IOERR_NOMEM),
                Halt(ResultCode::IOERR_NOMEM, false),
            ],
        ),
        (
            IOERR_CORRUPTFS,
            false,
            false,
            ResultCode::CORRUPT,
            vec![
                CorruptFilesystem,
                Report(ResultCode::CORRUPT),
                Halt(ResultCode::CORRUPT, false),
                ProtectTransaction,
            ],
        ),
        (
            IOERR_CORRUPTFS,
            false,
            true,
            ResultCode::CORRUPT,
            vec![
                CorruptFilesystem,
                Report(ResultCode::CORRUPT),
                Halt(ResultCode::CORRUPT, false),
                ProtectTransaction,
            ],
        ),
    ] {
        let mut build = builder(
            ProgramLayout {
                cursors: 1,
                ..ProgramLayout::default()
            },
            &[(Opcode::SorterOpen, 0, 2, 0)],
        );
        build.metadata.databases.set(DbId::MAIN);
        build.metadata.lock_mask.set(DbId::MAIN);
        build.instruction_mut(Pc(0)).unwrap().p4 = P4::KeyInfo(sorter_key());
        let memory = DbMemory::default().memory();
        let mut host = Host {
            memory: Some(memory.clone()),
            sorter_error: Some(DbError::new(failure, "")),
            transaction_open: true,
            close_transaction_on_halt: closes_txn,
            ..Host::default()
        };
        let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
        if sticky_oom {
            memory.oom_fault();
        }
        assert_eq!(vm.step(&mut host).err().unwrap().code, result);
        assert_eq!(host.abort_events, events);
        assert_eq!(
            memory.malloc_failed(),
            sticky_oom || failure == ResultCode::IOERR_NOMEM
        );
        assert_eq!(
            host.corrupt_readonly,
            result == ResultCode::CORRUPT && !closes_txn
        );
        assert!(!host.locked);
    }
}

#[test]
fn successful_halt_checks_sticky_oom_before_connection_cleanup() {
    let program = builder(ProgramLayout::default(), &[(Opcode::Halt, 0, 0, 0)])
        .finish()
        .unwrap();
    let memory = DbMemory::default().memory();
    let mut host = Host {
        memory: Some(memory.clone()),
        ..Host::default()
    };
    let mut vm = VmState::new(Arc::new(program), &host).unwrap();
    memory.oom_fault();
    assert_eq!(vm.step(&mut host).err().unwrap().code, ResultCode::NOMEM);
    assert_eq!(
        host.abort_events,
        [AbortEvent::Halt(ResultCode::NOMEM, true)]
    );
}

#[test]
fn ioerr_nomem_waits_for_host_halt_when_virtual_cleanup_is_suspended() {
    let mut build = builder(
        ProgramLayout {
            cursors: 2,
            ..ProgramLayout::default()
        },
        &[(Opcode::SorterOpen, 1, 2, 0)],
    );
    build.metadata.databases.set(DbId::MAIN);
    build.metadata.lock_mask.set(DbId::MAIN);
    build.instruction_mut(Pc(0)).unwrap().p4 = P4::KeyInfo(sorter_key());
    let memory = DbMemory::default().memory();
    let failure = DbError::new(ResultCode::IOERR_NOMEM, "");
    let mut host = Host {
        memory: Some(memory.clone()),
        sorter_error: Some(failure.clone()),
        virtual_close_setup_error: Some(DbError::new(ResultCode::LOCKED, "xClose unavailable")),
        ..Host::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    open_virtual_cursor(&mut vm, &mut host, 7);
    assert_eq!(vm.step(&mut host).err(), Some(failure.clone()));
    assert!(vm.is_active());
    assert!(!memory.malloc_failed());
    assert!(host.finished.is_empty());

    host.virtual_close_setup_error = None;
    assert_eq!(vm.step(&mut host).err(), Some(failure));
    assert!(!vm.is_active());
    assert_eq!(
        host.abort_events.last(),
        Some(&AbortEvent::Halt(ResultCode::IOERR_NOMEM, false))
    );
    assert!(memory.malloc_failed());
}

fn sorter_key() -> Arc<KeyInfo> {
    Arc::new(KeyInfo::Index {
        encoding: Encoding::Utf8,
        key_fields: 2,
        fields: (0..2)
            .map(|_| KeyField {
                collation: KeyCollation::IntrinsicBinary,
                sort: SortFlags::default(),
            })
            .collect(),
    })
}

#[test]
fn sorter_open_passes_key_and_prefix_and_replaces_the_cursor() {
    use Opcode::*;
    let mut build = builder(
        ProgramLayout {
            registers: 2,
            cursors: 1,
            result_columns: 2,
            ..ProgramLayout::default()
        },
        &[
            (SorterOpen, 0, 2, 1),
            (Sequence, 0, 1, 0),
            (SorterOpen, 0, 2, 0),
            (Sequence, 0, 2, 0),
            (ResultRow, 1, 2, 0),
            (Close, 0, 0, 0),
        ],
    );
    let key = sorter_key();
    for pc in [Pc(0), Pc(2)] {
        build.instruction_mut(pc).unwrap().p4 = P4::KeyInfo(Arc::clone(&key));
    }

    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    let Step::Row(row) = vm.step(&mut host).unwrap() else {
        panic!("expected sequence values from both sorter cursors");
    };
    assert_eq!([row[0].int_value(), row[1].int_value()], [0, 0]);
    let slot = vm.cursor_slot(CursorId(0)).unwrap().as_ref().unwrap();
    assert!(Arc::ptr_eq(slot.execution.key.as_ref().unwrap(), &key));
    assert_eq!(host.sorter_opens.len(), 2);
    for ((actual_key, prefix, closes), expected) in host
        .sorter_opens
        .iter()
        .zip([(NonZeroU16::new(1), 0), (None, 1)])
    {
        assert!(Arc::ptr_eq(actual_key, &key));
        assert_eq!((*prefix, *closes), expected);
    }
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(host.sorter_closes.load(AtomicOrdering::Relaxed), 2);
}

#[test]
fn sorter_open_reports_the_host_error_without_installing_a_cursor() {
    let mut build = builder(
        ProgramLayout {
            cursors: 1,
            ..ProgramLayout::default()
        },
        &[(Opcode::SorterOpen, 0, 2, 0)],
    );
    build.instruction_mut(Pc(0)).unwrap().p4 = P4::KeyInfo(sorter_key());
    let failure = DbError::new(
        ResultCode(ResultCode::IOERR.0 | (5 << 8)),
        "sorter open failed",
    );
    let mut host = Host {
        sorter_error: Some(failure.clone()),
        ..Host::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();

    assert_eq!(vm.step(&mut host).err(), Some(failure.clone()));
    assert_eq!(host.errors, [(Pc(0), failure)]);
    assert!(vm.cursor_slot(CursorId(0)).unwrap().is_none());
    assert_eq!(host.sorter_closes.load(AtomicOrdering::Relaxed), 0);
}

#[test]
fn sorter_yields_ordered_rows_without_index_or_schema_services() {
    use Opcode::*;
    let mut build = builder(
        ProgramLayout {
            registers: 3,
            cursors: 2,
            result_columns: 2,
            ..ProgramLayout::default()
        },
        &[
            (SorterOpen, 0, 2, 0),
            (Integer, 7, 1, 0),
            (Integer, 42, 2, 0),
            (MakeRecord, 1, 2, 3),
            (SorterInsert, 0, 3, 0),
            (Integer, 2, 1, 0),
            (Integer, 19, 2, 0),
            (MakeRecord, 1, 2, 3),
            (SorterInsert, 0, 3, 0),
            (OpenPseudo, 1, 3, 2),
            (SorterSort, 0, 16, 0),
            (SorterData, 0, 3, 1),
            (Column, 1, 0, 1),
            (Column, 1, 1, 2),
            (ResultRow, 1, 2, 0),
            (SorterNext, 0, 11, 0),
            (Halt, 0, 0, 0),
        ],
    );
    build.instruction_mut(Pc(0)).unwrap().p4 = P4::KeyInfo(sorter_key());
    let mut host = Host {
        real_sorter: true,
        ..Host::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    for expected in [[2, 19], [7, 42]] {
        let Step::Row(row) = vm.step(&mut host).unwrap() else {
            panic!("expected a sorted row");
        };
        assert_eq!([row[0].int_value(), row[1].int_value()], expected);
    }
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(vm.statement_status(VmCounter::Sort, false), 1);
}

#[test]
fn sorter_compare_failure_aborts_before_either_branch_and_closes_the_sorter() {
    use Opcode::*;
    let mut build = builder(
        ProgramLayout {
            registers: 1,
            cursors: 1,
            result_columns: 1,
            ..Default::default()
        },
        &[
            (SorterOpen, 0, 1, 0),
            (SorterSort, 0, 5, 0),
            (SorterCompare, 0, 4, 1),
            (ResultRow, 1, 1, 0),
            (ResultRow, 1, 1, 0),
            (Halt, 0, 0, 0),
        ],
    );
    build.instruction_mut(Pc(0)).unwrap().p4 = P4::KeyInfo(sorter_key());
    build.instruction_mut(Pc(2)).unwrap().p4 = P4::Int32(1);
    let failure = DbError::new(
        ResultCode(ResultCode::IOERR.0 | 1 << 8),
        "compare prefix failed",
    );
    let mut host = Host {
        sorter_compare_error: Some(failure.clone()),
        ..Default::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    vm.register_mut(Register(1))
        .unwrap()
        .set_value(Value::Blob(vec![2, 8]));
    assert_eq!(vm.step(&mut host).err(), Some(failure.clone()));
    assert_eq!(host.errors, [(Pc(2), failure)]);
    assert_eq!(
        (host.rows, host.sorter_closes.load(AtomicOrdering::Relaxed)),
        (0, 1)
    );
}

#[test]
fn sticky_oom_at_result_row_preserves_the_journal_and_skips_trace() {
    use Opcode::*;
    let memory = DbMemory::default().memory();
    let callback_memory = memory.clone();
    let mut build = builder(
        scalar_layout(),
        &[(Function, 0, 0, 1), (ResultRow, 1, 1, 0), (Halt, 0, 0, 0)],
    );
    build.instruction_mut(Pc(0)).unwrap().p4 = P4::FunctionCall {
        function: Arc::new(FuncDef {
            implementation: FunctionImplementation::Scalar(Arc::new(move |_, _| {
                callback_memory.oom_fault();
            })),
            ..FuncDef::disabled(Arc::from(&b"oom"[..]), 0, Encoding::Utf8)
        }),
        argc: 0,
    };
    let mut host = Host {
        memory: Some(memory),
        ..Default::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    let token = NonZeroU32::MIN;
    vm.statement_journal = Some(token);
    assert_eq!(vm.step(&mut host).err().unwrap().code, ResultCode::NOMEM);
    assert_eq!(host.errors[0].0, Pc(1));
    assert_eq!(host.rows, 0);
    assert!(host.released_journals.is_empty());
    assert_eq!(host.finished_journals, [Some(token)]);
}

#[test]
fn callback_conversion_changes_the_original_argument_for_the_next_call() {
    use crate::vdbeapi::{value_numeric_type, ValueType};
    use Opcode::*;
    let convert = Arc::new(
        |ctx: &mut dyn core::sqliteint::MutableFunctionContext<'_>| {
            assert_eq!(
                value_numeric_type(&mut ctx.arguments_mut()[0]).unwrap(),
                ValueType::Integer
            );
        },
    );
    for aggregate in [false, true] {
        let convert = if aggregate {
            FunctionImplementation::aggregate_mut(convert.clone(), Arc::new(|_| {}), None)
        } else {
            FunctionImplementation::scalar_mut(convert.clone())
        };
        let convert = Arc::new(FuncDef {
            implementation: convert,
            ..FuncDef::disabled(Arc::from(&b"numeric_type"[..]), 1, Encoding::Utf8)
        });
        let inspect = Arc::new(FuncDef {
            implementation: FunctionImplementation::Scalar(Arc::new(|ctx, args| {
                ctx.set_result(Value::Integer(i64::from(
                    !args[0].is_text() && args[0].int_value() == 42,
                )));
            })),
            ..FuncDef::disabled(Arc::from(&b"is_integer"[..]), 1, Encoding::Utf8)
        });
        let mut build = builder(
            ProgramLayout {
                registers: 3,
                result_columns: 1,
                ..Default::default()
            },
            &[
                (String8, 0, 1, 0),
                (if aggregate { AggStep } else { Function }, 0, 1, 2),
                (Function, 0, 1, 3),
                (ResultRow, 3, 1, 0),
                (Halt, 0, 0, 0),
            ],
        );
        build.instruction_mut(Pc(0)).unwrap().p4 = P4::Bytes(Arc::from(&b"42"[..]));
        let call = build.instruction_mut(Pc(1)).unwrap();
        call.p5 = u16::from(aggregate);
        call.p4 = if aggregate {
            P4::Function(convert)
        } else {
            P4::FunctionCall {
                function: convert,
                argc: 1,
            }
        };
        build.instruction_mut(Pc(2)).unwrap().p4 = P4::FunctionCall {
            function: inspect,
            argc: 1,
        };
        let mut host = Host::default();
        let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
        assert_eq!(row_value(&mut vm, &mut host), 1);
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    }
}

#[test]
fn cursor_opcodes_use_base_host_and_halt_ignores_consumed_sorter_status() {
    use Opcode::*;
    let mut build = builder(
        ProgramLayout {
            registers: 1,
            cursors: 2,
            result_columns: 1,
            ..Default::default()
        },
        &[
            (Rowid, 0, 1, 0),
            (SorterOpen, 1, 1, 0),
            (ResultRow, 1, 1, 0),
            (Halt, 0, 0, 0),
        ],
    );
    build.instruction_mut(Pc(1)).unwrap().p4 = P4::KeyInfo(sorter_key());
    let mut host = Host {
        virtual_rowid: Some(51),
        sorter_close_error: Some(DbError::new(ResultCode::IOERR, "consumed sorter")),
        ..Default::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    open_virtual_cursor(&mut vm, &mut host, 7);
    assert_eq!(row_value(&mut vm, &mut host), 51);
    assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    assert_eq!(host.finished, [(ConflictAction::None, None, 0)]);
    assert_eq!(host.sorter_closes.load(AtomicOrdering::Relaxed), 1);
}

#[test]
fn halt_does_not_close_later_virtual_slots_before_a_blocked_slot() {
    use Opcode::*;
    let mut build = builder(
        ProgramLayout {
            cursors: 2,
            ..Default::default()
        },
        &[(VOpen, 0, 0, 0), (VOpen, 1, 0, 0), (Halt, 0, 0, 0)],
    );
    for (pc, table) in [(0, 7), (1, 8)] {
        build.instruction_mut(Pc(pc)).unwrap().p4 = P4::VirtualTable(VirtualTableId(table));
    }
    let failure = DbError::new(ResultCode::LOCKED, "first xClose admission failed");
    let mut host = Host {
        first_cursor_close_error: Some(failure.clone()),
        ..Default::default()
    };
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    assert_eq!(vm.step(&mut host).err(), Some(failure.clone()));
    assert!(host.virtual_closes.is_empty());
    assert_eq!(vm.step(&mut host).err(), Some(failure));
    assert_eq!(
        host.virtual_closes
            .iter()
            .map(|(id, _)| id.0)
            .collect::<Vec<_>>(),
        [7, 8]
    );
    assert!(host.virtual_cursors.is_empty());
}

#[test]
fn native_sorter_compares_unique_prefixes_without_index_or_schema_services() {
    use Opcode::*;
    for (current, probe, equal) in [
        (Some(7), Some(7), 1),
        (Some(7), Some(8), 0),
        (None, None, 0),
        (Some(7), None, 0),
    ] {
        let load =
            |value: Option<i32>| value.map_or((Null, 0, 1, 0), |value| (Integer, value, 1, 0));
        let mut build = builder(
            ProgramLayout {
                registers: 3,
                cursors: 1,
                result_columns: 1,
                ..ProgramLayout::default()
            },
            &[
                (SorterOpen, 0, 2, 0),
                load(current),
                (Integer, 42, 2, 0),
                (MakeRecord, 1, 2, 3),
                (SorterInsert, 0, 3, 0),
                load(probe),
                (Integer, 99, 2, 0),
                (MakeRecord, 1, 2, 3),
                (SorterSort, 0, 14, 0),
                (SorterCompare, 0, 12, 3),
                (Integer, 1, 1, 0),
                (Goto, 0, 13, 0),
                (Integer, 0, 1, 0),
                (ResultRow, 1, 1, 0),
                (Halt, 0, 0, 0),
            ],
        );
        build.instruction_mut(Pc(0)).unwrap().p4 = P4::KeyInfo(sorter_key());
        build.instruction_mut(Pc(9)).unwrap().p4 = P4::Int32(1);
        let mut host = Host {
            real_sorter: true,
            ..Host::default()
        };
        let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
        assert_eq!(row_value(&mut vm, &mut host), equal);
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    }
}

#[test]
fn pseudo_cursor_sequence_and_overflow_limit_compose_across_families() {
    use Opcode::*;
    let mut build = builder(
        ProgramLayout {
            registers: 3,
            cursors: 1,
            result_columns: 3,
            ..ProgramLayout::default()
        },
        &[
            (OpenPseudo, 0, 0, 0),
            (Sequence, 0, 1, 0),
            (Sequence, 0, 2, 0),
            (Close, 0, 0, 0),
            (Integer, 1, 3, 0),
        ],
    );
    build
        .emit(Instruction::with_packed_bits(
            Int64,
            Register(2),
            i64::MAX as u64,
        ))
        .unwrap();
    build.emit(Instruction::new(OffsetLimit, 2, 2, 3)).unwrap();
    build.emit(Instruction::new(ResultRow, 1, 3, 0)).unwrap();
    let mut host = Host::default();
    let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
    let Step::Row(row) = vm.step(&mut host).unwrap() else {
        panic!("expected row")
    };
    assert_eq!(
        [row[0].int_value(), row[1].int_value(), row[2].int_value()],
        [0, -1, 1]
    );
}

#[test]
fn each_active_opcode_has_exactly_one_dispatch_family() {
    use Opcode::*;
    for &opcode in Opcode::ALL {
        let families = [
            control::handles(opcode),
            registers::handles(opcode),
            transaction_cursor::handles(opcode),
            sorter_index_schema::handles(opcode),
            aggregate_vtab_misc::handles(opcode),
        ];
        let active = !matches!(
            opcode,
            Offset | ColumnsUsed | CursorHint | ReleaseReg | Abortable
        );
        assert_eq!(
            families.into_iter().filter(|handled| *handled).count(),
            usize::from(active),
            "{}",
            opcode.name(),
        );
    }
}
