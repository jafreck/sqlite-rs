//! Execution entry and instruction dispatch (`vdbe.c` lines 906-1110).

use core::sqliteint::{DbError, DbResult, Pc, ResultCode};

use crate::exec::exit::{AbortError, Progress};
use crate::opcodes::Opcode;
use crate::program::{invalid, Instruction};
use crate::vdbe::{VmHost, VmSite, VmState};

/// Run inside the root program's B-tree admission scope, including on resume.
/// The spine supplies frame depth and combines opcode dispatch with flow
/// advancement. It handles the outcome and final progress check before leaving
/// admission.
pub(crate) fn execute<T>(
    vm: &mut VmState,
    host: &mut dyn VmHost,
    frame_depth: impl Fn(&VmState) -> usize,
    mut run_instruction: impl FnMut(
        &mut VmState,
        &Instruction,
        &mut dyn VmHost,
        VmSite,
        &mut Progress,
        Pc,
    ) -> DbResult<Option<T>>,
) -> (Result<T, AbortError>, VmSite, Progress) {
    let mut progress = Progress::new(vm.vm_steps(), host);
    let preflight = prepare_entry(vm, host);
    let entry = vm.active_pc();
    let site = |vm: &VmState, pc, opcode| VmSite {
        pc,
        opcode,
        frame_depth: frame_depth(vm),
    };
    if let Err(error) = preflight {
        let pc = Pc(0);
        let opcode = vm
            .active_instruction(pc)
            .map_or(Opcode::Halt, |op| op.opcode);
        return (Err(error), site(vm, pc, opcode), progress);
    }

    loop {
        let pc = vm.active_pc();
        let op = match fetch_instruction(vm, pc) {
            Ok(op) => op,
            Err(error) => return (Err(error.into()), site(vm, pc, Opcode::Halt), progress),
        };
        let site = site(vm, pc, op.opcode);
        progress.record_step();
        match run_instruction(vm, &op, host, site, &mut progress, entry) {
            Ok(Some(exit)) => return (Ok(exit), site, progress),
            Ok(None) => {}
            Err(error) => return (Err(error.into()), site, progress),
        }
    }
}

fn prepare_entry(vm: &mut VmState, host: &mut dyn VmHost) -> Result<(), AbortError> {
    if vm.resume_execution() {
        if let Some(memory) = host.connection_memory() {
            memory.oom_fault();
        }
        return Err(DbError::new(ResultCode::NOMEM, "out of memory").into());
    }
    debug_assert!(vm.program().is_reader() || vm.program().read_only());
    host.reset_busy_count();
    if host.interrupt_flag().load() {
        return Err(ResultCode::INTERRUPT.into());
    }
    Ok(())
}

fn fetch_instruction(vm: &VmState, pc: Pc) -> DbResult<Instruction> {
    match vm.active_instruction(pc) {
        Some(op) => Ok(op.clone()),
        // The builder permits the end of the program as an implicit Halt.
        None if pc.0 as usize == vm.active_program().instructions().len() => {
            Ok(Instruction::new(Opcode::Halt, 0, 0, 0))
        }
        None => Err(invalid("invalid program counter")),
    }
}

#[cfg(test)]
mod tests {
    use std::{cell::Cell, num::NonZeroU32, rc::Rc, sync::Arc};

    use core::malloc::{ConnectionMemory, DbMemory, Heap};
    use core::sqliteint::InterruptFlag;

    use crate::program::{ProgramBuilder, ProgramLayout};
    use crate::vdbe::{HaltContext, HaltOutcome, ProgressHook, Step, TriggerCounters};

    use super::*;

    #[derive(Debug, Eq, PartialEq)]
    enum Event {
        ProgressHook,
        ResetBusy,
    }

    struct Host {
        interrupt: Arc<InterruptFlag>,
        memory: DbMemory,
        events: Vec<Event>,
        progress: Option<(NonZeroU32, Box<dyn FnMut() -> bool>)>,
        finish_once: Option<HaltOutcome>,
    }

    impl Default for Host {
        fn default() -> Self {
            let interrupt = Arc::new(InterruptFlag::default());
            Self {
                memory: DbMemory::new(Heap::new(false), Arc::clone(&interrupt)),
                interrupt,
                events: Vec::new(),
                progress: None,
                finish_once: None,
            }
        }
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn connection_memory(&self) -> Option<ConnectionMemory> {
            Some(self.memory.memory())
        }

        fn reset_busy_count(&mut self) {
            self.events.push(Event::ResetBusy);
        }

        fn progress_hook(&mut self) -> Option<ProgressHook<'_>> {
            self.events.push(Event::ProgressHook);
            let (interval, callback) = self.progress.as_mut()?;
            Some((*interval, callback.as_mut()))
        }

        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }

        fn publish_trigger_changes(&mut self, _: i64) {}

        fn restore_trigger_counters(&mut self, _: TriggerCounters) {}

        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            self.finish_once.take().unwrap_or(HaltOutcome::Complete)
        }
    }

    fn vm(host: &Host, ops: &[Instruction]) -> VmState {
        let mut build = ProgramBuilder::new(ProgramLayout {
            registers: 1,
            result_columns: 1,
            ..ProgramLayout::default()
        });
        for op in ops {
            build.emit(op.clone()).unwrap();
        }
        VmState::new(Arc::new(build.finish().unwrap()), host).unwrap()
    }

    fn finish<T>(
        host: &mut Host,
        result: Result<T, AbortError>,
        progress: Progress,
    ) -> (Result<T, AbortError>, u32) {
        progress.finish_execution(host, result, |_, _| panic!("unexpected progress abort"))
    }

    #[test]
    fn column_oom_survives_api_exit_and_precedes_interrupt_on_resume() {
        use Opcode::{Halt, Integer, ResultRow};
        let mut host = Host::default();
        let mut vm = vm(
            &host,
            &[
                Instruction::new(Integer, 7, 1, 0),
                Instruction::new(ResultRow, 1, 1, 0),
                Instruction::new(Halt, 0, 0, 0),
            ],
        );
        assert!(matches!(vm.step(&mut host), Ok(Step::Row(_))));
        assert!(host.memory.memory().oom_fault());
        assert_eq!(
            host.memory.allocator().api_exit(ResultCode::OK),
            ResultCode::NOMEM
        );
        assert!(!host.memory.malloc_failed());
        vm.record_column_oom().unwrap();
        host.events.clear();
        host.interrupt_flag().store(true);

        let (result, site, progress) = execute::<()>(
            &mut vm,
            &mut host,
            |_| 0,
            |_, _, _, _, _, _| panic!("dispatch after column OOM"),
        );
        let (result, steps) = finish(&mut host, result, progress);
        assert_eq!(result.unwrap_err().code(), ResultCode::NOMEM);
        assert_eq!(site.pc, Pc(0));
        assert_eq!(steps, 2);
        assert!(host.memory.malloc_failed());
        assert_eq!(host.events, [Event::ProgressHook]);
    }

    #[test]
    fn preexisting_interrupt_stops_before_fetch() {
        let mut host = Host::default();
        let mut vm = vm(&host, &[Instruction::new(Opcode::Noop, 0, 0, 0)]);
        host.interrupt_flag().store(true);

        let (result, site, progress) = execute::<()>(
            &mut vm,
            &mut host,
            |_| 0,
            |_, _, _, _, _, _| panic!("dispatch of an interrupted statement"),
        );
        let (result, steps) = finish(&mut host, result, progress);
        assert_eq!(result.unwrap_err().code(), ResultCode::INTERRUPT);
        assert_eq!((site.pc, site.opcode, steps), (Pc(0), Opcode::Noop, 0));
        assert_eq!(host.events, [Event::ProgressHook, Event::ResetBusy]);
    }

    #[test]
    fn resumed_row_uses_effective_opcode_and_cumulative_progress() {
        use Opcode::{Halt, Integer, ResultRow};
        let calls = Rc::new(Cell::new(0));
        let callback_calls = Rc::clone(&calls);
        let mut host = Host {
            progress: Some((
                NonZeroU32::new(3).unwrap(),
                Box::new(move || {
                    callback_calls.set(callback_calls.get() + 1);
                    false
                }),
            )),
            ..Host::default()
        };
        let mut vm = vm(
            &host,
            &[
                Instruction::new(Integer, 7, 1, 0),
                Instruction::new(ResultRow, 1, 1, 0),
                Instruction::new(Integer, 8, 1, 0),
                Instruction::new(ResultRow, 1, 1, 0),
                Instruction::new(Halt, 0, 0, 0),
            ],
        );
        assert!(matches!(vm.step(&mut host), Ok(Step::Row(row)) if row[0].int_value() == 7));
        assert_eq!(calls.get(), 0);
        host.events.clear();
        vm.with_function_frame(|_, _, _, time| *time = Some(42));
        vm.rewrite_active_instruction(Instruction::new(Integer, 9, 1, 0))
            .unwrap();
        let (result, site, progress) = execute(
            &mut vm,
            &mut host,
            |_| 0,
            |vm, op, _, site, _, entry| {
                assert_eq!((site.pc, site.opcode, entry), (Pc(2), Integer, Pc(2)));
                vm.with_function_frame(|_, _, _, time| assert_eq!(*time, None));
                Ok(Some(op.p1.as_i32()?))
            },
        );
        assert_eq!(site.pc, Pc(2));
        assert_eq!(finish(&mut host, result, progress), (Ok(9), 3));
        assert_eq!(calls.get(), 1);
        assert_eq!(
            host.events,
            [Event::ProgressHook, Event::ResetBusy, Event::ProgressHook]
        );
    }

    #[test]
    fn busy_retry_reenters_at_the_halt_without_replaying_prior_opcodes() {
        use Opcode::{Halt, Noop};
        let busy = DbError::new(ResultCode::BUSY, "database is locked");
        let mut host = Host {
            finish_once: Some(HaltOutcome::Retry(busy.clone())),
            ..Host::default()
        };
        let mut vm = vm(
            &host,
            &[
                Instruction::new(Noop, 0, 0, 0),
                Instruction::new(Halt, 0, 0, 0),
            ],
        );
        assert!(matches!(vm.step(&mut host), Ok(Step::Busy(error)) if error == busy));
        assert_eq!(vm.vm_steps(), 2);
        host.events.clear();
        let (result, site, progress) = execute(
            &mut vm,
            &mut host,
            |_| 0,
            |_, op, _, _, _, entry| {
                assert_eq!((entry, op.opcode), (Pc(1), Halt));
                Ok(Some(()))
            },
        );
        assert_eq!(site.pc, Pc(1));
        assert_eq!(finish(&mut host, result, progress), (Ok(()), 3));
        assert_eq!(host.events, [Event::ProgressHook, Event::ResetBusy]);
    }

    #[test]
    fn end_of_program_resumes_with_a_counted_implicit_halt() {
        let mut host = Host::default();
        let mut at_end = vm(&host, &[Instruction::new(Opcode::ResultRow, 1, 1, 0)]);
        assert!(matches!(at_end.step(&mut host), Ok(Step::Row(_))));
        let (result, site, progress) = execute(
            &mut at_end,
            &mut host,
            |_| 0,
            |_, op, _, _, _, _| Ok(Some(op.opcode)),
        );
        assert_eq!(site.pc, Pc(1));
        assert_eq!(finish(&mut host, result, progress), (Ok(Opcode::Halt), 2));

        assert_eq!(
            fetch_instruction(&at_end, Pc(2)).err(),
            Some(invalid("invalid program counter"))
        );
    }

    #[test]
    fn dispatch_preserves_opcode_errors_and_the_failing_site() {
        let mut host = Host::default();
        let mut vm = vm(&host, &[Instruction::new(Opcode::Noop, 0, 0, 0)]);
        let error = DbError::new(ResultCode::IOERR_NOMEM, "injected error");
        let (result, site, progress) = execute::<()>(
            &mut vm,
            &mut host,
            |_| 2,
            |_, _, _, _, _, _| Err(error.clone()),
        );
        assert_eq!(
            (site.pc, site.opcode, site.frame_depth),
            (Pc(0), Opcode::Noop, 2)
        );
        assert_eq!(finish(&mut host, result, progress), (Err(error.into()), 1));
    }
}
