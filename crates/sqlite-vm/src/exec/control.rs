use std::cell::Cell;

use core::malloc::DbMemory;
use core::printf::{sqlite3_vmprintf_for_connection, PrintfArg, PrintfContext};
use core::sqliteint::{ConflictAction, DbError, DbResult, Encoding, Pc, Register, ResultCode};

use crate::opcodes::Opcode;
use crate::program::{invalid, Instruction, P4};
use crate::vdbe::{unsupported, Flow, VmHost, VmState};

pub(crate) const fn handles(opcode: Opcode) -> bool {
    use Opcode::*;
    matches!(
        opcode,
        Goto | Gosub | Return | InitCoroutine | Yield | EndCoroutine | HaltIfNull | Halt
    )
}

pub(crate) fn run(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    match op.opcode {
        Opcode::Goto => Ok(Flow::JumpWithInterrupt(op.p2.as_address()?)),
        Opcode::Gosub => {
            let target = op.p2.as_address()?;
            let pc = vm.active_pc();
            vm.register_mut(op.p1.as_register()?)?
                .set_int64(i64::from(pc.0));
            Ok(Flow::JumpWithInterrupt(target))
        }
        Opcode::Return => {
            let address = vm.register(op.p1.as_register()?)?.as_integer();
            match address {
                Some(saved) => Ok(Flow::Jump(resume_after(vm, saved)?)),
                None if op.p3.as_i32()? != 0 => Ok(Flow::Next),
                None => Err(invalid("Return requires an integer continuation")),
            }
        }
        Opcode::InitCoroutine => {
            let entry = op.p3.as_address()?;
            let skip = op.p2.as_address()?;
            vm.register_mut(op.p1.as_register()?)?
                .set_int64(i64::from(entry.0) - 1);
            Ok(if skip == Pc(0) {
                Flow::Next
            } else {
                Flow::Jump(skip)
            })
        }
        Opcode::Yield => {
            let register = op.p1.as_register()?;
            let target = resume_after(vm, coroutine_address(vm, register)?)?;
            let pc = vm.active_pc();
            vm.register_mut(register)?.set_int64(i64::from(pc.0));
            Ok(Flow::Jump(target))
        }
        Opcode::EndCoroutine => {
            let register = op.p1.as_register()?;
            let caller = u32::try_from(coroutine_address(vm, register)?)
                .ok()
                .and_then(|pc| vm.active_instruction(Pc(pc)))
                .filter(|caller| caller.opcode == Opcode::Yield)
                .ok_or_else(|| invalid("EndCoroutine requires a Yield caller"))?;
            let target = caller.p2.as_address()?;
            let pc = vm.active_pc();
            vm.register_mut(register)?.set_int64(i64::from(pc.0) - 1);
            Ok(Flow::Jump(target))
        }
        Opcode::HaltIfNull if !vm.register(op.p3.as_register()?)?.is_null() => Ok(Flow::Next),
        Opcode::Halt | Opcode::HaltIfNull => halt(vm, op, host),
        other => Err(unsupported(other)),
    }
}

fn coroutine_address(vm: &VmState, register: Register) -> DbResult<i64> {
    vm.register(register)?
        .as_integer()
        .ok_or_else(|| invalid("coroutine requires an integer continuation"))
}

fn resume_after(vm: &VmState, saved: i64) -> DbResult<Pc> {
    // Continuations store the PC before the next instruction. This permits
    // -1 for entry at zero and a jump to the implicit Halt at program end.
    saved
        .checked_add(1)
        .and_then(|pc| u32::try_from(pc).ok())
        .filter(|&pc| (pc as usize) <= vm.active_program().instructions().len())
        .map(Pc)
        .ok_or_else(|| invalid("continuation is outside the active frame"))
}

fn halt(vm: &mut VmState, op: &Instruction, host: &dyn VmHost) -> DbResult<Flow> {
    let code = ResultCode(op.p1.as_i32()?);
    let action = match op.p2.as_i32()? {
        0 => ConflictAction::None,
        1 => ConflictAction::Rollback,
        2 => ConflictAction::Abort,
        3 => ConflictAction::Fail,
        4 => ConflictAction::Ignore,
        5 => ConflictAction::Replace,
        _ => return Err(invalid("invalid Halt conflict action")),
    };
    if code == ResultCode::OK {
        return Ok(if vm.is_root_frame() {
            Flow::Halt {
                error: None,
                action,
            }
        } else {
            Flow::ReturnFrame {
                ignore: action == ConflictAction::Ignore,
            }
        });
    }

    let error = match halt_message(vm, op, host) {
        Ok(message) => DbError::from_bytes(code, message),
        // SQLite promotes a message-allocation failure to NOMEM without
        // changing the opcode's error action.
        Err(error) if error.code == ResultCode::NOMEM => error,
        // An oversized diagnostic is discarded without changing the halt code.
        Err(error) if error.code == ResultCode::TOOBIG => {
            return Ok(Flow::HaltWithoutMessage { code, action });
        }
        Err(error) => return Err(error),
    };
    Ok(Flow::Halt {
        error: Some(error),
        action,
    })
}

fn halt_message(vm: &mut VmState, op: &Instruction, host: &dyn VmHost) -> DbResult<Vec<u8>> {
    let maximum = u32::try_from(host.make_cell().length_limit()).unwrap_or(u32::MAX);
    let memory = host
        .connection_memory()
        .unwrap_or_else(|| DbMemory::default().memory());
    let mut context = PrintfContext::default();
    let mut format = |pattern: &[u8], args: &[PrintfArg<'_>]| {
        sqlite3_vmprintf_for_connection(&memory, maximum, pattern, args, &mut context)
    };

    let formatted = if matches!(op.p4, P4::None) && op.p3.as_i32()? > 0 {
        let cell = vm.register_mut(op.p3.as_register()?)?;
        let detail = cell.value_text(Encoding::Utf8)?;
        format(b"%s", &[PrintfArg::Text(detail)])?
    } else {
        let detail = match &op.p4 {
            P4::None => None,
            P4::Bytes(bytes) => Some(bytes.as_ref()),
            _ => return Err(invalid("Halt P4 must be an error string")),
        };
        let constraint: &[u8] = match op.p5 {
            0 => b"",
            1 => b"NOT NULL",
            2 => b"UNIQUE",
            3 => b"CHECK",
            4 => b"FOREIGN KEY",
            _ => return Err(invalid("invalid Halt constraint kind")),
        };
        if constraint.is_empty() {
            format(b"%s", &[PrintfArg::Text(detail)])?
        } else {
            let prefix = format(
                b"%s constraint failed",
                &[PrintfArg::Text(Some(constraint))],
            )?;
            if detail.is_some() {
                // %z starts with the existing allocation, not a fresh stack buffer.
                let prefix = Cell::new(Some(prefix));
                format(
                    b"%z: %s",
                    &[PrintfArg::OwnedText(&prefix), PrintfArg::Text(detail)],
                )?
            } else {
                prefix
            }
        }
    };
    let mut message = Vec::new();
    message
        .try_reserve_exact(formatted.len())
        .inspect_err(|_| {
            memory.oom_fault();
        })?;
    message.extend_from_slice(&formatted);
    Ok(message)
}

#[cfg(test)]
mod tests {
    use std::{num::NonZeroU32, sync::Arc};

    use core::malloc::{ConnectionMemory, Heap};
    use core::sqliteint::{InterruptFlag, Value};
    use core::vdbemem::{Mem, ValueSettings};

    use crate::program::{Program, ProgramBuilder, ProgramLayout};
    use crate::vdbe::{HaltContext, HaltOutcome, ProgressHook, Step, TriggerCounters, VmSite};

    use super::*;

    #[derive(Default)]
    struct Host {
        interrupt: InterruptFlag,
        value_settings: ValueSettings,
        memory: Option<ConnectionMemory>,
        progress: Option<(NonZeroU32, fn() -> bool)>,
        counters: TriggerCounters,
        abort: Option<(VmSite, ResultCode)>,
        finished: Option<(ConflictAction, Option<ResultCode>)>,
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn make_cell(&self) -> Mem<'static> {
            Mem::new(self.value_settings)
        }

        fn connection_memory(&self) -> Option<ConnectionMemory> {
            self.memory.clone()
        }

        fn progress_hook(&mut self) -> Option<ProgressHook<'_>> {
            let (interval, callback) = self.progress.as_mut()?;
            Some((*interval, callback))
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

        fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome {
            self.finished = Some((halt.action, halt.error.map(|error| error.code)));
            HaltOutcome::Complete
        }

        fn report_abort(&mut self, site: VmSite, error: &DbError) {
            self.abort = Some((site, error.code));
        }
    }

    fn builder(ops: &[(Opcode, i32, i32, i32)]) -> ProgramBuilder {
        let mut builder = ProgramBuilder::new(ProgramLayout {
            registers: 2,
            result_columns: 1,
            ..ProgramLayout::default()
        });
        for &(opcode, p1, p2, p3) in ops {
            builder.emit(Instruction::new(opcode, p1, p2, p3)).unwrap();
        }
        builder
    }

    fn program(ops: &[(Opcode, i32, i32, i32)]) -> Arc<Program> {
        Arc::new(builder(ops).finish().unwrap())
    }

    fn row(vm: &mut VmState, host: &mut Host) -> Option<i64> {
        let Step::Row(row) = vm.step(host).unwrap() else {
            panic!("expected a row");
        };
        row[0].as_integer()
    }

    #[test]
    fn goto_checks_progress_before_the_implicit_halt() {
        let program = program(&[(Opcode::Goto, 0, 1, 0)]);
        let mut host = Host::default();
        let mut vm = VmState::new(program.clone(), &host).unwrap();
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
        assert_eq!(vm.vm_steps(), 2);

        host.progress = Some((NonZeroU32::MIN, || true));
        let mut vm = VmState::new(program, &host).unwrap();
        assert_eq!(
            vm.step(&mut host).err().unwrap().code,
            ResultCode::INTERRUPT
        );
        assert_eq!(host.abort.unwrap().0.opcode, Opcode::Goto);
        assert_eq!(vm.vm_steps(), 1);
    }

    #[test]
    fn gosub_saves_the_call_site_and_checks_progress_before_entering() {
        use Opcode::*;
        let program = program(&[
            (Goto, 1, 2, 0),
            (Halt, ResultCode::ERROR.0, 2, 0),
            (Gosub, 1, 5, 0),
            (ResultRow, 1, 1, 0),
            (Halt, 0, 0, 0),
            (Return, 1, 5, 0),
        ]);
        let mut host = Host::default();
        let mut vm = VmState::new(program.clone(), &host).unwrap();
        assert_eq!(row(&mut vm, &mut host), Some(2));
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));

        host.progress = Some((NonZeroU32::new(2).unwrap(), || true));
        let mut vm = VmState::new(program, &host).unwrap();
        assert_eq!(
            vm.step(&mut host).err().unwrap().code,
            ResultCode::INTERRUPT
        );
        assert_eq!(host.abort.unwrap().0.opcode, Gosub);
        assert_eq!(vm.vm_steps(), 2);
    }

    #[test]
    fn optional_return_never_coerces_noninteger_registers() {
        use Opcode::*;
        let guarded = program(&[
            (Return, 1, 3, 1),
            (ResultRow, 1, 1, 0),
            (Halt, 0, 0, 0),
            (Halt, ResultCode::ERROR.0, 2, 0),
        ]);
        let mut host = Host::default();
        for value in [
            Value::Null,
            Value::IntReal(2),
            Value::Real(2.0),
            Value::Text {
                bytes: b"2".to_vec(),
                encoding: Encoding::Utf8,
            },
        ] {
            let mut vm = VmState::new(guarded.clone(), &host).unwrap();
            *vm.register_mut(Register(1)).unwrap() =
                Mem::from_value(value, ValueSettings::default());
            assert_eq!(row(&mut vm, &mut host), None);
        }

        let strict = program(&[(Return, 1, 0, 0)]);
        let mut vm = VmState::new(strict, &host).unwrap();
        assert_eq!(vm.step(&mut host).err().unwrap().code, ResultCode::INTERNAL);
    }

    #[test]
    fn exhausted_coroutine_uses_each_callers_exit_target() {
        use Opcode::*;
        let program = program(&[
            (InitCoroutine, 1, 6, 1),
            (Integer, 10, 2, 0),
            (Yield, 1, 0, 0),
            (Integer, 20, 2, 0),
            (Yield, 1, 0, 0),
            (EndCoroutine, 1, 0, 0),
            (Yield, 1, 9, 0),
            (ResultRow, 2, 1, 0),
            (Goto, 0, 6, 0),
            (ResultRow, 1, 1, 0),
            (Yield, 1, 12, 0),
            (Halt, ResultCode::ERROR.0, 2, 0),
            (Halt, 0, 0, 0),
        ]);
        let mut host = Host::default();
        let mut vm = VmState::new(program, &host).unwrap();
        assert_eq!(row(&mut vm, &mut host), Some(10));
        assert_eq!(row(&mut vm, &mut host), Some(20));
        assert_eq!(row(&mut vm, &mut host), Some(4));
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    }

    #[test]
    fn coroutine_entry_at_zero_and_invalid_continuations() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = VmState::new(program(&[(Noop, 0, 0, 0)]), &host).unwrap();
        let init = Instruction::new(InitCoroutine, 1, 0, 0);
        assert!(matches!(run(&mut vm, &init, &mut host), Ok(Flow::Next)));
        assert_eq!(vm.register(Register(1)).unwrap().as_integer(), Some(-1));
        let yield_op = Instruction::new(Yield, 1, 0, 0);
        assert!(matches!(
            run(&mut vm, &yield_op, &mut host),
            Ok(Flow::Jump(Pc(0)))
        ));
        assert_eq!(vm.register(Register(1)).unwrap().as_integer(), Some(0));

        for (opcode, address) in [(Yield, i64::MAX), (Yield, -2), (EndCoroutine, 0)] {
            let mut vm = VmState::new(program(&[(opcode, 1, 0, 0)]), &host).unwrap();
            vm.register_mut(Register(1)).unwrap().set_int64(address);
            assert_eq!(vm.step(&mut host).err().unwrap().code, ResultCode::INTERNAL);
        }
    }

    #[test]
    fn halt_if_null_gates_the_constraint_and_keeps_its_action() {
        use Opcode::*;
        let code = ResultCode(1299);
        let mut build = builder(&[(HaltIfNull, code.0, 2, 1), (ResultRow, 1, 1, 0)]);
        let op = build.instruction_mut(Pc(0)).unwrap();
        op.p4 = P4::Bytes(Arc::from(&b"t.\xff\0ignored"[..]));
        op.p5 = 1;
        let program = Arc::new(build.finish().unwrap());
        let mut host = Host::default();
        let mut vm = VmState::new(program.clone(), &host).unwrap();
        vm.register_mut(Register(1)).unwrap().set_int64(42);
        assert_eq!(row(&mut vm, &mut host), Some(42));
        assert!(host.finished.is_none());

        let mut vm = VmState::new(program, &host).unwrap();
        let error = vm.step(&mut host).err().unwrap();
        assert_eq!(error.code, code);
        assert_eq!(error.message_bytes(), b"NOT NULL constraint failed: t.\xff");
        assert_eq!(host.finished, Some((ConflictAction::Abort, Some(code))));
        assert_eq!(vm.reset(&mut host), Err(error));
    }

    #[test]
    fn halt_renders_register_detail_before_a_constraint_prefix() {
        let mut build = builder(&[(Opcode::Halt, ResultCode::CONSTRAINT_TRIGGER.0, 3, 1)]);
        build.instruction_mut(Pc(0)).unwrap().p5 = 3;
        let mut host = Host::default();
        let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
        vm.register_mut(Register(1)).unwrap().set_int64(i64::MIN);
        let error = vm.step(&mut host).err().unwrap();
        assert_eq!(error.code, ResultCode::CONSTRAINT_TRIGGER);
        assert_eq!(error.message_bytes(), b"-9223372036854775808");
        assert_eq!(
            host.finished,
            Some((ConflictAction::Fail, Some(error.code)))
        );
    }

    #[test]
    fn halt_omits_detail_that_cannot_grow_within_the_length_limit() {
        let code = ResultCode::CONSTRAINT_TRIGGER;
        for (limit, length, fits) in [
            (30, 69, true),
            (30, 70, false),
            (80, 79, true),
            (80, 80, false),
        ] {
            let detail = vec![b'x'; length];
            let mut build = builder(&[(Opcode::Halt, code.0, 3, 0)]);
            build.instruction_mut(Pc(0)).unwrap().p4 = P4::Bytes(Arc::from(detail.as_slice()));
            let mut host = Host {
                value_settings: ValueSettings {
                    length_limit: limit,
                    ..ValueSettings::default()
                },
                ..Host::default()
            };
            let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
            let error = vm.step(&mut host).err().unwrap();
            assert_eq!(error.code, code);
            assert_eq!(error.message_bytes(), if fits { &detail[..] } else { b"" });
            assert_eq!(host.finished, Some((ConflictAction::Fail, Some(code))));
        }
    }

    #[test]
    fn progress_interrupt_defaults_a_discarded_halt_message_but_keeps_an_empty_one() {
        let code = ResultCode::CONSTRAINT_TRIGGER;
        let oversized = [b'x'; 80];
        for (detail, expected) in [
            (oversized.as_slice(), b"interrupted".as_slice()),
            (b"".as_slice(), b"".as_slice()),
        ] {
            let mut build = builder(&[(Opcode::Halt, code.0, 3, 0)]);
            build.instruction_mut(Pc(0)).unwrap().p4 = P4::Bytes(Arc::from(detail));
            let mut host = Host {
                value_settings: ValueSettings {
                    length_limit: 80,
                    ..ValueSettings::default()
                },
                progress: Some((NonZeroU32::MIN, || true)),
                ..Default::default()
            };
            let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();

            let interrupted = DbError::from_bytes(ResultCode::INTERRUPT, expected);
            assert_eq!(vm.step(&mut host).err(), Some(interrupted.clone()));
            assert_eq!(vm.reset(&mut host), Err(interrupted));
            assert_eq!(host.finished, Some((ConflictAction::Fail, Some(code))));
        }
    }

    #[test]
    fn constraint_detail_reuses_the_prefix_allocation_subject_to_the_length_limit() {
        let code = ResultCode::CONSTRAINT_TRIGGER;
        let mut build = builder(&[(Opcode::Halt, code.0, 3, 0)]);
        let op = build.instruction_mut(Pc(0)).unwrap();
        op.p4 = P4::Bytes(Arc::from([b'x'; 40].as_slice()));
        op.p5 = 3;
        let mut host = Host {
            memory: Some(DbMemory::new(Heap::new(true), Arc::default()).memory()),
            value_settings: ValueSettings {
                length_limit: 50,
                ..ValueSettings::default()
            },
            ..Host::default()
        };
        let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
        let error = vm.step(&mut host).err().unwrap();
        assert_eq!(error.code, code);
        assert_eq!(error.message_bytes(), b"");
        assert_eq!(host.finished, Some((ConflictAction::Fail, Some(code))));
    }

    #[test]
    fn halt_reports_original_code_when_constraint_detail_allocation_fails() {
        let code = ResultCode::CONSTRAINT_TRIGGER;
        let heap = Heap::new(true);
        let memory = DbMemory::new(heap.clone(), Arc::default()).memory();
        let mut host = Host {
            memory: Some(memory.clone()),
            ..Host::default()
        };
        let mut build = builder(&[(Opcode::Halt, code.0, 1, 0)]);
        let op = build.instruction_mut(Pc(0)).unwrap();
        op.p4 = P4::Bytes(Arc::from([b'x'; 100].as_slice()));
        op.p5 = 4;
        let mut vm = VmState::new(Arc::new(build.finish().unwrap()), &host).unwrap();
        heap.set_allocation_fault(Some(Arc::new(|size| size >= 100)));

        assert_eq!(vm.step(&mut host).err().unwrap().code, ResultCode::NOMEM);
        assert!(memory.malloc_failed());
        assert_eq!(host.abort.unwrap().1, code);
        assert_eq!(
            host.finished,
            Some((ConflictAction::Rollback, Some(ResultCode::NOMEM)))
        );
    }

    #[test]
    fn halt_preserves_its_action_when_rendering_register_detail_runs_out_of_memory() {
        let heap = Heap::new(true);
        let mut memory = DbMemory::new(heap.clone(), Arc::default());
        memory.configure_lookaside(0, 0).unwrap();
        heap.hard_heap_limit(1);

        let mut host = Host::default();
        let mut vm = VmState::new(
            program(&[(Opcode::Halt, ResultCode::CONSTRAINT_TRIGGER.0, 3, 1)]),
            &host,
        )
        .unwrap();
        *vm.register_mut(Register(1)).unwrap() =
            Mem::from_value(Value::Integer(42), ValueSettings::default())
                .with_memory(memory.memory());

        let error = vm.step(&mut host).err().unwrap();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert_eq!(
            host.finished,
            Some((ConflictAction::Fail, Some(error.code)))
        );
    }
}
