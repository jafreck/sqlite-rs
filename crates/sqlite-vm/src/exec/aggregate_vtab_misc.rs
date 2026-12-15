//! Aggregate, virtual-table, maintenance and miscellaneous VDBE opcodes.

use std::ops::Range;
use std::sync::Arc;

use core::sqliteint::{
    ArgumentAuxDataStore, CheckpointMode, ConflictAction, CursorId, DbError, DbResult, Encoding,
    FuncDef, FunctionImplementation, NameFlags, Pc, Register, ResultCode, Value, VirtualTableId,
    OPFLAG_NOCHNG, SQLITE_FUNC_ADAPTER_SCOPED, SQLITE_FUNC_BUILTIN, SQLITE_FUNC_INTERNAL,
    SQLITE_FUNC_NEEDCOLL, SQLITE_MAX_DB,
};
use core::util::get_varint32;
use core::vdbemem::{DeterminismRequirement, FunctionHost, Mem, ScalarInvocation, ValueRef};
use storage::btree::{
    mutation, page::sqlite3_btree_last_page, transaction, BtCursor, CursorPosition,
};
use storage::btreeint::TableLockKind;
use storage::pager::{
    JournalMode, PAGER_JOURNALMODE_DELETE, PAGER_JOURNALMODE_MEMORY, PAGER_JOURNALMODE_OFF,
    PAGER_JOURNALMODE_PERSIST, PAGER_JOURNALMODE_QUERY, PAGER_JOURNALMODE_TRUNCATE,
    PAGER_JOURNALMODE_WAL,
};

use crate::exec::exit::AbortError;
use crate::exec::helpers::{allocate_cursor, filter_hash};
use crate::opcodes::Opcode;
use crate::program::{invalid, Instruction, Operand, P4};
use crate::vdbe::{
    register_index, unsupported, BtreeSource, CursorSlot, Flow, VirtualCursorId,
    VirtualTransaction, VmCursor, VmHost, VmState,
};
use crate::vdbeaux::part_02::serial_get;

pub(crate) const fn handles(opcode: Opcode) -> bool {
    use Opcode::*;
    matches!(
        opcode,
        AggInverse
            | AggStep
            | AggStep1
            | AggValue
            | AggFinal
            | Checkpoint
            | JournalMode
            | Vacuum
            | IncrVacuum
            | Pagecount
            | MaxPgcnt
            | Expire
            | CursorLock
            | CursorUnlock
            | TableLock
            | VBegin
            | VCreate
            | VDestroy
            | VOpen
            | VCheck
            | VInitIn
            | VFilter
            | VColumn
            | VNext
            | VRename
            | VUpdate
            | PureFunc
            | Function
            | ClrSubtype
            | GetSubtype
            | SetSubtype
            | FilterAdd
            | Filter
            | Trace
            | Init
            | Noop
            | Explain
    )
}

pub(crate) fn run(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    use Opcode::*;
    match op.opcode {
        AggInverse | AggStep | AggStep1 => aggregate_step(vm, op, host),
        AggValue | AggFinal => aggregate_result(vm, op, host),
        Checkpoint => checkpoint(vm, op, host),
        JournalMode => journal_mode(vm, op, host),
        Vacuum => {
            let destination = (op.p2.as_i32()? != 0)
                .then(|| vm.register(op.p2.as_register()?))
                .transpose()?;
            host.vacuum_database(op.p1.as_database()?, destination)?;
            Ok(Flow::Next)
        }
        IncrVacuum => {
            let (tree, guard, busy) =
                host.btree_with_busy(BtreeSource::Database(op.p1.as_database()?))?;
            if transaction::incremental_vacuum_with_busy(tree, guard, busy)? {
                Ok(Flow::Next)
            } else {
                Ok(Flow::Jump(op.p2.as_address()?))
            }
        }
        Pagecount | MaxPgcnt => page_count(vm, op, host),
        Expire => {
            let deferred = match op.p2.as_i32()? {
                0 => false,
                1 => true,
                _ => return Err(invalid("invalid statement expiry mode")),
            };
            host.expire_statements(op.p1.as_i32()? != 0, deferred)?;
            Ok(Flow::Next)
        }
        CursorLock | CursorUnlock => vm.with_function_frame(|mut frame, _, _, _| {
            let slot = open_slot(frame.cursor_slot(op.p1.as_cursor()?)?)?;
            let (source, cursor) = btree_cursor(slot)?;
            with_source(host, source, |host| {
                let (tree, guard) = host.btree(source)?;
                cursor.set_pinned(tree, guard, op.opcode == CursorLock)
            })?;
            Ok(Flow::Next)
        }),
        TableLock => table_lock(op, host),
        VBegin => {
            let table = if matches!(op.p4, P4::None) {
                None
            } else {
                Some(virtual_table(&op.p4)?)
            };
            host.virtual_transaction(VirtualTransaction::Begin(table))?;
            Ok(Flow::Next)
        }
        VCreate => {
            let db = op.p1.as_database()?;
            let name = vm.register(op.p2.as_register()?)?;
            let (bytes, encoding) = table_name(name)?;
            if encoding == Encoding::Utf8 {
                host.virtual_create(db, c_string_bytes(bytes))?;
            } else {
                let mut converted = name.callback_value().copy_cell()?;
                converted.change_encoding(Encoding::Utf8)?;
                host.virtual_create(db, c_string_bytes(table_name(&converted)?.0))?;
            }
            Ok(Flow::Next)
        }
        VDestroy => {
            let P4::Bytes(name) = &op.p4 else {
                return Err(invalid("VDestroy P4 must be a table name"));
            };
            host.virtual_destroy(op.p1.as_database()?, c_string_bytes(name))?;
            Ok(Flow::Next)
        }
        VOpen => virtual_open(vm, op, host),
        VCheck => {
            let P4::Table(table) = op.p4 else {
                return Err(invalid("VCheck P4 must be a table"));
            };
            let output = vm.register_mut(op.p2.as_register()?)?;
            output.set_null();
            if let Some(mut report) =
                host.virtual_integrity(op.p1.as_database()?, table, op.p3.as_i32()?)?
            {
                report.truncate(c_string_bytes(&report).len());
                // SQLite leaves the destination NULL if the report exceeds SQLITE_LIMIT_LENGTH.
                if report.len() <= output.length_limit() {
                    output.set_value(Value::Text {
                        bytes: report,
                        encoding: Encoding::Utf8,
                    });
                }
            }
            Ok(Flow::Next)
        }
        VInitIn => virtual_init_in(vm, op),
        VFilter => virtual_filter(vm, op, host),
        VColumn | VNext => virtual_read(vm, op, host),
        VRename => {
            let table = virtual_table(&op.p4)?;
            let name = vm.register_mut(op.p1.as_register()?)?;
            name.change_encoding(Encoding::Utf8)?;
            let (bytes, _) = table_name(name)?;
            host.virtual_rename(table, c_string_bytes(bytes))?;
            Ok(Flow::Next)
        }
        VUpdate => virtual_update(vm, op, host),
        PureFunc | Function => scalar(vm, op, host),
        ClrSubtype | GetSubtype | SetSubtype => subtype(vm, op),
        FilterAdd | Filter => bloom_filter(vm, op),
        Trace | Init => trace(vm, op, host),
        Noop | Explain => Ok(Flow::Next),
        other => Err(unsupported(other)),
    }
}

fn register_span(registers: &[Mem<'_>], first: Operand, count: usize) -> DbResult<Range<usize>> {
    if count == 0 {
        return Ok(0..0);
    }
    let start = register_index(first.as_register()?, registers.len())?;
    span(start, count, registers.len())
}

fn span(start: usize, count: usize, limit: usize) -> DbResult<Range<usize>> {
    let end = start
        .checked_add(count)
        .filter(|&end| end <= limit)
        .ok_or_else(|| invalid("register span is outside the active frame"))?;
    Ok(start..end)
}

fn integer(cell: &Mem<'_>) -> DbResult<i64> {
    cell.as_integer()
        .ok_or_else(|| invalid("expected an integer register"))
}

fn callback_registers<'a>(
    registers: &'a mut [Mem<'static>],
    op: &Instruction,
    argc: usize,
) -> DbResult<(&'a mut Mem<'static>, &'a mut [Mem<'static>])> {
    let output = register_index(op.p3.as_register()?, registers.len())?;
    let inputs = register_span(registers, op.p2, argc)?;
    let (before, tail) = registers.split_at_mut(output);
    let (out, after) = tail.split_first_mut().expect("validated output register");
    let inputs = if inputs.end <= output {
        &mut before[inputs]
    } else if inputs.start > output {
        &mut after[inputs.start - output - 1..inputs.end - output - 1]
    } else {
        return Err(invalid("function output overlaps its arguments"));
    };
    Ok((out, inputs))
}

fn preceding_coll_seq(vm: &VmState) -> DbResult<&Instruction> {
    vm.active_pc()
        .0
        .checked_sub(1)
        .and_then(|pc| vm.active_instruction(Pc(pc)))
        .filter(|op| op.opcode == Opcode::CollSeq)
        .ok_or_else(|| invalid("function requires a preceding CollSeq"))
}

fn function_collation<'a>(
    vm: &'a VmState,
    function: &FuncDef,
) -> DbResult<Option<(&'a [u8], Encoding)>> {
    if function.flags & SQLITE_FUNC_NEEDCOLL == 0 {
        return Ok(None);
    }
    match &preceding_coll_seq(vm)?.p4 {
        P4::Collation { name, encoding } => Ok(Some((name, *encoding))),
        _ => Err(invalid("CollSeq P4 must be a collation")),
    }
}

fn scalar(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let (function, argc) = op.scalar_call()?;
    let mask = op.p1.as_i32()? as u32;
    let builtin_load =
        function.flags & SQLITE_FUNC_BUILTIN != 0 && function.name.as_ref() == b"load_extension";
    if builtin_load
        || (function.flags & (SQLITE_FUNC_INTERNAL | core::sqliteint::SQLITE_FUNC_NATIVE_SCOPED) != 0
            && matches!(function.implementation, FunctionImplementation::Scalar(_)))
    {
        let handled = vm.with_function_frame(|frame, _, _, _| -> DbResult<bool> {
            let (output, args) = callback_registers(frame.registers, op, argc as usize)?;
            let mut views = Vec::new();
            views.try_reserve_exact(args.len())?;
            views.extend(args.iter().map(Mem::callback_value));
            let value = if builtin_load {
                host.invoke_load_extension(&views)?;
                Some(Value::Null)
            } else {
                host.invoke_internal_scalar(function, &views)?
            };
            let Some(value) = value else {
                return Ok(false);
            };
            output.call_scoped_callback(
                |ctx, _| {
                    ctx.set_result(value);
                    Ok(())
                },
                &[],
                None,
                ScalarInvocation::default(),
                None,
                None,
            )?;
            Ok(true)
        })?;
        if handled {
            return Ok(Flow::Next);
        }
    }

    if function.flags & SQLITE_FUNC_ADAPTER_SCOPED != 0 {
        host.invoke_scoped_function(&mut || {
            run_scalar(vm, op, function, argc, mask, (None, None, None))
        })?;
    } else {
        let services = host.function_services(function_collation(vm, function)?)?;
        run_scalar(vm, op, function, argc, mask, services)?;
    }
    Ok(Flow::Next)
}

fn run_scalar(
    vm: &mut VmState,
    op: &Instruction,
    function: &FuncDef,
    argc: u32,
    mask: u32,
    (collation, mut function_host, mut clock): crate::vdbe::FunctionServices<'_>,
) -> DbResult<()> {
    let flags = NameFlags(u32::from(op.p5));
    let determinism = (op.opcode == Opcode::PureFunc).then(|| {
        if flags.contains(NameFlags::IS_CHECK) {
            DeterminismRequirement::CheckConstraint
        } else if flags.contains(NameFlags::GEN_COL) {
            DeterminismRequirement::GeneratedColumn
        } else {
            DeterminismRequirement::Index
        }
    });

    vm.with_function_frame(|frame, statement_aux, call_sites, current_time| {
        let (output, args) = callback_registers(frame.registers, op, argc as usize)?;
        let site = match call_sites.iter().position(|(pc, _)| *pc == frame.pc) {
            Some(site) => site,
            None => {
                call_sites.try_reserve(1)?;
                call_sites.push((frame.pc, ArgumentAuxDataStore::default()));
                call_sites.len() - 1
            }
        };
        let aux = &mut call_sites[site].1;
        let mut time = || {
            if current_time.is_none() {
                *current_time = clock
                    .as_deref_mut()
                    .and_then(|now| now())
                    .filter(|&now| now != 0);
            }
            *current_time
        };
        let function_host = function_host
            .as_mut()
            .map(|host| &mut **host as &mut dyn FunctionHost);
        let result = output.call_vdbe_scalar_mut(
            function,
            args,
            collation,
            ScalarInvocation {
                statement_aux_data: Some(statement_aux),
                stmt_current_time: Some(&mut time),
                determinism,
            },
            function_host,
            Some(aux),
        );
        aux.retain_mask(mask);
        result
    })
}

fn aggregate_function(p4: &P4) -> DbResult<&FuncDef> {
    match p4 {
        P4::Function(function) => Ok(function),
        _ => Err(invalid("expected an aggregate function in P4")),
    }
}

fn aggregate_step(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let function = aggregate_function(&op.p4)?;
    let inverse = match op.opcode {
        Opcode::AggStep => false,
        Opcode::AggInverse => true,
        _ => op.p1.as_i32()? != 0,
    };
    let inverse_function;
    let callback = if inverse {
        let FunctionImplementation::Aggregate {
            finalize,
            window: Some(window),
            ..
        } = &function.implementation
        else {
            return Err(invalid("window inverse callback required"));
        };
        // Use the same accumulator/context machinery, substituting only xInverse for xStep.
        inverse_function = FuncDef {
            name: Arc::clone(&function.name),
            arity: function.arity,
            encoding: function.encoding,
            flags: function.flags,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::clone(&window.inverse),
                finalize: Arc::clone(finalize),
                window: None,
            },
            destructor: function.destructor.clone(),
        };
        &inverse_function
    } else {
        function
    };

    if op.opcode != Opcode::AggStep1 {
        let mut specialized = op.clone();
        specialized.opcode = Opcode::AggStep1;
        specialized.p1 = Operand::Int(i32::from(inverse));
        vm.rewrite_active_instruction(specialized)?;
    }
    let run = |vm: &mut VmState, collation, function_host| {
        let outcome = vm.with_function_frame(|frame, _, _, _| {
            let (accumulator, args) = callback_registers(frame.registers, op, usize::from(op.p5))?;
            Ok::<_, DbError>(accumulator.call_aggregate_step_mut(
                callback,
                args,
                collation,
                function_host,
            ))
        })?;
        if outcome.skip_accumulator_load {
            let skip = preceding_coll_seq(vm)?.p1;
            if skip.as_i32()? != 0 {
                vm.register_mut(skip.as_register()?)?.set_int64(1);
            }
        }
        outcome.result
    };
    if function.flags & SQLITE_FUNC_ADAPTER_SCOPED != 0 {
        host.invoke_scoped_function(&mut || run(vm, None, None))?;
    } else {
        let (collation, function_host, _) =
            host.function_services(function_collation(vm, function)?)?;
        run(vm, collation, function_host)?;
    }
    Ok(Flow::Next)
}

fn aggregate_result(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let function = aggregate_function(&op.p4)?;
    let encoding = host.register_encoding();
    let mut run = || run_aggregate_result(vm, op, function, encoding);
    if function.flags & SQLITE_FUNC_ADAPTER_SCOPED != 0 {
        host.invoke_scoped_function(&mut run)?;
    } else {
        run()?;
    }
    Ok(Flow::Next)
}

fn run_aggregate_result(
    vm: &mut VmState,
    op: &Instruction,
    function: &FuncDef,
    encoding: Encoding,
) -> DbResult<()> {
    if op.p3.as_i32()? == 0 {
        let accumulator = vm.register_mut(op.p1.as_register()?)?;
        accumulator.finalize(function)?;
        accumulator.change_encoding(encoding)?;
    } else {
        if op.opcode != Opcode::AggValue {
            return Err(invalid("AggFinal cannot have a separate destination"));
        }
        vm.with_function_frame(|frame, _, _, _| {
            let source = register_index(op.p1.as_register()?, frame.registers.len())?;
            let destination = register_index(op.p3.as_register()?, frame.registers.len())?;
            let (accumulator, output) = two_registers(frame.registers, source, destination)?;
            accumulator.agg_value(output, function)?;
            output.change_encoding(encoding)
        })?;
    }
    Ok(())
}

fn two_registers<T>(registers: &mut [T], a: usize, b: usize) -> DbResult<(&mut T, &mut T)> {
    if a < b {
        let (left, right) = registers.split_at_mut(b);
        Ok((&mut left[a], &mut right[0]))
    } else if b < a {
        let (left, right) = registers.split_at_mut(a);
        Ok((&mut right[0], &mut left[b]))
    } else {
        Err(invalid("aggregate result overlaps its accumulator"))
    }
}

fn checkpoint(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let db = if op.p1.as_i32()? == SQLITE_MAX_DB as i32 {
        None
    } else {
        Some(op.p1.as_database()?)
    };
    let mode = match op.p2.as_i32()? {
        -1 => CheckpointMode::Noop,
        0 => CheckpointMode::Passive,
        1 => CheckpointMode::Full,
        2 => CheckpointMode::Restart,
        3 => CheckpointMode::Truncate,
        _ => return Err(invalid("invalid checkpoint mode")),
    };
    let result = host.checkpoint_database(db, mode)?;
    let (log, backfilled) = result.frames().map_or((-1, -1), |f| (f.log, f.backfilled));
    vm.with_function_frame(|frame, _, _, _| {
        let range = register_span(frame.registers, op.p3, 3)?;
        let values = [
            i32::from(result.status() == ResultCode::BUSY),
            log,
            backfilled,
        ];
        for (reg, value) in frame.registers[range].iter_mut().zip(values) {
            reg.set_int64(i64::from(value));
        }
        Ok(Flow::Next)
    })
}

fn journal_mode(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let db = op.p1.as_database()?;
    let source = BtreeSource::Database(db);
    let requested = match i8::try_from(op.p3.as_i32()?) {
        Ok(PAGER_JOURNALMODE_QUERY) => None,
        Ok(PAGER_JOURNALMODE_DELETE) => Some(JournalMode::Delete),
        Ok(PAGER_JOURNALMODE_PERSIST) => Some(JournalMode::Persist),
        Ok(PAGER_JOURNALMODE_OFF) => Some(JournalMode::Off),
        Ok(PAGER_JOURNALMODE_TRUNCATE) => Some(JournalMode::Truncate),
        Ok(PAGER_JOURNALMODE_MEMORY) => Some(JournalMode::Memory),
        Ok(PAGER_JOURNALMODE_WAL) => Some(JournalMode::Wal),
        _ => return Err(invalid("invalid journal mode")),
    };
    // Release the previous result before storage operations can invoke callbacks.
    let output = vm.register_mut(op.p2.as_register()?)?;
    output.set_null();

    let (old, new) = {
        let (tree, guard, busy) = host.btree_with_busy(source)?;
        let old = transaction::journal_mode(tree, guard)?;
        let mut new = requested.unwrap_or(old);
        if !transaction::can_change_journal_mode(tree, guard)?
            || (new.is_wal() && !transaction::wal_supported(tree, guard)?)
        {
            new = old;
        }
        if old == new || !(old.is_wal() || new.is_wal()) {
            let mode = transaction::set_journal_mode(tree, guard, new, busy)?;
            set_journal_result(output, host.register_encoding(), mode)?;
            return Ok(Flow::Next);
        }
        (old, new)
    };

    let transition = {
        let services = host
            .transaction_cursor_host()?
            .transaction_cursor_services()?;
        let state = services.transaction_state();
        if !state.autocommit || state.active_readers > 1 {
            let message = if new.is_wal() {
                "cannot change into wal mode from within a transaction"
            } else {
                "cannot change out of wal mode from within a transaction"
            };
            return Err(DbError::new(ResultCode::ERROR, message));
        }
        if old.is_wal() {
            services
                .btree_with_interrupt(source)
                .and_then(|((tree, guard), interrupt)| {
                    transaction::close_wal(tree, guard, interrupt)
                })
                .and_then(|()| set_journal_mode(host, source, new).map(|_| ()))
        } else if old == JournalMode::Memory {
            set_journal_mode(host, source, JournalMode::Off).map(|_| ())
        } else {
            Ok(())
        }
    }
    .and_then(|()| host.set_journal_file_version(db, if new.is_wal() { 2 } else { 1 }));
    let result = set_journal_mode(host, source, if transition.is_ok() { new } else { old })
        .and_then(|mode| set_journal_result(output, host.register_encoding(), mode));
    transition.and(result)?;
    Ok(Flow::Next)
}

fn set_journal_mode(
    host: &mut dyn VmHost,
    source: BtreeSource,
    mode: JournalMode,
) -> DbResult<JournalMode> {
    let (tree, guard, busy) = host.btree_with_busy(source)?;
    transaction::set_journal_mode(tree, guard, mode, busy)
}

fn set_journal_result(output: &mut Mem<'_>, encoding: Encoding, mode: JournalMode) -> DbResult<()> {
    let name: &[u8] = match mode {
        JournalMode::Delete => b"delete",
        JournalMode::Persist => b"persist",
        JournalMode::Off => b"off",
        JournalMode::Truncate => b"truncate",
        JournalMode::Memory => b"memory",
        JournalMode::Wal => b"wal",
    };
    // SQLite installs the mode name directly, not through a user-value length check.
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(name.len())?;
    bytes.extend_from_slice(name);
    output.set_value(Value::Text {
        bytes,
        encoding: Encoding::Utf8,
    });
    output.change_encoding(encoding)
}

fn page_count(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let output = vm.register_mut(op.p2.as_register()?)?;
    output.set_null();
    let (tree, guard) = host.btree(BtreeSource::Database(op.p1.as_database()?))?;
    let count = if op.opcode == Opcode::Pagecount {
        sqlite3_btree_last_page(tree, guard)?
    } else {
        let requested = op.p3.as_i32()? as u32;
        let limit = if requested == 0 {
            None
        } else {
            Some(requested.max(sqlite3_btree_last_page(tree, guard)?))
        };
        transaction::max_page_count(tree, guard, limit)?
    };
    output.set_int64(i64::from(count));
    Ok(Flow::Next)
}

fn table_lock(op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let kind = match op.p3.as_i32()? {
        0 if host.read_uncommitted() => return Ok(Flow::Next),
        0 => TableLockKind::Read,
        1 => TableLockKind::Write,
        _ => return Err(invalid("invalid table lock kind")),
    };
    let root = u32::try_from(op.p2.as_i32()?).map_err(|_| invalid("invalid table root page"))?;
    let (tree, guard) = host.btree(BtreeSource::Database(op.p1.as_database()?))?;
    match mutation::lock_table(tree, guard, root, kind) {
        Err(error) if error.code.primary() == ResultCode::LOCKED => {
            let P4::Bytes(name) = &op.p4 else {
                return Err(error);
            };
            let prefix = b"database table is locked: ";
            let name = c_string_bytes(name);
            let mut message = Vec::new();
            message.try_reserve_exact(prefix.len() + name.len())?;
            message.extend_from_slice(prefix);
            message.extend_from_slice(name);
            Err(DbError::from_bytes(error.code, message))
        }
        result => result.map(|()| Flow::Next),
    }
}

fn open_slot(slot: &mut Option<CursorSlot>) -> DbResult<&mut CursorSlot> {
    slot.as_mut().ok_or_else(|| invalid("cursor is not open"))
}

fn btree_cursor(slot: &mut CursorSlot) -> DbResult<(BtreeSource, &mut BtCursor)> {
    match &mut slot.cursor {
        VmCursor::Btree { source, cursor } => Ok((*source, cursor)),
        _ => Err(invalid("expected a B-tree cursor")),
    }
}

fn virtual_cursor(slot: &CursorSlot) -> DbResult<VirtualCursorId> {
    match slot.cursor {
        VmCursor::Virtual { cursor, .. } => Ok(cursor),
        _ => Err(invalid("expected a virtual-table cursor")),
    }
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

fn virtual_table(p4: &P4) -> DbResult<VirtualTableId> {
    match p4 {
        P4::VirtualTable(table) => Ok(*table),
        _ => Err(invalid("expected a virtual-table ID in P4")),
    }
}

fn c_string_bytes(bytes: &[u8]) -> &[u8] {
    &bytes[..bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len())]
}

fn table_name<'a>(cell: &'a Mem<'_>) -> DbResult<(&'a [u8], Encoding)> {
    cell.cached_text()
        .ok_or_else(|| invalid("expected a virtual-table name"))
}

fn virtual_open(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let table = virtual_table(&op.p4)?;
    let site = vm.site();
    let id = op.p1.as_cursor()?;
    if vm.cursor_slot(id)?.as_ref().is_some_and(
        |open| matches!(open.cursor, VmCursor::Virtual { table: open, .. } if open == table),
    ) {
        return Ok(Flow::Next);
    }
    let cursor = host.open_virtual_cursor(table)?;
    let result = vm.with_function_frame(|mut frame, _, _, _| {
        allocate_cursor(&mut frame, id, 0, host, |_| {
            Ok(VmCursor::Virtual { table, cursor })
        })
        .map(|_| Flow::Next)
    });
    if result.is_err() {
        if let Err(cleanup) = crate::vdbe::close_virtual(host, cursor) {
            vm.retain_uninstalled_virtual_cursor(cursor);
            host.report_abort(site, &cleanup);
        }
    }
    result
}

const VALUE_LIST_TAG: &[u8] = b"ValueList";

#[derive(Clone, Copy)]
struct InList {
    cursor: CursorId,
    cache: Register,
}

fn virtual_init_in(vm: &mut VmState, op: &Instruction) -> DbResult<Flow> {
    let cursor = op.p1.as_cursor()?;
    let cache = op.p3.as_register()?;
    let destination = op.p2.as_register()?;
    if cache == destination {
        return Err(invalid("virtual IN cache overlaps its descriptor"));
    }
    vm.with_function_frame(|mut frame, _, _, _| {
        btree_cursor(open_slot(frame.cursor_slot(cursor)?)?)?;
        register_index(cache, frame.registers.len())?;
        let output = register_index(destination, frame.registers.len())?;
        frame.registers[output].set_pointer(InList { cursor, cache }, VALUE_LIST_TAG, None)?;
        Ok(Flow::Next)
    })
}

fn in_list(cell: &Mem<'_>) -> Option<InList> {
    cell.with_pointer(VALUE_LIST_TAG, |list: &InList| *list)
}

fn virtual_filter(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let cursor_id = op.p1.as_cursor()?;
    let plan = match &op.p4 {
        P4::None => None,
        P4::Bytes(plan) => Some(c_string_bytes(plan)),
        _ => return Err(invalid("VFilter P4 must be a query plan string")),
    };
    vm.with_function_frame(|mut frame, _, _, _| {
        let cursor = virtual_cursor(open_slot(frame.cursor_slot(cursor_id)?)?)?;
        let header = register_span(frame.registers, op.p3, 2)?;
        let index = integer(&frame.registers[header.start])? as i32;
        let argc = integer(&frame.registers[header.start + 1])?;
        let argc = i32::try_from(argc)
            .ok()
            .and_then(|argc| usize::try_from(argc).ok())
            .ok_or_else(|| invalid("invalid virtual filter argument count"))?;
        let regs = frame.registers.len();
        let range = span(header.end, argc, regs)?;
        let (before, rest) = frame.registers.split_at_mut(range.start);
        let (args, after) = rest.split_at_mut(argc);

        if args.iter().any(|arg| in_list(arg).is_some()) {
            let cursors = &mut *frame.cursors;
            host.virtual_filter_with_in(
                cursor,
                index,
                plan,
                args,
                &mut |host, arg, first, out| {
                    let list = in_list(arg).ok_or_else(|| {
                        DbError::new(ResultCode::ERROR, "not a virtual-table IN list")
                    })?;
                    let cache = register_index(list.cache, regs)?;
                    let cache = if cache < range.start {
                        &mut before[cache]
                    } else if cache >= range.end {
                        &mut after[cache - range.end]
                    } else {
                        return Err(invalid("virtual IN cache overlaps filter arguments"));
                    };
                    let slot = cursors
                        .get_mut(list.cursor.0 as usize)
                        .ok_or_else(|| invalid("invalid virtual IN cursor"))?;
                    if read_in_value(host, open_slot(slot)?, first, cache)? {
                        out.copy_from(cache)?;
                        Ok(true)
                    } else {
                        Ok(false)
                    }
                },
            )?;
        } else {
            host.virtual_filter(cursor, index, plan, args)?;
        }
        let at_end = host.virtual_eof(cursor)?;
        open_slot(&mut frame.cursors[cursor_id.0 as usize])?.null_row = false;
        if at_end {
            Ok(Flow::Jump(op.p2.as_address()?))
        } else {
            Ok(Flow::Next)
        }
    })
}

fn read_in_value(
    host: &mut dyn VmHost,
    slot: &mut CursorSlot,
    first: bool,
    cache: &mut Mem<'static>,
) -> DbResult<bool> {
    let encoding = host.register_encoding();
    let (source, cursor) = btree_cursor(slot)?;
    with_source(host, source, |host| {
        let (tree, guard) = host.btree(source)?;
        let position = if first {
            let position = cursor.first(tree, guard);
            // sqlite3_vtab_in_first reports DONE at EOF even if positioning failed.
            if cursor.eof(tree, guard)? {
                return Ok(false);
            }
            position?
        } else {
            cursor.next(tree, guard, 0, None)?
        };
        if position == CursorPosition::End {
            return Ok(false);
        }
        let size = cursor.payload_size(tree, guard)?;
        let bound = if size > cursor.local_payload_size(tree, guard)? {
            cursor.max_record_size(tree, guard)?
        } else {
            i64::from(size)
        };
        let record = read_in_record(size, bound, |record| {
            cursor.read_payload(tree, guard, 0, record)
        })?;
        cache.set_value(decode_in_record(&record, encoding)?);
        Ok(true)
    })
}

fn read_in_record(
    size: u32,
    bound: i64,
    read: impl FnOnce(&mut [u8]) -> DbResult<()>,
) -> DbResult<Vec<u8>> {
    if size as usize >= core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE {
        return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
    }
    if i64::from(size) > bound {
        return Err(DbError::new(
            ResultCode::CORRUPT,
            "record payload exceeds maximum size",
        ));
    }
    let size = size as usize;
    let mut record = Vec::new();
    record.try_reserve_exact(size)?;
    record.resize(size, 0);
    read(&mut record)?;
    Ok(record)
}

fn decode_in_record(record: &[u8], encoding: Encoding) -> DbResult<Value> {
    let (header, width) = get_varint32(record)?;
    let header = header as usize;
    let width = usize::from(width);
    let malformed = || DbError::new(ResultCode::CORRUPT, "invalid virtual IN record header");
    let serial = record
        .get(width..header)
        .filter(|bytes| !bytes.is_empty())
        .ok_or_else(malformed)?;
    let (serial, serial_width) = get_varint32(serial)?;
    if width + usize::from(serial_width) != header {
        return Err(malformed());
    }
    serial_get(serial, &record[header..], encoding)
}

fn virtual_read(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let cursor = vm.with_function_frame(|mut frame, _, _, _| {
        let slot = open_slot(frame.cursor_slot(op.p1.as_cursor()?)?)?;
        if slot.null_row && op.opcode == Opcode::VColumn {
            // NullRow can install a placeholder before VOpen has executed.
            return Ok(None);
        }
        let cursor = virtual_cursor(slot)?;
        Ok::<_, DbError>((!slot.null_row).then_some(cursor))
    })?;
    if op.opcode == Opcode::VNext {
        let Some(cursor) = cursor else {
            return Ok(Flow::Next);
        };
        host.virtual_next(cursor)?;
        let target = if host.virtual_eof(cursor)? {
            Pc(vm.active_pc().0 + 1)
        } else {
            op.p2.as_address()?
        };
        return Ok(Flow::JumpWithInterrupt(target));
    }
    let output = vm.register_mut(op.p3.as_register()?)?;
    if let Some(cursor) = cursor {
        let no_change = op.p5 & u16::from(OPFLAG_NOCHNG) != 0;
        if no_change {
            output.set_no_change();
        } else if output.is_no_change() || output.is_cleared_null() {
            output.set_null();
        } else {
            // xColumn starts with a NULL result but does not release its previous payload.
            output.soft_null();
            output.set_subtype(None);
        }
        let result = host.virtual_column(cursor, op.p2.as_i32()?, no_change, output);
        let encoding = output.change_encoding(host.register_encoding());
        result.and(encoding)?;
    } else {
        output.set_null();
    }
    Ok(Flow::Next)
}

fn virtual_update(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let table = virtual_table(&op.p4)?;
    let argc =
        usize::try_from(op.p2.as_i32()?).map_err(|_| invalid("invalid xUpdate argument count"))?;
    let set_rowid = op.p1.as_i32()? != 0;
    let action = match op.p5 {
        0 if argc == 1 => ConflictAction::None,
        1 => ConflictAction::Rollback,
        2 => ConflictAction::Abort,
        3 => ConflictAction::Fail,
        4 => ConflictAction::Ignore,
        5 => ConflictAction::Replace,
        _ => return Err(invalid("invalid xUpdate conflict action")),
    };
    if argc == 0 || (set_rowid && argc == 1) {
        return Err(invalid("invalid xUpdate argument count"));
    }
    if host
        .connection_memory()
        .is_some_and(|memory| memory.malloc_failed())
    {
        return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
    }
    let failure = vm.with_function_frame(|frame, _, _, _| {
        let range = register_span(frame.registers, op.p3, argc)?;
        let args = &mut frame.registers[range];
        if set_rowid && !args[0].is_null() {
            return Err(invalid("xUpdate may set last rowid only for an insert"));
        }
        let (constraint_support, result) = host.virtual_update(table, args, action)?;
        match result {
            Err(error)
                if constraint_support && error.code().primary() == ResultCode::CONSTRAINT =>
            {
                Ok(Some((error, action)))
            }
            result => {
                *frame.changes = frame.changes.wrapping_add(1);
                let rowid = match result {
                    Ok(rowid) => rowid,
                    Err(AbortError::Diagnostic(error)) => return Err(error),
                    Err(error) => return Ok(Some((error, ConflictAction::Abort))),
                };
                if set_rowid {
                    host.transaction_cursor_host()?
                        .transaction_cursor_services()?
                        .set_last_insert_rowid(rowid);
                }
                Ok(None)
            }
        }
    })?;
    match failure {
        None => Ok(Flow::Next),
        Some((error, ConflictAction::Ignore)) => {
            if let AbortError::Diagnostic(error) = error {
                vm.record_statement_message(error);
            }
            Ok(Flow::Next)
        }
        Some((error, ConflictAction::Replace)) => {
            Ok(vm.abort_with_action(error, ConflictAction::Abort))
        }
        Some((error, action)) => Ok(vm.abort_with_action(error, action)),
    }
}

fn subtype(vm: &mut VmState, op: &Instruction) -> DbResult<Flow> {
    let source = op.p1.as_register()?;
    match op.opcode {
        Opcode::ClrSubtype => vm.register_mut(source)?.set_subtype(None),
        Opcode::GetSubtype => {
            let subtype = vm.register(source)?.subtype();
            let output = vm.register_mut(op.p2.as_register()?)?;
            if let Some(subtype) = subtype {
                output.set_int64(i64::from(subtype));
            } else {
                output.set_null();
            }
        }
        Opcode::SetSubtype => {
            let input = vm.register(source)?;
            let subtype = if input.is_null() {
                None
            } else {
                Some(integer(input)? as u8)
            };
            vm.register_mut(op.p2.as_register()?)?.set_subtype(subtype);
        }
        _ => return Err(unsupported(op.opcode)),
    }
    Ok(Flow::Next)
}

fn bloom_filter(vm: &mut VmState, op: &Instruction) -> DbResult<Flow> {
    let filter = op.p1.as_register()?;
    let hash = vm.with_function_frame(|frame, _, _, _| filter_hash(frame.registers, op))?;
    let ValueRef::Blob {
        prefix, zero_tail, ..
    } = vm.register(filter)?.value_ref()?
    else {
        return Err(invalid("expected a bloom filter BLOB"));
    };
    let bits = (prefix.len() as u64)
        .checked_add(zero_tail)
        .and_then(|len| len.checked_mul(8))
        .filter(|&bits| bits > 0)
        .ok_or_else(|| invalid("invalid bloom filter size"))?;
    let bit = hash % bits;
    let byte_index = usize::try_from(bit / 8).map_err(|_| invalid("bloom filter is too large"))?;
    let mask = 1u8 << (bit & 7);
    if op.opcode == Opcode::FilterAdd {
        let cell = vm.register_mut(filter)?;
        cell.make_writeable()?;
        cell.materialized_blob_mut()?[byte_index] |= mask;
    } else {
        let bypassed = prefix.get(byte_index).is_none_or(|byte| byte & mask == 0);
        vm.count_bloom_filter(bypassed);
        if bypassed {
            return Ok(Flow::Jump(op.p2.as_address()?));
        }
    }
    Ok(Flow::Next)
}

fn trace(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let sql = match &op.p4 {
        P4::None => vm.saved_sql(),
        P4::Bytes(sql) => Some(sql.as_ref()),
        _ => return Err(invalid("Init/Trace P4 must be an SQL string")),
    };
    if let Some(sql) = sql.filter(|_| vm.statement_trace_enabled()) {
        host.trace_statement(vm, c_string_bytes(sql))?;
    }
    let mut generation = op.p1.as_i32()?;
    if generation >= host.once_reset_threshold() {
        if op.opcode == Opcode::Trace {
            return Ok(Flow::Next);
        }
        vm.reset_once_generations();
        generation = 0;
    }
    let mut updated = op.clone();
    updated.p1 = Operand::Int(generation + 1);
    vm.rewrite_active_instruction(updated)?;
    vm.count_statement_run();
    match op.p2.as_address()? {
        Pc(0) => Ok(Flow::Next),
        pc => Ok(Flow::Jump(pc)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vdbe::CursorExecution;
    use std::cmp::Ordering as KeyOrder;
    use std::fs;
    use std::num::NonZeroU32;
    use std::os::unix::fs::FileExt;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

    use crate::exec::transaction_cursor::{
        AdmittedTree, AutocommitChange, ChangeSite, PreUpdateInput, PreUpdateRecord,
        TransactionCursorServices, TransactionState,
    };
    use crate::program::{ProgramBuilder, ProgramLayout};
    use crate::vdbe::{
        FunctionServices, HaltContext, HaltOutcome, Step, TransactionCursorHost, TriggerCounters,
        VirtualInRun,
    };
    use crate::vdbeaux::part_02::{record_compare, record_unpack};
    use core::malloc::{DbMemory, Heap};
    use core::sqliteint::{
        BuiltinFunction, BusyHandler, CheckpointFrames, CheckpointOutcome, DbId, FileName,
        FuncDestructor, InterruptFlag, KeyCollation, KeyField, KeyInfo, SavepointOp, SortFlags,
        TableId, UnpackedRecord, WindowCallbacks,
    };
    use core::vdbemem::{ByteLength, ByteSource, ValueSettings};
    use storage::btmutex::{BtreeGuard, BtreeLocks};
    use storage::btree::cursor::{close_cursor, open_cursor_locked};
    use storage::btree::mutation::InsertHint;
    use storage::btree::page::IndexRecordOps;
    use storage::btree::transaction::{BeginOptions, CommitOptions};
    use storage::btree::{Btree, BtreePayload, TransactionRequest, BTREE_BLOBKEY, BTREE_WRCSR};
    use storage::pager::ClosePolicy;
    use vfs::os::OpenFlags;
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    const MAIN: BtreeSource = BtreeSource::Database(DbId::MAIN);

    #[derive(Default)]
    struct Host<'a> {
        interrupt: InterruptFlag,
        checkpoint: Option<DbResult<CheckpointOutcome>>,
        checkpoint_args: Option<(Option<core::sqliteint::DbId>, CheckpointMode)>,
        integrity: Option<DbResult<Option<Vec<u8>>>>,
        update: Option<(bool, Result<i64, AbortError>)>,
        update_actions: Vec<ConflictAction>,
        published_rowids: Vec<i64>,
        progress: Option<(std::num::NonZeroU32, Box<dyn FnMut() -> bool>)>,
        open_calls: u32,
        filtered_args: Vec<i64>,
        filtered_in: Vec<Option<i64>>,
        in_fault_on_next: bool,
        next_calls: u32,
        interrupt_on_next: bool,
        column_calls: u32,
        eof: bool,
        saw_no_change: bool,
        raw_clock: Option<Box<dyn FnMut() -> Option<i64>>>,
        created: Option<(DbId, Vec<u8>)>,
        renamed: Option<(VirtualTableId, Vec<u8>)>,
        once_reset_threshold: Option<i32>,
        statement_traces: Vec<Vec<u8>>,
        btree_failure: Option<(Arc<AtomicBool>, bool, DbError)>,
        tree: Option<(&'a mut Btree, &'a BtreeGuard<'a>)>,
        transaction: TransactionState,
        journal_versions: Vec<(u8, JournalMode)>,
        journal_version_failure: Option<DbError>,
        aborts: Vec<(crate::vdbe::VmSite, DbError)>,
    }

    impl Host<'_> {
        fn btree_error(&mut self, source: BtreeSource, with_busy: bool) -> DbError {
            assert_eq!(source, MAIN);
            let (released, needs_busy, error) =
                self.btree_failure.take().expect("unexpected B-tree access");
            assert_eq!(with_busy, needs_busy);
            assert!(released.load(Ordering::Relaxed));
            error
        }

        fn begin(&mut self, mode: TransactionRequest) {
            let (tree, guard) = self.tree.as_mut().unwrap();
            transaction::begin_transaction(tree, guard, mode, None, BeginOptions::default())
                .unwrap();
        }

        fn commit(&mut self) {
            let (tree, guard) = self.tree.as_mut().unwrap();
            transaction::commit(tree, guard, CommitOptions::default()).unwrap();
        }
    }

    impl VmHost for Host<'_> {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn progress_hook(&mut self) -> Option<crate::vdbe::ProgressHook<'_>> {
            let (interval, hook) = self.progress.as_mut()?;
            Some((*interval, hook.as_mut()))
        }

        fn report_abort(&mut self, site: crate::vdbe::VmSite, error: &DbError) {
            self.aborts.push((site, error.clone()));
        }

        fn once_reset_threshold(&self) -> i32 {
            self.once_reset_threshold.unwrap_or(0x7fff_fffe)
        }

        fn trace_statement(&mut self, _: &VmState, sql: &[u8]) -> DbResult<()> {
            self.statement_traces.push(sql.to_vec());
            Ok(())
        }

        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }

        fn publish_trigger_changes(&mut self, _: i64) {
            unreachable!("no triggers in this fixture");
        }

        fn restore_trigger_counters(&mut self, _: TriggerCounters) {
            unreachable!("no triggers in this fixture");
        }

        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }

        fn function_services(
            &mut self,
            collation: Option<(&[u8], Encoding)>,
        ) -> DbResult<FunctionServices<'_>> {
            assert!(collation.is_none());
            match self.raw_clock.as_mut() {
                Some(clock) => Ok((None, None, Some(clock))),
                None => Ok((None, None, None)),
            }
        }

        fn checkpoint_database(
            &mut self,
            db: Option<core::sqliteint::DbId>,
            mode: CheckpointMode,
        ) -> DbResult<CheckpointOutcome> {
            self.checkpoint_args = Some((db, mode));
            self.checkpoint
                .take()
                .expect("expected a checkpoint result")
        }

        fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
            assert_eq!(source, MAIN);
            if self.tree.is_none() {
                return Err(self.btree_error(source, false));
            }
            let (tree, guard) = self.tree.as_mut().unwrap();
            Ok((tree, guard))
        }

        fn btree_with_busy(
            &mut self,
            source: BtreeSource,
        ) -> DbResult<(&mut Btree, &BtreeGuard<'_>, Option<&mut BusyHandler>)> {
            if self.tree.is_none() {
                return Err(self.btree_error(source, true));
            }
            let (tree, guard) = self.btree(source)?;
            Ok((tree, guard, None))
        }

        fn close_btree_cursor(&mut self, source: BtreeSource, cursor: BtCursor) -> DbResult<()> {
            let (tree, guard) = self.btree(source)?;
            close_cursor(tree, guard, cursor).map(|_| ())
        }

        fn transaction_cursor_host(&mut self) -> DbResult<&mut dyn TransactionCursorHost> {
            Ok(self)
        }

        fn set_journal_file_version(&mut self, db: DbId, version: u8) -> DbResult<()> {
            assert_eq!(db, DbId::MAIN);
            let (tree, guard) = self.tree.as_mut().unwrap();
            self.journal_versions
                .push((version, transaction::journal_mode(tree, guard)?));
            let mut failure = self.journal_version_failure.take();
            mutation::set_version(tree, guard, version, |tree, mode| {
                if let Some(error) = failure.take() {
                    return Err(error);
                }
                transaction::begin_transaction(tree, guard, mode, None, BeginOptions::default())
                    .map(|_| ())
            })
        }

        fn virtual_integrity(
            &mut self,
            db: DbId,
            table: TableId,
            flags: i32,
        ) -> DbResult<Option<Vec<u8>>> {
            assert_eq!((db.index(), table, flags), (0, TableId(7), 2));
            self.integrity.take().expect("expected an integrity result")
        }

        fn virtual_create(&mut self, db: DbId, name: &[u8]) -> DbResult<()> {
            self.created = Some((db, name.to_vec()));
            Ok(())
        }

        fn virtual_rename(&mut self, table: VirtualTableId, name: &[u8]) -> DbResult<()> {
            self.renamed = Some((table, name.to_vec()));
            Ok(())
        }

        fn virtual_update(
            &mut self,
            table: VirtualTableId,
            args: &mut [Mem<'static>],
            action: ConflictAction,
        ) -> DbResult<(bool, Result<i64, AbortError>)> {
            assert_eq!(table, VirtualTableId(7));
            self.update_actions.push(action);
            assert_eq!(args[1].as_integer(), Some(33));
            Ok(self.update.take().expect("expected an xUpdate result"))
        }

        fn open_virtual_cursor(&mut self, table: VirtualTableId) -> DbResult<VirtualCursorId> {
            self.open_calls += 1;
            Ok(VirtualCursorId(u64::from(table.0)))
        }

        fn close_virtual_cursor_with_status(&mut self, _: VirtualCursorId) -> DbResult<ResultCode> {
            Ok(ResultCode::OK)
        }

        fn virtual_filter(
            &mut self,
            cursor: VirtualCursorId,
            index: i32,
            plan: Option<&[u8]>,
            args: &mut [Mem<'static>],
        ) -> DbResult<()> {
            assert_eq!(cursor, VirtualCursorId(7));
            assert_eq!(index, -3);
            assert_eq!(plan, Some(&b"plan"[..]));
            self.filtered_args = args.iter().map(Mem::int_value).collect();
            Ok(())
        }

        fn virtual_filter_with_in(
            &mut self,
            cursor: VirtualCursorId,
            index: i32,
            plan: Option<&[u8]>,
            args: &mut [Mem<'static>],
            in_value: &mut VirtualInRun<'_>,
        ) -> DbResult<()> {
            assert_eq!((cursor, index, plan), (VirtualCursorId(7), 0, None));
            let [list] = args else {
                panic!("expected a single IN descriptor");
            };
            self.filtered_in.clear();
            let mut output = self.make_cell();
            let mut values = Vec::new();
            let fault_next = self.in_fault_on_next;
            let mut fetch = |host: &mut dyn VmHost,
                             list: &Mem<'static>,
                             first: bool,
                             output: &mut Mem<'static>| {
                if fault_next && !first {
                    let (tree, guard) = host.btree(MAIN)?;
                    transaction::trip_all_cursors(tree, guard, ResultCode::IOERR_NOMEM, false)?;
                }
                in_value(host, list, first, output)
            };
            crate::vdbeint::with_virtual_in_argument(self, list, &mut fetch, &mut output, |arg| {
                use crate::vdbeapi::{vtab_in_first, vtab_in_next};
                let Some(first) = vtab_in_first(Some(arg))? else {
                    return Ok(());
                };
                assert!(first.is_null());
                assert!(vtab_in_first(Some(arg))?.unwrap().is_null());
                values.push(None);
                let second = vtab_in_next(Some(arg))?.expect("expected second IN item");
                values.push(second.as_integer());
                assert!(vtab_in_next(Some(arg))?.is_none());
                Ok(())
            })?;
            self.filtered_in = values;
            Ok(())
        }

        fn virtual_column(
            &mut self,
            _: VirtualCursorId,
            _: i32,
            no_change: bool,
            output: &mut Mem<'static>,
        ) -> DbResult<()> {
            self.column_calls += 1;
            self.saw_no_change = no_change && output.is_no_change();
            Ok(())
        }

        fn virtual_next(&mut self, _: VirtualCursorId) -> DbResult<()> {
            self.next_calls += 1;
            if self.interrupt_on_next {
                self.interrupt.store(true);
            }
            Ok(())
        }

        fn virtual_eof(&mut self, _: VirtualCursorId) -> DbResult<bool> {
            Ok(self.eof)
        }
    }

    impl TransactionCursorHost for Host<'_> {
        fn transaction_cursor_services(&mut self) -> DbResult<&mut dyn TransactionCursorServices> {
            Ok(self)
        }
    }

    impl TransactionCursorServices for Host<'_> {
        fn transaction_state(&mut self) -> &mut TransactionState {
            &mut self.transaction
        }

        fn btree_with_interrupt(
            &mut self,
            source: BtreeSource,
        ) -> DbResult<(AdmittedTree<'_>, &InterruptFlag)> {
            assert_eq!(source, MAIN);
            let (tree, guard) = self.tree.as_ref().unwrap();
            Ok(((tree, guard), &self.interrupt))
        }

        fn check_deferred_foreign_keys(&mut self) -> DbResult<()> {
            unreachable!()
        }
        fn rollback_all(&mut self, _: ResultCode) {
            unreachable!()
        }
        fn stage_autocommit(&mut self, _: AutocommitChange) {
            unreachable!()
        }
        fn begin_database(&mut self, _: DbId, _: TransactionRequest) -> DbResult<Option<i32>> {
            unreachable!()
        }
        fn uses_statement_journal(&self) -> bool {
            unreachable!()
        }
        fn remember_statement_constraints(&mut self, _: NonZeroU32, _: (i64, i64)) {
            unreachable!()
        }
        fn trip_savepoint_cursors(&mut self, _: DbId, _: ResultCode, _: bool) -> DbResult<()> {
            unreachable!()
        }
        fn apply_savepoint(&mut self, _: DbId, _: SavepointOp, _: i32) -> DbResult<()> {
            unreachable!()
        }
        fn expire_and_reset_schemas(&mut self) -> DbResult<()> {
            unreachable!()
        }
        fn expired(&self) -> bool {
            unreachable!()
        }
        fn expire_on_schema_mismatch(&mut self) {
            unreachable!()
        }
        fn schema_parse_active(&self) -> bool {
            unreachable!()
        }
        fn schema_cookie_written(&mut self, _: DbId, _: i32) {
            unreachable!()
        }
        fn file_format_written(&mut self, _: DbId, _: u8) {
            unreachable!()
        }
        fn expire_for_temp_cookie(&mut self) {
            unreachable!()
        }
        fn btree_pair(
            &mut self,
            _: BtreeSource,
            _: BtreeSource,
        ) -> DbResult<(AdmittedTree<'_>, AdmittedTree<'_>)> {
            unreachable!()
        }
        fn has_pre_update_hook(&self) -> bool {
            unreachable!()
        }
        fn has_update_hook(&self) -> bool {
            unreachable!()
        }
        fn trigger_depth(&self) -> usize {
            unreachable!()
        }
        fn pre_update(
            &mut self,
            _: &ChangeSite,
            _: Option<PreUpdateRecord<'_>>,
            _: Option<PreUpdateInput<'_>>,
        ) -> DbResult<()> {
            unreachable!()
        }
        fn post_update(&mut self, _: &ChangeSite) {
            unreachable!()
        }
        fn set_last_insert_rowid(&mut self, rowid: i64) {
            self.published_rowids.push(rowid);
        }
    }

    struct TestDb(PathBuf);

    impl TestDb {
        fn new() -> Self {
            static NEXT: AtomicU32 = AtomicU32::new(0);
            let dir = std::env::temp_dir().join(format!(
                "sqlite-vm-misc-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed),
            ));
            fs::create_dir(&dir).unwrap();
            Self(dir)
        }

        fn open(&self, locks: &mut BtreeLocks) -> Btree {
            let path = self.0.join("test.db");
            transaction::open(
                locks,
                Arc::new(UnixVfs::new(b"vm-misc-test", LockingStyle::Exclusive)),
                Some(&FileName {
                    path: path.as_os_str().as_encoded_bytes().into(),
                    parameters: Vec::new(),
                }),
                0,
                OpenFlags::MAIN_DB | OpenFlags::READ_WRITE | OpenFlags::CREATE,
            )
            .unwrap()
        }

        fn header_versions(&self) -> [u8; 2] {
            let mut versions = [0; 2];
            fs::File::open(self.0.join("test.db"))
                .unwrap()
                .read_exact_at(&mut versions, 18)
                .unwrap();
            versions
        }
    }

    impl Drop for TestDb {
        fn drop(&mut self) {
            // Lock coordination may leave additional sidecars next to the database.
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn vm(
        host: &Host<'_>,
        registers: u32,
        cursors: u32,
        columns: u32,
        ops: impl IntoIterator<Item = Instruction>,
    ) -> VmState {
        let mut builder = ProgramBuilder::new(ProgramLayout {
            registers,
            cursors,
            result_columns: columns,
            ..ProgramLayout::default()
        });
        for op in ops {
            builder.emit(op).unwrap();
        }
        VmState::new(Arc::new(builder.finish().unwrap()), host).unwrap()
    }

    fn run_active(vm: &mut VmState, host: &mut Host<'_>) -> DbResult<Flow> {
        let op = vm.active_instruction(vm.active_pc()).unwrap().clone();
        assert!(handles(op.opcode));
        run(vm, &op, host)
    }

    fn op4(mut op: Instruction, p4: P4) -> Instruction {
        op.p4 = p4;
        op
    }

    fn add_to_accumulator(ctx: &mut dyn core::sqliteint::FunctionContext, delta: i64) {
        let state = ctx.aggregate_state().get_or_insert_with(|| Box::new(0i64));
        *state.downcast_mut::<i64>().unwrap() += delta;
    }

    fn emit_accumulator(ctx: &mut dyn core::sqliteint::FunctionContext) {
        let sum = ctx
            .aggregate_state()
            .as_ref()
            .map_or(0, |state| *state.downcast_ref::<i64>().unwrap());
        ctx.set_result(Value::Integer(sum));
    }

    #[test]
    fn window_value_preserves_state_and_inverse_specializes_only_the_running_vm() {
        use Opcode::*;
        let mut host = Host::default();
        let sum = Arc::new(FuncDef::builtin(
            Arc::from(&b"test_sum"[..]),
            1,
            BuiltinFunction::Aggregate {
                needs_collation: false,
                flags: 0,
            },
            FunctionImplementation::Aggregate {
                step: Arc::new(|ctx, args| add_to_accumulator(ctx, args[0].int_value())),
                finalize: Arc::new(emit_accumulator),
                window: Some(WindowCallbacks {
                    value: Arc::new(emit_accumulator),
                    inverse: Arc::new(|ctx, args| add_to_accumulator(ctx, -args[0].int_value())),
                }),
            },
        ));
        let mut step = op4(
            Instruction::new(AggStep1, 0, 1, 2),
            P4::Function(sum.clone()),
        );
        step.p5 = 1;
        let mut inverse = op4(
            Instruction::new(AggInverse, 1, 1, 2),
            P4::Function(sum.clone()),
        );
        inverse.p5 = 1;
        let value = op4(
            Instruction::new(AggValue, 2, 1, 3),
            P4::Function(sum.clone()),
        );
        let finalizer = op4(Instruction::new(AggFinal, 2, 1, 0), P4::Function(sum));
        let mut vm = vm(&host, 3, 0, 0, [inverse]);
        vm.register_mut(Register(1)).unwrap().set_int64(12);
        assert!(matches!(run(&mut vm, &step, &mut host), Ok(Flow::Next)));
        assert!(matches!(run(&mut vm, &value, &mut host), Ok(Flow::Next)));
        assert_eq!(vm.register(Register(3)).unwrap().as_integer(), Some(12));

        vm.register_mut(Register(1)).unwrap().set_int64(5);
        assert!(matches!(run_active(&mut vm, &mut host), Ok(Flow::Next)));
        assert_eq!(vm.active_instruction(Pc(0)).unwrap().opcode, AggStep1);
        assert_eq!(vm.program().instruction(Pc(0)).unwrap().opcode, AggInverse);
        vm.register_mut(Register(1)).unwrap().set_int64(2);
        assert!(matches!(run_active(&mut vm, &mut host), Ok(Flow::Next)));
        assert!(matches!(
            run(&mut vm, &finalizer, &mut host),
            Ok(Flow::Next)
        ));
        assert_eq!(vm.register(Register(2)).unwrap().as_integer(), Some(5));
    }

    #[test]
    fn scalar_keeps_only_constant_aux_data_and_uses_the_execution_clock() {
        use Opcode::*;
        let mut clock_calls = 0;
        let mut host = Host {
            raw_clock: Some(Box::new(move || {
                clock_calls += 1;
                Some(100 * clock_calls)
            })),
            ..Host::default()
        };
        let function = Arc::new(FuncDef::builtin(
            Arc::from(&b"aux_and_clock"[..]),
            2,
            BuiltinFunction::Volatile {
                needs_collation: false,
            },
            FunctionImplementation::Scalar(Arc::new(|ctx, _| {
                let time = ctx.stmt_current_time().unwrap();
                assert_eq!(ctx.stmt_current_time(), Some(time));
                let cache = ctx.argument_aux_data().unwrap();
                assert!(cache.get_mut(1).is_none());
                let count = cache
                    .get_mut(0)
                    .map_or(1, |value| *value.downcast_ref::<i64>().unwrap() + 1);
                cache.insert(0, Box::new(count)).unwrap();
                cache.insert(1, Box::new(0)).unwrap();
                ctx.set_result(Value::Integer(time + count));
            })),
        ));
        let call = |output| {
            op4(
                Instruction::new(Function, 1, 1, output),
                P4::Function(Arc::clone(&function)),
            )
        };
        let mut vm = vm(
            &host,
            4,
            0,
            2,
            [
                Instruction::new(Noop, 0, 0, 0),
                call(3),
                call(4),
                Instruction::new(ResultRow, 3, 2, 0),
                Instruction::new(Goto, 0, 1, 0),
            ],
        );
        for expected in [101, 202] {
            let Ok(Step::Row(row)) = vm.step(&mut host) else {
                panic!("expected scalar results");
            };
            assert_eq!(
                [row[0].as_integer(), row[1].as_integer()],
                [Some(expected); 2]
            );
        }
        vm.reset(&mut host).unwrap();
        let Ok(Step::Row(row)) = vm.step(&mut host) else {
            panic!("expected scalar results after reset");
        };
        assert_eq!([row[0].as_integer(), row[1].as_integer()], [Some(301); 2]);
        vm.reset(&mut host).unwrap();
    }

    #[test]
    fn scalar_without_a_result_hides_the_previous_payload_until_register_release() {
        let mut host = Host::default();
        let released = Arc::new(AtomicBool::new(false));
        let in_callback = Arc::clone(&released);
        let function = Arc::new(FuncDef::builtin(
            Arc::from(&b"no_result"[..]),
            0,
            BuiltinFunction::Volatile {
                needs_collation: false,
            },
            FunctionImplementation::Scalar(Arc::new(move |_, _| {
                assert!(!in_callback.load(Ordering::Relaxed));
            })),
        ));
        let call = op4(
            Instruction::new(Opcode::Function, 0, 0, 1),
            P4::Function(function),
        );
        let mut vm = vm(&host, 1, 0, 0, [call]);
        let destructor_flag = Arc::clone(&released);
        vm.register_mut(Register(1))
            .unwrap()
            .set_pointer(
                42_u32,
                b"previous result",
                Some(FuncDestructor::new(move || {
                    destructor_flag.store(true, Ordering::Relaxed)
                })),
            )
            .unwrap();

        assert!(matches!(run_active(&mut vm, &mut host), Ok(Flow::Next)));
        let output = vm.register_mut(Register(1)).unwrap();
        assert!(matches!(output.value_ref(), Ok(ValueRef::Null)));
        assert_eq!(output.with_pointer(b"previous result", |p: &u32| *p), None);
        assert!(!released.load(Ordering::Relaxed));
        output.release();
        assert!(released.load(Ordering::Relaxed));
    }

    #[test]
    fn checkpoint_busy_writes_counts_but_a_hard_error_does_not() {
        use Opcode::*;
        let op = Instruction::new(Checkpoint, SQLITE_MAX_DB as i32, -1, 1);
        let mut host = Host {
            checkpoint: Some(Ok(CheckpointOutcome::Busy(Some(CheckpointFrames {
                log: 8,
                backfilled: 3,
            })))),
            ..Host::default()
        };
        let mut vm = vm(&host, 3, 0, 0, [op.clone()]);
        assert!(matches!(run(&mut vm, &op, &mut host).unwrap(), Flow::Next));
        assert_eq!(host.checkpoint_args, Some((None, CheckpointMode::Noop)));
        assert_eq!(
            [1, 2, 3].map(|r| vm.register(Register(r)).unwrap().as_integer()),
            [Some(1), Some(8), Some(3),]
        );

        let error = DbError::new(ResultCode(266), "checkpoint read failure");
        host.checkpoint = Some(Err(error.clone()));
        assert!(matches!(run(&mut vm, &op, &mut host), Err(actual) if actual == error));
        assert_eq!(vm.register(Register(2)).unwrap().as_integer(), Some(8));

        host.checkpoint = Some(Ok(CheckpointOutcome::Complete(None)));
        run(&mut vm, &op, &mut host).unwrap();
        assert_eq!(
            [1, 2, 3].map(|r| vm.register(Register(r)).unwrap().as_integer()),
            [Some(0), Some(-1), Some(-1)]
        );
    }

    #[test]
    fn pager_opcodes_release_the_old_result_before_storage_access_and_lend_busy_for_journal_mode() {
        use Opcode::*;
        for opcode in [JournalMode, Pagecount, MaxPgcnt] {
            let released = Arc::new(AtomicBool::new(false));
            let error = DbError::new(ResultCode::IOERR, "pager read failure");
            let mut host = Host {
                btree_failure: Some((Arc::clone(&released), opcode == JournalMode, error.clone())),
                ..Host::default()
            };
            let op = Instruction::new(opcode, 0, 1, 0);
            let mut vm = vm(&host, 1, 0, 0, [op.clone()]);
            vm.register_mut(Register(1))
                .unwrap()
                .set_pointer(
                    (),
                    b"previous result",
                    Some(FuncDestructor::new(move || {
                        released.store(true, Ordering::Relaxed)
                    })),
                )
                .unwrap();
            assert!(matches!(run(&mut vm, &op, &mut host), Err(actual) if actual == error));
        }
    }

    #[test]
    fn journal_mode_transitions_update_the_header_and_restore_the_mode_on_error() {
        let db = TestDb::new();
        let mut locks = BtreeLocks::default();
        let mut owned_tree = db.open(&mut locks);
        let admission = owned_tree.enter(&locks).unwrap();
        assert!(transaction::wal_supported(&owned_tree, &admission).unwrap());

        let mut host = Host {
            tree: Some((&mut owned_tree, &admission)),
            ..Host::default()
        };
        host.begin(TransactionRequest::Write);
        host.commit();

        let op = |mode| Instruction::new(Opcode::JournalMode, 0, 1, i32::from(mode));
        let wal = op(PAGER_JOURNALMODE_WAL);
        let delete = op(PAGER_JOURNALMODE_DELETE);
        let memory = op(PAGER_JOURNALMODE_MEMORY);
        let mut vm = vm(&host, 1, 0, 0, [wal.clone()]);
        let assert_mode = |host: &mut Host<'_>, vm: &mut VmState, mode, name: &[u8]| {
            let (tree, guard) = host.btree(MAIN).unwrap();
            assert_eq!(transaction::journal_mode(tree, guard).unwrap(), mode);
            assert_eq!(
                vm.register_mut(Register(1))
                    .unwrap()
                    .value_text(Encoding::Utf8)
                    .unwrap(),
                Some(name)
            );
        };

        host.transaction.autocommit = false;
        let error = DbError::new(
            ResultCode::ERROR,
            "cannot change into wal mode from within a transaction",
        );
        assert!(matches!(run(&mut vm, &wal, &mut host), Err(actual) if actual == error));
        let (tree, guard) = host.btree(MAIN).unwrap();
        assert_eq!(
            transaction::journal_mode(tree, guard).unwrap(),
            JournalMode::Delete
        );
        assert!(host.journal_versions.is_empty());
        host.transaction.autocommit = true;

        run(&mut vm, &memory, &mut host).unwrap();
        assert_mode(&mut host, &mut vm, JournalMode::Memory, b"memory");
        let error = DbError::new(ResultCode(266), "could not read header for version change");
        host.journal_version_failure = Some(error.clone());
        assert!(matches!(run(&mut vm, &wal, &mut host), Err(actual) if actual == error));
        assert_mode(&mut host, &mut vm, JournalMode::Memory, b"memory");
        assert_eq!(host.journal_versions, [(2, JournalMode::Off)]);
        assert_eq!(db.header_versions(), [1, 1]);

        assert!(matches!(run(&mut vm, &wal, &mut host), Ok(Flow::Next)));
        assert_mode(&mut host, &mut vm, JournalMode::Wal, b"wal");
        host.commit();
        assert_eq!(db.header_versions(), [2, 2]);

        host.begin(TransactionRequest::Write);
        let (tree, guard) = host.btree(MAIN).unwrap();
        mutation::update_meta(tree, guard, 1, 42).unwrap();
        host.commit();
        let wal_path = db.0.join("test.db-wal");
        assert!(wal_path.exists());

        host.transaction.active_readers = 2;
        let error = DbError::new(
            ResultCode::ERROR,
            "cannot change out of wal mode from within a transaction",
        );
        assert!(matches!(run(&mut vm, &delete, &mut host), Err(actual) if actual == error));
        let (tree, guard) = host.btree(MAIN).unwrap();
        assert_eq!(
            transaction::journal_mode(tree, guard).unwrap(),
            JournalMode::Wal
        );
        assert_eq!(host.journal_versions.len(), 2);
        assert!(wal_path.exists());
        host.transaction.active_readers = 1;

        assert!(matches!(run(&mut vm, &delete, &mut host), Ok(Flow::Next)));
        assert_mode(&mut host, &mut vm, JournalMode::Delete, b"delete");
        host.commit();
        assert_eq!(db.header_versions(), [1, 1]);
        assert!(!wal_path.exists());
        assert_eq!(
            host.journal_versions,
            [
                (2, JournalMode::Off),
                (2, JournalMode::Off),
                (1, JournalMode::Delete)
            ]
        );
        drop(host);
        drop(admission);
        transaction::close(
            &mut locks,
            owned_tree,
            ClosePolicy::NoCheckpoint,
            &InterruptFlag::default(),
        )
        .unwrap();
    }

    #[test]
    fn virtual_integrity_applies_the_length_limit_to_the_terminated_report() {
        let mut host = Host::default();
        let check = op4(
            Instruction::new(Opcode::VCheck, 0, 1, 2),
            P4::Table(TableId(7)),
        );
        let mut vm = vm(&host, 1, 0, 0, [check.clone()]);
        let output = Register(1);
        *vm.register_mut(output).unwrap() = Mem::new(ValueSettings {
            length_limit: 3,
            ..ValueSettings::default()
        });

        host.integrity = Some(Ok(Some(b"bad\0ignored".to_vec())));
        run(&mut vm, &check, &mut host).unwrap();
        assert_eq!(
            vm.register_mut(output)
                .unwrap()
                .value_text(Encoding::Utf8)
                .unwrap(),
            Some(&b"bad"[..])
        );

        host.integrity = Some(Ok(Some(b"long".to_vec())));
        run(&mut vm, &check, &mut host).unwrap();
        assert!(vm.register(output).unwrap().is_null());

        let error = DbError::new(ResultCode::LOCKED, "xIntegrity failed");
        host.integrity = Some(Err(error.clone()));
        assert!(matches!(run(&mut vm, &check, &mut host), Err(actual) if actual == error));
    }

    #[test]
    fn virtual_create_converts_table_names_without_changing_the_source_register() {
        let mut host = Host::default();
        let create = Instruction::new(Opcode::VCreate, 0, 1, 0);
        let mut vm = vm(&host, 1, 0, 0, [create]);
        let register = Register(1);
        let utf16 = b"t\0\xe9\0\0\0x\0";
        vm.register_mut(register).unwrap().set_value(Value::Text {
            bytes: utf16.to_vec(),
            encoding: Encoding::Utf16Le,
        });

        assert!(matches!(run_active(&mut vm, &mut host), Ok(Flow::Next)));
        assert_eq!(
            host.created.take(),
            Some((DbId::MAIN, b"t\xc3\xa9".to_vec()))
        );
        assert_eq!(
            vm.register(register).unwrap().cached_text(),
            Some((&utf16[..], Encoding::Utf16Le))
        );

        let heap = Heap::new(true);
        let mut memory = DbMemory::new(heap.clone(), Arc::default());
        memory.configure_lookaside(0, 0).unwrap();
        let mut name = Mem::default().with_memory(memory.memory());
        name.set_text(Some(ByteSource::Static(b"create_me")), ByteLength::Exact(9))
            .unwrap();
        *vm.register_mut(register).unwrap() = name;
        heap.set_allocation_fault(Some(Arc::new(|_| true)));
        assert!(matches!(run_active(&mut vm, &mut host), Ok(Flow::Next)));
        assert_eq!(host.created, Some((DbId::MAIN, b"create_me".to_vec())));
        assert!(!memory.malloc_failed());
    }

    #[test]
    fn virtual_rename_borrows_utf8_without_allocating_a_terminator() {
        let mut host = Host::default();
        let table = VirtualTableId(7);
        let rename = op4(
            Instruction::new(Opcode::VRename, 1, 0, 0),
            P4::VirtualTable(table),
        );
        let mut vm = vm(&host, 1, 0, 0, [rename.clone()]);
        let heap = Heap::new(true);
        let mut memory = DbMemory::new(heap.clone(), Arc::default());
        memory.configure_lookaside(0, 0).unwrap();
        let mut name = Mem::default().with_memory(memory.memory());
        name.set_text(Some(ByteSource::Static(b"rename_me")), ByteLength::Exact(9))
            .unwrap();
        *vm.register_mut(Register(1)).unwrap() = name;
        heap.set_allocation_fault(Some(Arc::new(|_| true)));

        assert!(matches!(run(&mut vm, &rename, &mut host), Ok(Flow::Next)));
        assert_eq!(host.renamed, Some((table, b"rename_me".to_vec())));
        assert!(!memory.malloc_failed());
    }

    #[test]
    fn init_resets_once_generations_and_trace_neither_jumps_nor_counts_as_a_run() {
        use Opcode::*;
        let mut host = Host {
            once_reset_threshold: Some(1),
            ..Host::default()
        };
        let init = op4(
            Instruction::new(Init, 0, 1, 0),
            P4::Bytes(Arc::from(&b"-- init\0ignored"[..])),
        );
        let mut vm = vm(
            &host,
            1,
            0,
            1,
            [
                init,
                Instruction::new(Once, 0, 2, 0),
                Instruction::new(ResultRow, 1, 1, 0),
                Instruction::new(Halt, 0, 0, 0),
            ],
        );
        assert!(matches!(vm.step(&mut host), Ok(Step::Row(_))));
        assert_eq!(vm.active_instruction(Pc(1)).unwrap().p1, Operand::Int(1));
        vm.reset(&mut host).unwrap();
        host.statement_traces.clear();

        assert!(matches!(
            run_active(&mut vm, &mut host),
            Ok(Flow::Jump(Pc(1)))
        ));
        assert_eq!(vm.active_instruction(Pc(1)).unwrap().p1, Operand::Int(0));
        assert_eq!(vm.active_instruction(Pc(0)).unwrap().p1, Operand::Int(1));
        assert_eq!(vm.run_count(), 2);

        let trace = op4(
            Instruction::new(Trace, i32::MAX, 3, 0),
            P4::Bytes(Arc::from(&b"-- trigger"[..])),
        );
        assert!(matches!(run(&mut vm, &trace, &mut host), Ok(Flow::Next)));
        assert_eq!(vm.run_count(), 2);
        assert_eq!(
            host.statement_traces
                .iter()
                .map(Vec::as_slice)
                .collect::<Vec<_>>(),
            [&b"-- init"[..], &b"-- trigger"[..]]
        );
    }

    #[test]
    fn virtual_update_keeps_extended_errors_and_only_ignores_supported_constraints() {
        use Opcode::*;
        let error = DbError::new(ResultCode::CONSTRAINT_TRIGGER, "constraint from xUpdate");
        for (supported, action, expected, changes) in [
            (true, ConflictAction::Ignore, None, 0),
            (
                true,
                ConflictAction::Replace,
                Some(ConflictAction::Abort),
                0,
            ),
            (true, ConflictAction::Fail, Some(ConflictAction::Fail), 0),
            (
                true,
                ConflictAction::Rollback,
                Some(ConflictAction::Rollback),
                0,
            ),
            (false, ConflictAction::Ignore, None, 1),
        ] {
            let mut host = Host {
                update: Some((supported, Err(error.clone().into()))),
                ..Host::default()
            };
            let mut update = op4(
                Instruction::new(VUpdate, 1, 2, 1),
                P4::VirtualTable(VirtualTableId(7)),
            );
            update.p5 = action as u16;
            let mut vm = vm(&host, 2, 0, 0, [update]);
            vm.register_mut(Register(2)).unwrap().set_int64(33);
            let result = run_active(&mut vm, &mut host);
            if !supported {
                assert!(matches!(result, Err(actual) if actual == error));
            } else if let Some(expected) = expected {
                assert!(matches!(
                    result,
                    Ok(Flow::AbortWithAction { error: actual, action })
                        if actual == AbortError::Diagnostic(error.clone()) && action == expected
                ));
            } else {
                assert!(matches!(result, Ok(Flow::Next)));
            }
            vm.with_function_frame(|frame, _, _, _| assert_eq!(*frame.changes, changes));
            assert_eq!(host.update_actions, [action]);
            assert!(host.published_rowids.is_empty());
        }
    }

    #[test]
    fn virtual_update_publishes_only_successful_insert_rowids_and_preserves_ignored_message() {
        let diagnostic = DbError::new(ResultCode::CONSTRAINT_TRIGGER, "ignored module diagnostic");
        for ignored in [false, true] {
            let mut host = Host {
                update: Some((
                    true,
                    if ignored {
                        Err(diagnostic.clone().into())
                    } else {
                        Ok(71)
                    },
                )),
                progress: ignored.then(|| {
                    (
                        std::num::NonZeroU32::new(2).unwrap(),
                        Box::new(|| true) as Box<dyn FnMut() -> bool>,
                    )
                }),
                ..Host::default()
            };
            let mut update = op4(
                Instruction::new(Opcode::VUpdate, 1, 2, 1),
                P4::VirtualTable(VirtualTableId(7)),
            );
            update.p5 = ConflictAction::Ignore as u16;
            let mut vm = vm(
                &host,
                2,
                0,
                0,
                [
                    Instruction::new(Opcode::Integer, 33, 2, 0),
                    update,
                    Instruction::new(Opcode::Halt, 0, 0, 0),
                ],
            );
            if ignored {
                let error = vm.step(&mut host).err().unwrap();
                assert_eq!(error.code, ResultCode::INTERRUPT);
                assert_eq!(error.message_bytes(), diagnostic.message_bytes());
                assert!(host.published_rowids.is_empty());
            } else {
                assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
                assert_eq!(host.published_rowids, [71]);
            }
            assert_eq!(host.update_actions, [ConflictAction::Ignore]);
        }
    }

    #[test]
    fn virtual_update_ignores_the_constraint_but_only_imports_a_present_message() {
        use Opcode::*;
        let code = ResultCode::CONSTRAINT_TRIGGER;
        for (error, prior, message) in [
            (
                DbError::new(code, "ignored module diagnostic").into(),
                None,
                "ignored module diagnostic",
            ),
            (DbError::new(code, "").into(), None, ""),
            (AbortError::Code(code), None, "interrupted"),
            (
                AbortError::Code(code),
                Some("prior diagnostic"),
                "prior diagnostic",
            ),
        ] {
            let mut host = Host {
                update: Some((true, Err(error))),
                progress: Some((std::num::NonZeroU32::new(3).unwrap(), Box::new(|| true))),
                ..Default::default()
            };
            let mut update = op4(
                Instruction::new(VUpdate, 1, 2, 1),
                P4::VirtualTable(VirtualTableId(7)),
            );
            update.p5 = ConflictAction::Ignore as u16;
            let mut vm = vm(
                &host,
                2,
                0,
                0,
                [
                    Instruction::new(Integer, 33, 2, 0),
                    update,
                    Instruction::new(Goto, 0, 3, 0),
                    Instruction::new(Halt, 0, 0, 0),
                ],
            );
            if let Some(prior) = prior {
                vm.record_statement_message(DbError::new(ResultCode::OK, prior));
            }
            let expected = DbError::new(ResultCode::INTERRUPT, message);
            assert_eq!(vm.step(&mut host).err(), Some(expected.clone()));
            let [(site, error)] = host.aborts.as_slice() else {
                panic!("expected one abort at the jump");
            };
            assert_eq!((site.pc, site.opcode, error), (Pc(2), Goto, &expected));
        }
    }

    #[test]
    fn virtual_column_reads_null_from_an_unopened_nullrow_placeholder() {
        let mut host = Host::default();
        let column = Instruction::new(Opcode::VColumn, 0, 0, 1);
        let mut vm = vm(&host, 1, 1, 0, [column.clone()]);
        vm.with_function_frame(|frame, _, _, _| {
            frame.cursors[0] = Some(CursorSlot {
                cursor: VmCursor::Pseudo {
                    record: None,
                    columns: 1,
                },
                null_row: true,
                sequence: 0,
                execution: CursorExecution::default(),
            });
        });
        vm.register_mut(Register(1)).unwrap().set_int64(33);
        run(&mut vm, &column, &mut host).unwrap();
        assert!(vm.register(Register(1)).unwrap().is_null());
        assert_eq!(host.column_calls, 0);
    }

    #[test]
    fn virtual_column_hides_previous_result_without_releasing_it() {
        let mut host = Host::default();
        let open = op4(
            Instruction::new(Opcode::VOpen, 0, 0, 0),
            P4::VirtualTable(VirtualTableId(7)),
        );
        let column = Instruction::new(Opcode::VColumn, 0, 0, 1);
        let mut vm = vm(&host, 1, 1, 0, [column]);
        run(&mut vm, &open, &mut host).unwrap();
        let released = Arc::new(AtomicBool::new(false));
        let flag = Arc::clone(&released);
        vm.register_mut(Register(1))
            .unwrap()
            .set_pointer(
                42_u32,
                b"previous result",
                Some(FuncDestructor::new(move || {
                    flag.store(true, Ordering::Relaxed)
                })),
            )
            .unwrap();

        assert!(matches!(run_active(&mut vm, &mut host), Ok(Flow::Next)));
        let output = vm.register_mut(Register(1)).unwrap();
        assert!(matches!(output.value_ref(), Ok(ValueRef::Null)));
        assert_eq!(output.subtype(), None);
        assert_eq!(output.with_pointer(b"previous result", |p: &u32| *p), None);
        assert!(!released.load(Ordering::Relaxed));
        output.set_int64(1);
        assert!(released.load(Ordering::Relaxed));

        output.set_no_change();
        assert!(matches!(run_active(&mut vm, &mut host), Ok(Flow::Next)));
        assert!(matches!(
            vm.register(Register(1)).unwrap().value_ref(),
            Ok(ValueRef::Null)
        ));
        vm.reset(&mut host).unwrap();
    }

    #[test]
    fn virtual_cursor_reuses_open_slot_and_handles_null_rows_and_filter_arguments() {
        use Opcode::*;
        let mut host = Host {
            eof: true,
            ..Host::default()
        };
        let open = op4(
            Instruction::new(VOpen, 0, 0, 0),
            P4::VirtualTable(VirtualTableId(7)),
        );
        let mut column = Instruction::new(VColumn, 0, 0, 1);
        column.p5 = u16::from(OPFLAG_NOCHNG);
        let next = Instruction::new(VNext, 0, 1, 0);
        let mut vm = vm(&host, 4, 1, 0, [open.clone(), next.clone()]);
        run(&mut vm, &open, &mut host).unwrap();
        run(&mut vm, &open, &mut host).unwrap();
        assert_eq!(host.open_calls, 1);
        run(&mut vm, &column, &mut host).unwrap();
        assert!(host.saw_no_change);
        assert!(vm.register(Register(1)).unwrap().is_no_change());
        assert!(matches!(
            run(&mut vm, &next, &mut host),
            Ok(Flow::JumpWithInterrupt(Pc(1)))
        ));

        vm.with_function_frame(|frame, _, _, _| frame.cursors[0].as_mut().unwrap().null_row = true);
        run(&mut vm, &column, &mut host).unwrap();
        assert!(!vm.register(Register(1)).unwrap().is_no_change());
        assert!(matches!(run(&mut vm, &next, &mut host), Ok(Flow::Next)));
        assert_eq!((host.column_calls, host.next_calls), (1, 1));

        let filter = op4(
            Instruction::new(VFilter, 0, 1, 1),
            P4::Bytes(Arc::from(&b"plan"[..])),
        );
        for (reg, value) in [(1, -3), (2, 2), (3, 73), (4, 91)] {
            vm.register_mut(Register(reg)).unwrap().set_int64(value);
        }
        assert!(matches!(
            run(&mut vm, &filter, &mut host),
            Ok(Flow::Jump(Pc(1)))
        ));
        assert_eq!(host.filtered_args, [73, 91]);
        vm.with_function_frame(|frame, _, _, _| {
            assert!(!frame.cursors[0].as_ref().unwrap().null_row)
        });

        for invalid_count in [3, -1, (1i64 << 32) + 2] {
            vm.register_mut(Register(2))
                .unwrap()
                .set_int64(invalid_count);
            assert!(run(&mut vm, &filter, &mut host).is_err());
        }
        vm.reset(&mut host).unwrap();
    }

    #[test]
    fn virtual_filter_reads_in_list_values_and_treats_a_failed_first_read_at_eof_as_done() {
        use Opcode::*;
        let db = TestDb::new();
        let mut locks = BtreeLocks::default();
        let mut owned_tree = db.open(&mut locks);
        let admission = owned_tree.enter(&locks).unwrap();
        let mut host = Host {
            tree: Some((&mut owned_tree, &admission)),
            ..Host::default()
        };
        host.begin(TransactionRequest::Write);
        let index = Arc::new(KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 1,
            fields: vec![KeyField {
                collation: KeyCollation::IntrinsicBinary,
                sort: SortFlags::default(),
            }],
        });
        let (tree, guard) = host.btree(MAIN).unwrap();
        let root = mutation::create_table(tree, guard, BTREE_BLOBKEY).unwrap();
        let page_size = u64::from(transaction::page_size(tree));
        let mut writer =
            open_cursor_locked(tree, guard, root, BTREE_WRCSR, Some(index.clone())).unwrap();
        let mut compare = |bytes: &[u8], key: &mut UnpackedRecord<'_>| {
            record_compare(bytes, key, &mut |_, _, _, _| {
                panic!("unexpected named collation")
            })
        };
        for (encoded_key, value) in [
            (&[2, 0][..], Value::Null),
            (&[2, 1, 42], Value::Integer(42)),
        ] {
            mutation::insert(
                tree,
                guard,
                &mut writer,
                &BtreePayload::Index {
                    encoded_key,
                    unpacked_key: &[value],
                },
                InsertHint {
                    flags: 0,
                    seek: KeyOrder::Equal,
                },
                Some(IndexRecordOps {
                    unpack: &mut record_unpack,
                    compare: &mut compare,
                }),
            )
            .unwrap();
        }
        close_cursor(tree, guard, writer).unwrap();
        host.commit();

        let open = op4(
            Instruction::new(VOpen, 0, 0, 0),
            P4::VirtualTable(VirtualTableId(7)),
        );
        let init_in = Instruction::new(VInitIn, 1, 3, 4);
        let filter = Instruction::new(VFilter, 0, 2, 1);
        let mut vm = vm(
            &host,
            4,
            2,
            0,
            [open.clone(), init_in.clone(), filter.clone()],
        );
        for (corrupt, fault_next, expected) in [
            (false, false, &[None, Some(42)][..]),
            (false, true, &[][..]),
            (true, false, &[][..]),
        ] {
            host.in_fault_on_next = fault_next;
            if corrupt {
                // Force the next root-page load to reject its page type.
                fs::OpenOptions::new()
                    .write(true)
                    .open(db.0.join("test.db"))
                    .unwrap()
                    .write_all_at(&[0], u64::from(root - 1) * page_size)
                    .unwrap();
                let (tree, guard) = host.btree(MAIN).unwrap();
                mutation::clear_cache(tree, guard).unwrap();
            }
            host.begin(TransactionRequest::Read);
            let (tree, guard) = host.btree(MAIN).unwrap();
            let mut cursor = open_cursor_locked(tree, guard, root, 0, Some(index.clone())).unwrap();
            if corrupt {
                assert_eq!(
                    cursor.first(tree, guard).unwrap_err().code,
                    ResultCode::CORRUPT
                );
                assert!(cursor.eof(tree, guard).unwrap());
            }
            vm.with_function_frame(|frame, _, _, _| {
                frame.cursors[1] = Some(CursorSlot {
                    cursor: VmCursor::Btree {
                        source: MAIN,
                        cursor,
                    },
                    null_row: false,
                    sequence: 0,
                    execution: CursorExecution::default(),
                });
            });
            vm.register_mut(Register(1)).unwrap().set_int64(0);
            vm.register_mut(Register(2)).unwrap().set_int64(1);
            assert!(matches!(run(&mut vm, &open, &mut host), Ok(Flow::Next)));
            assert!(matches!(run(&mut vm, &init_in, &mut host), Ok(Flow::Next)));
            let result = run(&mut vm, &filter, &mut host);
            if fault_next {
                assert!(
                    matches!(result, Err(error) if error == DbError::new(ResultCode::IOERR_NOMEM, "B-tree cursor invalidated"))
                );
            } else {
                assert!(matches!(result, Ok(Flow::Next)));
            }
            assert_eq!(host.filtered_in, expected);
            // Direct handler calls do not activate the VM for reset-time cleanup.
            vm.with_function_frame(|frame, _, _, _| {
                frame
                    .cursors
                    .iter_mut()
                    .try_for_each(|slot| CursorSlot::close(slot, &mut host).map(drop))
            })
            .unwrap();
            host.commit();
        }
        drop(host);
        drop(admission);
        transaction::close(
            &mut locks,
            owned_tree,
            ClosePolicy::NoCheckpoint,
            &InterruptFlag::default(),
        )
        .unwrap();
    }

    #[test]
    fn virtual_next_at_eof_requests_an_interrupt_check_on_fallthrough() {
        use Opcode::*;
        let mut host = Host {
            eof: true,
            interrupt_on_next: true,
            ..Host::default()
        };
        let open = op4(
            Instruction::new(VOpen, 0, 0, 0),
            P4::VirtualTable(VirtualTableId(7)),
        );
        let mut vm = vm(
            &host,
            0,
            1,
            0,
            [
                open,
                Instruction::new(VNext, 0, 1, 0),
                Instruction::new(Halt, 0, 0, 0),
            ],
        );
        assert!(matches!(vm.step(&mut host), Err(error) if error.code == ResultCode::INTERRUPT));
        assert_eq!(vm.vm_steps(), 2);
        assert_eq!(host.open_calls, 1);
        assert_eq!(host.next_calls, 1);
    }

    #[test]
    fn subtype_round_trip_truncates_to_a_byte_and_distinguishes_zero_from_absent() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(&host, 2, 0, 0, [Instruction::new(SetSubtype, 1, 2, 0)]);
        vm.register_mut(Register(1)).unwrap().set_int64(-256);
        vm.register_mut(Register(2)).unwrap().set_int64(42);
        run(&mut vm, &Instruction::new(SetSubtype, 1, 2, 0), &mut host).unwrap();
        assert_eq!(vm.register(Register(2)).unwrap().as_integer(), Some(42));
        run(&mut vm, &Instruction::new(GetSubtype, 2, 1, 0), &mut host).unwrap();
        assert_eq!(vm.register(Register(1)).unwrap().as_integer(), Some(0));
        run(&mut vm, &Instruction::new(ClrSubtype, 2, 0, 0), &mut host).unwrap();
        run(&mut vm, &Instruction::new(GetSubtype, 2, 2, 0), &mut host).unwrap();
        assert!(vm.register(Register(2)).unwrap().is_null());
    }

    #[test]
    fn bloom_filter_handles_zero_blob_and_matches_integer_real_keys() {
        use Opcode::*;
        let mut host = Host::default();
        let add = op4(Instruction::new(FilterAdd, 1, 0, 2), P4::Int32(1));
        let filter = op4(Instruction::new(Filter, 1, 1, 2), P4::Int32(1));
        let mut vm = vm(&host, 2, 0, 0, [add.clone(), filter.clone()]);
        vm.register_mut(Register(1)).unwrap().set_zero_blob(2);
        vm.register_mut(Register(2)).unwrap().set_int64(-1);
        assert!(matches!(
            run(&mut vm, &filter, &mut host),
            Ok(Flow::Jump(Pc(1)))
        ));
        run(&mut vm, &add, &mut host).unwrap();
        assert_eq!(
            vm.register_mut(Register(1)).unwrap().value_blob().unwrap(),
            Some(&[0, 128][..])
        );
        vm.register_mut(Register(2)).unwrap().set_double(-1.0);
        assert!(matches!(run(&mut vm, &filter, &mut host), Ok(Flow::Next)));
        vm.register_mut(Register(2)).unwrap().set_int64(0);
        assert!(matches!(
            run(&mut vm, &filter, &mut host),
            Ok(Flow::Jump(Pc(1)))
        ));
    }

    #[test]
    fn virtual_in_rejects_impossible_record_extent_before_loading_its_payload() {
        let result = read_in_record(512 * 1024 * 1024, 4096, |_| {
            panic!("unexpected payload read")
        });
        assert_eq!(result.unwrap_err().code, ResultCode::CORRUPT);
        let result = read_in_record(u32::MAX, i64::MAX, |_| panic!("unexpected payload read"));
        assert_eq!(result.unwrap_err().code, ResultCode::NOMEM);
    }

    #[test]
    fn virtual_in_record_distinguishes_null_from_malformed_payload() {
        assert_eq!(
            decode_in_record(&[2, 0], Encoding::Utf8).unwrap(),
            Value::Null
        );
        assert_eq!(
            decode_in_record(&[2, 1, 255], Encoding::Utf8).unwrap(),
            Value::Integer(-1)
        );
        for invalid in [&[1][..], &[2, 0x80], &[2, 1], &[3, 0], &[3, 0, 0]] {
            assert_eq!(
                decode_in_record(invalid, Encoding::Utf8).unwrap_err().code,
                ResultCode::CORRUPT
            );
        }
    }

    #[test]
    fn virtual_in_record_reads_multibyte_serial_types_in_the_database_encoding() {
        let text = [b'x', 0].repeat(60);
        let mut record = vec![3, 0x81, 0x7d]; // A 120-byte TEXT field has serial type 253.
        record.extend_from_slice(&text);
        assert_eq!(
            decode_in_record(&record, Encoding::Utf16Le).unwrap(),
            Value::Text {
                bytes: text,
                encoding: Encoding::Utf16Le,
            }
        );
    }
}
