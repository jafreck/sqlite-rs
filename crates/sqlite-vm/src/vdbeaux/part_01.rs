//! Statement construction and connection-side VDBE finalization.
//!
//! `ProgramBuilder` owns opcode/label allocation and fixups. The execution
//! spine owns registers, cursor and frame disposal, and the halt transition.
//! Connection-wide transaction effects run through admitted host services.

use std::{borrow::Cow, num::NonZeroU32, sync::Arc};

use core::sqliteint::{
    strlen30_nn, ConflictAction, DbError, DbId, DbMask, DbResult, DiagnosticHost, FileName,
    FuncDef, KeyInfo, NameFlags, Parse, Pc, PrepareFlags, Register, ResultCode, SavepointOp,
    StatementId, SubProgramId, OPFLAG_TYPEOFARG, SQLITE_MAX_DB,
};
use core::util::VList;
use storage::{btree::TransactionState as BtreeTransaction, pager::JournalMode};

use crate::exec::transaction_cursor::TransactionState;
use crate::opcodes::Opcode;
use crate::program::{
    invalid, Instruction, Label, Operand, Program, ProgramBuilder, ProgramLayout, ScanStatus,
    SubProgram, P4,
};
use crate::vdbe::{
    HaltContext, HaltOutcome, NonterminalError, VmFinalizationHost, VmHost, VmState,
};
use crate::vdbeaux::part_02::ReprepareOnBind;
use crate::vdbeint::{OpListEntry, PREPARE_SAVESQL};

// The declarations encountered in this slice whose bodies are owned by
// the record and cursor slice use that slice's implementation directly.
pub use crate::vdbeaux::part_02::{
    alloc_unpacked_record, blob_compare, compare_collated_text, cursor_restore, finish_moveto,
    int_float_compare, one_byte_serial_type_len, record_compare, record_compare_with_skip,
    record_unpack, serial_get, serial_type_len, value_compare, StatementMetadata, SMALL_TYPE_SIZES,
};
pub use crate::vdbeint::{
    display_p4, ColumnNameSlot, ExplainListing, ExplainMode, ExplainRow, P4Display, ProgramListing,
};

pub enum LoadLiteral<'a> {
    Integer(i32),
    String(Option<&'a [u8]>),
}

impl ProgramBuilder {
    pub fn emit_op0(&mut self, opcode: Opcode) -> DbResult<Pc> {
        self.emit_op3(opcode, 0, 0, 0)
    }

    pub fn emit_op1(&mut self, opcode: Opcode, p1: i32) -> DbResult<Pc> {
        self.emit_op3(opcode, p1, 0, 0)
    }

    pub fn emit_op2(&mut self, opcode: Opcode, p1: i32, p2: i32) -> DbResult<Pc> {
        self.emit_op3(opcode, p1, p2, 0)
    }

    pub fn emit_op3(&mut self, opcode: Opcode, p1: i32, p2: i32, p3: i32) -> DbResult<Pc> {
        self.emit(Instruction::new(opcode, p1, p2, p3))
    }

    pub fn emit_op4(&mut self, opcode: Opcode, p1: i32, p2: i32, p3: i32, p4: P4) -> DbResult<Pc> {
        let mut op = Instruction::new(opcode, p1, p2, p3);
        op.p4 = p4;
        self.emit(op)
    }

    pub fn emit_op4_int(
        &mut self,
        opcode: Opcode,
        p1: i32,
        p2: i32,
        p3: i32,
        p4: i32,
    ) -> DbResult<Pc> {
        self.emit_op4(opcode, p1, p2, p3, P4::Int32(p4))
    }

    pub fn emit_op_list(&mut self, ops: &[OpListEntry]) -> DbResult<Pc> {
        self.emit_relative(ops)
    }

    pub fn emit_goto(&mut self, target: Operand) -> DbResult<Pc> {
        let mut op = Instruction::new(Opcode::Goto, 0, 0, 0);
        op.p2 = target;
        self.emit(op)
    }

    pub fn emit_load_string(&mut self, destination: Register, bytes: &[u8]) -> DbResult<Pc> {
        let mut op = Instruction::new(Opcode::String8, 0, 0, 0);
        op.p2 = Operand::Register(destination);
        op.p4 = text_operand(bytes, None)?;
        self.emit(op)
    }

    pub fn emit_multi_load(
        &mut self,
        first: Register,
        literals: &[LoadLiteral<'_>],
        result_row: bool,
    ) -> DbResult<()> {
        let count = i32::try_from(literals.len()).map_err(|_| invalid("too many literals"))?;
        let first = Operand::Register(first).as_register()?.0;
        first
            .checked_add((count as u32).saturating_sub(1))
            .filter(|&last| i32::try_from(last).is_ok())
            .ok_or_else(|| invalid("literal register span overflows"))?;
        for (index, literal) in literals.iter().enumerate() {
            let destination = first + index as u32;
            match literal {
                LoadLiteral::Integer(value) => {
                    self.emit_op2(Opcode::Integer, *value, destination as i32)?;
                }
                LoadLiteral::String(Some(bytes)) => {
                    self.emit_load_string(Register(destination), bytes)?;
                }
                LoadLiteral::String(None) => {
                    self.emit_op2(Opcode::Null, 0, destination as i32)?;
                }
            }
        }
        if result_row {
            self.emit_op2(Opcode::ResultRow, first as i32, count)?;
        }
        Ok(())
    }

    pub fn change_opcode(&mut self, at: Pc, opcode: Opcode) -> DbResult<()> {
        self.instruction_mut(at)?.opcode = opcode;
        Ok(())
    }

    pub fn change_p1(&mut self, at: Pc, value: Operand) -> DbResult<()> {
        self.instruction_mut(at)?.p1 = value;
        Ok(())
    }

    pub fn change_p2(&mut self, at: Pc, value: Operand) -> DbResult<()> {
        self.instruction_mut(at)?.p2 = value;
        Ok(())
    }

    pub fn change_p3(&mut self, at: Pc, value: Operand) -> DbResult<()> {
        self.instruction_mut(at)?.p3 = value;
        Ok(())
    }

    pub fn last_instruction(&mut self) -> DbResult<&mut Instruction> {
        let tail = tail_pc(self)?;
        self.instruction_mut(tail)
    }

    pub fn change_p5(&mut self, flags: u16) -> DbResult<()> {
        self.last_instruction()?.p5 = flags;
        Ok(())
    }

    /// `None` addresses the most recently emitted instruction.
    pub fn change_p4(&mut self, at: Option<Pc>, value: P4) -> DbResult<()> {
        let op = match at {
            Some(pc) => self.instruction_mut(pc)?,
            None => self.last_instruction()?,
        };
        op.p4 = value;
        Ok(())
    }

    pub fn change_p4_text(
        &mut self,
        at: Option<Pc>,
        bytes: &[u8],
        len: Option<usize>,
    ) -> DbResult<()> {
        self.change_p4(at, text_operand(bytes, len)?)
    }

    pub fn append_p4(&mut self, value: P4) -> DbResult<()> {
        let op = self.last_instruction()?;
        if !matches!(op.p4, P4::None)
            || matches!(value, P4::None | P4::Int32(_) | P4::VirtualTable(_))
        {
            return Err(invalid("cannot append P4 to this instruction"));
        }
        op.p4 = value;
        Ok(())
    }

    /// The compiler resolves the index's KeyInfo before transferring it here.
    pub fn set_p4_key_info(&mut self, key: Arc<KeyInfo>) -> DbResult<()> {
        self.append_p4(P4::KeyInfo(key))
    }

    pub fn change_to_noop(&mut self, at: Pc) -> DbResult<()> {
        let op = self.instruction_mut(at)?;
        op.opcode = Opcode::Noop;
        op.p4 = P4::None;
        for operand in [&mut op.p1, &mut op.p2, &mut op.p3] {
            if matches!(operand, Operand::Label(_)) {
                *operand = Operand::Int(0);
            }
        }
        Ok(())
    }

    pub fn typeof_column(&mut self, destination: Register) -> DbResult<()> {
        let op = self.last_instruction()?;
        if op.opcode == Opcode::Column && op.p3.as_register()? == destination {
            op.p5 |= u16::from(OPFLAG_TYPEOFARG);
        }
        Ok(())
    }

    pub fn jump_here(&mut self, at: Pc) -> DbResult<()> {
        self.change_p2(at, Operand::Address(self.next_pc()))
    }

    /// The compiler uses this only for a tail not referenced by other jumps.
    pub fn jump_here_or_pop(&mut self, at: Pc) -> DbResult<()> {
        if at.0.checked_add(1) != Some(self.next_pc().0) {
            return self.jump_here(at);
        }
        let op = self.instruction_mut(at)?;
        if !matches!(op.opcode, Opcode::Once | Opcode::If | Opcode::FkIfZero)
            || !matches!(op.p4, P4::None)
        {
            return Err(invalid("instruction is not an elidable tail jump"));
        }
        self.pop_last_instruction(at)?;
        Ok(())
    }

    pub fn run_only_once(&mut self) -> DbResult<Pc> {
        self.emit_op2(Opcode::Expire, 1, 1)
    }

    pub fn make_reusable(&mut self, marker: Pc) -> DbResult<()> {
        let op = self.instruction_mut(marker)?;
        if op.opcode != Opcode::Expire || op.p1.as_i32()? != 1 || op.p2.as_i32()? != 1 {
            return Err(invalid("instruction is not a run-once marker"));
        }
        op.opcode = Opcode::Noop;
        Ok(())
    }

    pub fn uses_btree(&mut self, db: DbId, sharable: bool) {
        self.metadata.databases.set(db);
        if sharable && db != DbId::TEMP {
            self.metadata.lock_mask.set(db);
        }
    }

    pub fn has_subprograms(&self) -> bool {
        !self.metadata.subprograms.is_empty()
    }

    pub fn link_subprogram(&mut self, subprogram: SubProgram) -> DbResult<SubProgramId> {
        self.add_subprogram(subprogram)
    }
}

fn tail_pc(builder: &ProgramBuilder) -> DbResult<Pc> {
    builder
        .next_pc()
        .0
        .checked_sub(1)
        .map(Pc)
        .ok_or_else(|| invalid("program has no last instruction"))
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn text_operand(bytes: &[u8], len: Option<usize>) -> DbResult<P4> {
    let bytes = bytes
        .get(..len.unwrap_or_else(|| strlen30_nn(bytes)))
        .ok_or_else(|| invalid("P4 text length is outside its buffer"))?;
    Ok(P4::Bytes(Arc::from(copy_bytes(bytes)?)))
}

#[derive(Default)]
pub struct ResultColumns(Vec<[Option<Vec<u8>>; 5]>);

impl ResultColumns {
    pub fn set_name(
        &mut self,
        column: usize,
        slot: ColumnNameSlot,
        name: Option<&[u8]>,
    ) -> DbResult<()> {
        let field = self
            .0
            .get_mut(column)
            .ok_or_else(|| invalid("result column is outside the statement layout"))?;
        field[slot as usize] = name
            .map(|name| copy_bytes(&name[..strlen30_nn(name)]))
            .transpose()?;
        Ok(())
    }

    pub fn name(&self, column: usize, slot: ColumnNameSlot) -> Option<&[u8]> {
        self.0.get(column)?[slot as usize].as_deref()
    }
}

/// The parser loan ends when the draft is packaged as a root or subprogram.
pub struct VdbeBuilder<'parse, 'sql> {
    parse: &'parse mut Parse<'sql>,
    code: ProgramBuilder,
    columns: ResultColumns,
    reprepare_on_bind: ReprepareOnBind,
    label_resolution_limit: usize,
}

pub struct PreparedCode {
    pub program: Arc<Program>,
    pub columns: ResultColumns,
    pub variable_names: VList,
    pub metadata: StatementMetadata,
    pub reprepare_on_bind: ReprepareOnBind,
    pub uses_statement_journal: bool,
    pub max_arguments: u32,
    pub explain: Option<ExplainMode>,
}

impl PreparedCode {
    pub fn into_ready(self, host: &dyn VmHost) -> DbResult<ReadyStatement> {
        let mut vm = VmState::new(self.program, host)?;
        vm.set_variable_names(self.variable_names);
        Ok(ReadyStatement {
            vm,
            columns: self.columns,
            metadata: self.metadata,
            reprepare_on_bind: self.reprepare_on_bind,
            uses_statement_journal: self.uses_statement_journal,
            max_arguments: self.max_arguments,
            explain: self.explain,
        })
    }
}

pub struct ReadyStatement {
    pub vm: VmState,
    pub columns: ResultColumns,
    pub metadata: StatementMetadata,
    pub reprepare_on_bind: ReprepareOnBind,
    pub uses_statement_journal: bool,
    pub max_arguments: u32,
    pub explain: Option<ExplainMode>,
}

impl ReadyStatement {
    /// Replace only compiled artifacts. SQL, prepare flags, bindings, and
    /// cumulative execution counters belong to the original statement.
    /// Dropping the obsolete frame also drops its SCHEMA result without
    /// publishing it as a second statement error.
    pub fn replace_program(&mut self, compiled: PreparedCode, host: &dyn VmHost) -> DbResult<()> {
        self.vm.replace_program(compiled.program, host)?;
        self.columns = compiled.columns;
        self.vm.set_variable_names(compiled.variable_names);
        // Enabling change counts is idempotent and changes only the compiled policy.
        let mut counted = compiled.metadata;
        counted.count_changes();
        self.metadata = StatementMetadata::new(self.metadata.prepare_flags());
        if counted == compiled.metadata {
            self.metadata.count_changes();
        }
        self.reprepare_on_bind = compiled.reprepare_on_bind;
        self.uses_statement_journal = compiled.uses_statement_journal;
        self.max_arguments = compiled.max_arguments;
        self.explain = compiled.explain;
        Ok(())
    }

    pub fn reprepare_count(&self) -> u32 {
        self.vm.reprepare_count()
    }

    pub fn reset(
        &mut self,
        host: &mut dyn VmHost,
        transfer: impl FnOnce(ResultCode, Option<&[u8]>, i32),
    ) -> DbResult<()> {
        let was_run = !self.vm.is_ready();
        let result = self.vm.reset(host);
        if was_run {
            transfer_error(result.as_ref().err(), transfer);
        }
        result
    }

    pub fn finalize(
        mut self,
        host: &mut dyn VmFinalizationHost,
        transfer: impl FnOnce(ResultCode, Option<&[u8]>, i32),
    ) -> DbResult<()> {
        let was_run = !self.vm.is_ready();
        let result = self.vm.finalize(host);
        if was_run {
            transfer_error(result.as_ref().err(), transfer);
        }
        result
    }
}

/// Do not mask an extended result or re-encode diagnostic bytes when moving
/// a statement diagnostic to the connection; the public API applies its mask.
pub fn transfer_error(
    error: Option<&DbError>,
    transfer: impl FnOnce(ResultCode, Option<&[u8]>, i32),
) -> ResultCode {
    let code = error.map_or(ResultCode::OK, |error| error.code);
    transfer(code, error.map(DbError::message_bytes), -1);
    code
}

impl<'parse, 'sql> VdbeBuilder<'parse, 'sql> {
    pub fn new(parse: &'parse mut Parse<'sql>, opcode_limit: usize) -> DbResult<Self> {
        let mut code = ProgramBuilder::with_opcode_limit(ProgramLayout::default(), opcode_limit);
        code.track_label_progress();
        code.emit_op2(Opcode::Init, 0, 1)?;
        Ok(Self {
            parse,
            code,
            columns: ResultColumns::default(),
            reprepare_on_bind: ReprepareOnBind::default(),
            label_resolution_limit: 0,
        })
    }

    pub fn parser(&mut self) -> &mut Parse<'sql> {
        self.parse
    }

    /// Emit and edit instructions. Use the draft's label methods to account
    /// for label work in the prepare progress handler.
    pub fn code(&mut self) -> &mut ProgramBuilder {
        &mut self.code
    }

    pub fn new_label(&mut self) -> DbResult<Label> {
        self.code.new_label()
    }

    pub fn resolve_label(&mut self, label: Label, host: &mut dyn DiagnosticHost) -> DbResult<()> {
        self.code.resolve_parser_label(label)?;
        let issued_labels = self.code.label_count();
        if issued_labels > self.label_resolution_limit {
            // SQLite checks at each crossed hundred-label milestone, with
            // 25 labels of headroom. This schedule is independent of Vec growth.
            let limit = issued_labels.saturating_add(25);
            let check = limit / 100 > self.label_resolution_limit / 100;
            self.label_resolution_limit = limit;
            if check {
                host.progress_check(self.parse)?;
            }
        }
        Ok(())
    }

    pub fn reprepare_on_bind(&mut self) -> &mut ReprepareOnBind {
        &mut self.reprepare_on_bind
    }

    pub fn set_sql(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<()> {
        if self.code.metadata.sql.is_some() {
            return Err(invalid("SQL has already been saved"));
        }
        let flags = u8::try_from(flags.0).map_err(|_| invalid("prepare flags exceed one byte"))?;
        self.code.metadata.sql = Some(Arc::from(copy_bytes(sql)?));
        self.parse.prep_flags = flags;
        if flags & PREPARE_SAVESQL == 0 {
            self.reprepare_on_bind = ReprepareOnBind::default();
        }
        Ok(())
    }

    pub fn set_num_columns(&mut self, count: u16) -> DbResult<()> {
        let mut columns = Vec::new();
        columns.try_reserve_exact(usize::from(count))?;
        columns.resize_with(usize::from(count), Default::default);
        self.columns = ResultColumns(columns);
        self.code.layout.result_columns = u32::from(count);
        Ok(())
    }

    pub fn result_columns(&mut self) -> &mut ResultColumns {
        &mut self.columns
    }

    pub fn add_function_call(
        &mut self,
        function: Arc<FuncDef>,
        argc: u32,
        constant_mask: u32,
        first: Option<Register>,
        destination: Register,
        context: NameFlags,
    ) -> DbResult<Pc> {
        let pc = self.code.emit_scalar_call(
            function,
            argc,
            constant_mask,
            first,
            destination,
            context,
        )?;
        self.parse.may_abort = true;
        Ok(pc)
    }

    pub fn add_parse_schema(
        &mut self,
        db: DbId,
        filter: Option<Arc<[u8]>>,
        flags: u16,
        attached: impl IntoIterator<Item = (DbId, bool)>,
    ) -> DbResult<Pc> {
        let pc = self.code.emit_parse_schema(db, filter, flags, attached)?;
        self.parse.may_abort = true;
        Ok(pc)
    }

    pub fn end_coroutine(&mut self, yield_register: Register) -> DbResult<Pc> {
        let pc = self.code.emit_op1(
            Opcode::EndCoroutine,
            Operand::Register(yield_register).as_i32()?,
        )?;
        self.parse.temporary_registers.fill(None);
        self.parse.temporary_range = None;
        Ok(pc)
    }

    pub fn explain(
        &mut self,
        push: bool,
        scan_status: bool,
        detail: Arc<[u8]>,
    ) -> DbResult<Option<Pc>> {
        if self.parse.tail.explain != 2 && !scan_status {
            return Ok(None);
        }
        if scan_status {
            self.code.metadata.scan_status.try_reserve(1)?;
        }
        let at = self.code.next_pc();
        let parent = self.parse.tail.explain_pc.unwrap_or(Pc(0));
        self.code.emit_op4(
            Opcode::Explain,
            Operand::Address(at).as_i32()?,
            Operand::Address(parent).as_i32()?,
            0,
            P4::Bytes(detail),
        )?;
        if push {
            self.parse.tail.explain_pc = Some(at);
        }
        if scan_status {
            self.code.metadata.scan_status.push(ScanStatus {
                explain: at,
                loop_counter: None,
                visit_counter: None,
                cycle_ranges: [None, None, None],
                select_id: 0,
                estimate: 0,
                name: Arc::from(&b""[..]),
            });
        }
        Ok(Some(at))
    }

    pub fn explain_parent(&mut self) -> DbResult<Option<Pc>> {
        let Some(pc) = self.parse.tail.explain_pc else {
            return Ok(None);
        };
        let op = self.code.instruction_mut(pc)?;
        if op.opcode != Opcode::Explain {
            return Err(invalid("EXPLAIN stack points to another opcode"));
        }
        let parent = op.p2.as_address()?;
        Ok((parent != Pc(0)).then_some(parent))
    }

    pub fn explain_pop(&mut self) -> DbResult<()> {
        self.parse.tail.explain_pc = self.explain_parent()?;
        Ok(())
    }

    /// Transfer the trigger code and its abort effect to the enclosing draft.
    pub fn take_subprogram(
        self,
        parent: &mut VdbeBuilder<'_, '_>,
        max_arguments: &mut u32,
    ) -> DbResult<Program> {
        if !self.code.metadata.databases.is_empty() {
            return Err(invalid("detached opcode array uses attached B-trees"));
        }
        let (program, argc) = finish_code(self.code, self.parse, true)?;
        parent.parse.may_abort |= self.parse.may_abort;
        *max_arguments = (*max_arguments).max(argc);
        Ok(program)
    }

    pub fn make_ready(
        self,
        host: &dyn VmHost,
        keep_statement_journal: bool,
        trigger_query_plan: bool,
    ) -> DbResult<ReadyStatement> {
        self.prepare_code(keep_statement_journal, trigger_query_plan)?
            .into_ready(host)
    }

    pub fn prepare_code(
        self,
        keep_statement_journal: bool,
        trigger_query_plan: bool,
    ) -> DbResult<PreparedCode> {
        let Self {
            parse,
            code,
            columns,
            mut reprepare_on_bind,
            ..
        } = self;
        let explain = match parse.tail.explain {
            0 => None,
            1 => Some(ExplainMode::Bytecode),
            2 => Some(ExplainMode::QueryPlan {
                include_triggers: trigger_query_plan,
            }),
            _ => return Err(invalid("invalid EXPLAIN mode")),
        };
        let (program, max_arguments) = finish_code(code, parse, false)?;
        if parse.prep_flags & PREPARE_SAVESQL == 0 {
            reprepare_on_bind = ReprepareOnBind::default();
        }
        Ok(PreparedCode {
            program: Arc::new(program),
            columns,
            variable_names: std::mem::take(&mut parse.tail.variable_names),
            metadata: StatementMetadata::new(PrepareFlags(u32::from(parse.prep_flags))),
            reprepare_on_bind,
            uses_statement_journal: parse.multi_write
                && (parse.may_abort || keep_statement_journal),
            max_arguments,
            explain,
        })
    }
}

fn finish_code(
    mut code: ProgramBuilder,
    parse: &Parse<'_>,
    subprogram: bool,
) -> DbResult<(Program, u32)> {
    if let Some(error) = &parse.error {
        return Err(error.clone());
    }
    code.layout.registers = code.layout.registers.max(parse.registers);
    code.layout.cursors = code.layout.cursors.max(parse.cursors);
    code.layout.parameters = code
        .layout
        .parameters
        .max(u32::try_from(parse.tail.variables).map_err(|_| invalid("negative parameter count"))?);
    let mut max_arguments =
        u32::try_from(parse.max_args).map_err(|_| invalid("negative virtual-table arity"))?;
    let program = if subprogram {
        code.finish_subprogram()?
    } else {
        code.finish()?
    };
    for (pc, op) in program.instructions().iter().enumerate() {
        let argc = match op.opcode {
            Opcode::VUpdate => op.p2.as_i32()?,
            Opcode::VFilter => {
                let prior = pc
                    .checked_sub(1)
                    .and_then(|pc| program.instructions().get(pc))
                    .filter(|prior| prior.opcode == Opcode::Integer)
                    .ok_or_else(|| invalid("VFilter lacks an argument count instruction"))?;
                if prior.p2.as_register()?.0 != op.p3.as_register()?.0 + 1 {
                    return Err(invalid("VFilter argument count is in the wrong register"));
                }
                prior.p1.as_i32()?
            }
            _ => continue,
        };
        let argc = u32::try_from(argc).map_err(|_| invalid("negative virtual-table arity"))?;
        if op.opcode == Opcode::VFilter
            && u64::from(op.p3.as_register()?.0) + 1 + u64::from(argc)
                > u64::from(program.layout().registers)
        {
            return Err(invalid("VFilter arguments exceed the program layout"));
        }
        max_arguments = max_arguments.max(argc);
    }
    Ok((program, max_arguments))
}

/// SQLite counts active readers and writers independently of active scalar VMs.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ActiveStatements {
    pub active: usize,
    pub readers: usize,
    pub writers: usize,
    pub schemas_in_use: DbMask,
}

impl ActiveStatements {
    pub fn of<'a>(
        statements: impl IntoIterator<Item = (StatementId, &'a VmState)>,
        excluding: Option<StatementId>,
    ) -> Self {
        let mut result = Self::default();
        for (id, vm) in statements {
            if !vm.is_active() {
                continue;
            }
            let program = vm.program();
            result.active += 1;
            result.readers += usize::from(program.is_reader());
            result.writers += usize::from(!program.read_only());
            if Some(id) != excluding {
                result.schemas_in_use.union(program.metadata().databases);
            }
        }
        result
    }
}

pub const CONSTRAINT_FOREIGNKEY: ResultCode = ResultCode(ResultCode::CONSTRAINT.0 | (3 << 8));
const CONSTRAINT_COMMITHOOK: ResultCode = ResultCode(ResultCode::CONSTRAINT.0 | (2 << 8));
const FOREIGN_KEY_MESSAGE: &str = "FOREIGN KEY constraint failed";

pub fn check_fk_immediate(violations: i64) -> DbResult<()> {
    if violations == 0 {
        Ok(())
    } else {
        Err(DbError::new(CONSTRAINT_FOREIGNKEY, FOREIGN_KEY_MESSAGE))
    }
}

pub fn check_fk_deferred((deferred, deferred_immediate): (i64, i64)) -> DbResult<()> {
    check_fk_immediate(i64::from(
        deferred.checked_add(deferred_immediate) != Some(0),
    ))
}

#[derive(Clone, Copy)]
pub struct CommitDatabase {
    pub transaction: BtreeTransaction,
    pub journal_mode: JournalMode,
    pub synchronous: bool,
    pub in_memory: bool,
}

impl CommitDatabase {
    fn requires_super_journal(self) -> bool {
        self.synchronous
            && !self.in_memory
            && matches!(
                self.journal_mode,
                JournalMode::Delete | JournalMode::Persist | JournalMode::Truncate
            )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SuperJournalCollision {
    Retry,
    Remove,
}

/// The host opens the file in exclusive-create mode through its active VFS.
pub trait SuperJournalFile {
    fn write(&mut self, offset: u64, data: &[u8]) -> DbResult<()>;
    fn is_sequential(&self) -> bool;
    fn sync_normal(&mut self) -> DbResult<()>;
    fn close(self) -> DbResult<()>;
}

/// These operations borrow only connection/storage state, not the executing
/// VM. Each storage call must run under the corresponding B-tree admission.
pub trait CommitServices {
    type Journal: SuperJournalFile;

    /// Import any xSync diagnostic, even if the callback returned successfully.
    fn virtual_sync(&mut self, statement_message: &mut Option<Cow<'static, [u8]>>) -> DbResult<()>;
    fn virtual_commit(&mut self);
    fn database(&self, db: DbId) -> Option<CommitDatabase>;
    fn exclusive_lock(&mut self, db: DbId) -> DbResult<()>;
    fn commit_hook_vetoed(&mut self) -> bool;
    fn phase_one(&mut self, db: DbId, super_journal: Option<&FileName>) -> DbResult<()>;
    fn phase_two(&mut self, db: DbId, cleanup: bool) -> DbResult<()>;
    fn main_filename(&self) -> Option<&FileName>;
    fn journal_filename(&self, db: DbId) -> Option<&FileName>;
    fn random_u32(&mut self) -> u32;
    /// Apply the same 8.3 filename policy as the VFS/pager for the main file.
    fn adjust_super_journal_suffix(&self, path: &mut Vec<u8>);
    fn super_journal_exists(&mut self, path: &FileName) -> DbResult<bool>;
    fn open_super_journal(&mut self, path: &FileName) -> DbResult<Self::Journal>;
    fn delete_super_journal(&mut self, path: &FileName, sync_directory: bool) -> DbResult<()>;
    fn report_super_journal_collision(&mut self, path: &FileName, action: SuperJournalCollision);
    fn report_cleanup_error(&mut self, error: &DbError);
}

fn database_ids() -> impl Iterator<Item = DbId> {
    (0..SQLITE_MAX_DB as u8).filter_map(DbId::new)
}

pub fn commit(host: &mut impl CommitServices) -> DbResult<()> {
    let mut statement_message = None;
    commit_with_statement_message(host, &mut statement_message).map_err(|error| {
        if let Some(message) = statement_message {
            DbError::from_bytes(error.code, message)
        } else {
            error
        }
    })
}

pub fn commit_with_statement_message(
    host: &mut impl CommitServices,
    statement_message: &mut Option<Cow<'static, [u8]>>,
) -> DbResult<()> {
    host.virtual_sync(statement_message)?;
    let mut write = false;
    let mut super_journal_count = 0;
    for db in database_ids() {
        if let Some(state) = host.database(db) {
            if state.transaction != BtreeTransaction::Write {
                continue;
            }
            write = true;
            if db != DbId::TEMP && state.requires_super_journal() {
                super_journal_count += 1;
            }
            host.exclusive_lock(db)?;
        }
    }
    if write && host.commit_hook_vetoed() {
        return Err(DbError::new(CONSTRAINT_COMMITHOOK, "constraint failed"));
    }
    if super_journal_count > 1
        && host
            .main_filename()
            .is_some_and(|file| !file.path.is_empty())
    {
        commit_with_super_journal(host)?;
    } else {
        if write {
            for db in database_ids() {
                if host
                    .database(db)
                    .is_some_and(|state| state.transaction == BtreeTransaction::Write)
                {
                    host.phase_one(db, None)?;
                }
            }
        }
        for db in database_ids() {
            if host
                .database(db)
                .is_some_and(|state| state.transaction != BtreeTransaction::None)
            {
                host.phase_two(db, false)?;
            }
        }
    }
    host.virtual_commit();
    Ok(())
}

fn super_journal_name(host: &mut impl CommitServices) -> DbResult<FileName> {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    let mut path = Vec::new();
    let mut attempt = 0;
    loop {
        let random = host.random_u32();
        let main = host
            .main_filename()
            .ok_or_else(|| invalid("main database has no filename"))?;
        path.clear();
        path.try_reserve_exact(main.path.len().checked_add(12).ok_or_else(|| {
            DbError::new(ResultCode::TOOBIG, "super-journal filename is too long")
        })?)?;
        path.extend_from_slice(&main.path);
        path.extend_from_slice(b"-mj");
        for shift in (8..=28).rev().step_by(4) {
            path.push(HEX[((random >> shift) & 15) as usize]);
        }
        path.push(b'9');
        path.push(HEX[((random >> 4) & 15) as usize]);
        path.push(HEX[(random & 15) as usize]);
        host.adjust_super_journal_suffix(&mut path);
        let candidate = FileName {
            path: std::mem::take(&mut path).into_boxed_slice(),
            parameters: Vec::new(),
        };
        if !host.super_journal_exists(&candidate)? {
            return Ok(candidate);
        }
        if attempt == 0 {
            host.report_super_journal_collision(&candidate, SuperJournalCollision::Retry);
        }
        if attempt == 100 {
            host.report_super_journal_collision(&candidate, SuperJournalCollision::Remove);
            if let Err(error) = host.delete_super_journal(&candidate, false) {
                host.report_cleanup_error(&error);
            }
            return Ok(candidate);
        }
        path = candidate.path.into_vec();
        attempt += 1;
    }
}

fn populate_super_journal(
    host: &impl CommitServices,
    file: &mut impl SuperJournalFile,
) -> DbResult<()> {
    let mut offset = 0_u64;
    let mut entry = Vec::new();
    for db in database_ids() {
        if !host
            .database(db)
            .is_some_and(|state| state.transaction == BtreeTransaction::Write)
        {
            continue;
        }
        let Some(journal) = host.journal_filename(db) else {
            continue;
        };
        if journal.path.is_empty() || journal.path.contains(&0) {
            return Err(invalid("invalid rollback journal filename"));
        }
        entry.clear();
        entry.try_reserve_exact(journal.path.len().checked_add(1).ok_or_else(|| {
            DbError::new(ResultCode::TOOBIG, "rollback journal filename is too long")
        })?)?;
        entry.extend_from_slice(&journal.path);
        entry.push(0);
        file.write(offset, &entry)?;
        offset = offset
            .checked_add(entry.len() as u64)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "super-journal offset overflows"))?;
    }
    if !file.is_sequential() {
        file.sync_normal()?;
    }
    Ok(())
}

fn commit_with_super_journal(host: &mut impl CommitServices) -> DbResult<()> {
    let name = super_journal_name(host)?;
    let mut file = host.open_super_journal(&name)?;
    if let Err(error) = populate_super_journal(host, &mut file) {
        report_cleanup(host, file.close());
        let deletion = host.delete_super_journal(&name, false);
        report_cleanup(host, deletion);
        return Err(error);
    }

    // Once phase one starts, a rollback journal may refer to this file.
    // Keep it on failure so recovery can still roll back the transaction.
    let phase_one: DbResult<()> = database_ids().try_for_each(|db| {
        if host.database(db).is_some() {
            host.phase_one(db, Some(&name))?;
        }
        Ok(())
    });
    report_cleanup(host, file.close());
    phase_one?;
    host.delete_super_journal(&name, true)?;
    for db in database_ids() {
        if host.database(db).is_some() {
            let cleanup = host.phase_two(db, true);
            report_cleanup(host, cleanup);
        }
    }
    Ok(())
}

fn report_cleanup(host: &mut impl CommitServices, result: DbResult<()>) {
    if let Err(error) = result {
        host.report_cleanup_error(&error);
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StatementClose {
    Rollback,
    Release,
}

#[derive(Clone, Copy)]
pub struct StatementJournal {
    pub token: NonZeroU32,
    pub saved_constraints: (i64, i64),
}

pub trait HaltServices: CommitServices {
    fn transaction_state(&mut self) -> &mut TransactionState;
    fn active_statements(&self) -> usize;
    fn virtual_in_sync(&self) -> bool;
    fn apply_savepoint(&mut self, db: DbId, op: SavepointOp, index: i32) -> DbResult<()>;
    fn virtual_savepoint(&mut self, op: SavepointOp, index: i32) -> DbResult<()>;
    fn rollback_all(&mut self, reason: ResultCode);
    fn clear_deferred_fk_mode(&mut self);
    fn commit_internal_changes(&mut self);
    fn system_error(&mut self, error: &DbError);
    /// The connection's standard SQLite error string, not a storage diagnostic.
    fn err_str(&self, code: ResultCode) -> &'static str;
    fn publish_changes(&mut self, changes: i64);
    fn statement_halted(&mut self, program: &Program);
    fn connection_unlocked(&mut self);
    fn reset_pending_schemas(&mut self);
}

pub fn close_statement(
    host: &mut impl HaltServices,
    journal: StatementJournal,
    action: StatementClose,
) -> DbResult<()> {
    let state = host.transaction_state();
    let named_count = state
        .savepoints
        .len()
        .checked_sub(usize::from(state.transaction_savepoint))
        .ok_or_else(|| invalid("invalid savepoint count"))?;
    if state.statements == 0
        || named_count + state.statements as usize != journal.token.get() as usize
    {
        return Err(invalid(
            "statement savepoint is not the innermost savepoint",
        ));
    }
    let index = i32::try_from(journal.token.get() - 1)
        .map_err(|_| invalid("statement savepoint index exceeds i32"))?;
    let rollback = action == StatementClose::Rollback;
    let mut result = Ok(());
    for db in database_ids() {
        if host.database(db).is_some() {
            let current = (|| {
                if rollback {
                    host.apply_savepoint(db, SavepointOp::Rollback, index)?;
                }
                host.apply_savepoint(db, SavepointOp::Release, index)
            })();
            result = result.and(current);
        }
    }
    host.transaction_state().statements -= 1;
    result = result.and_then(|()| {
        if rollback {
            host.virtual_savepoint(SavepointOp::Rollback, index)?;
        }
        host.virtual_savepoint(SavepointOp::Release, index)
    });
    if rollback {
        host.transaction_state().foreign_keys.set_counts(journal.saved_constraints);
    }
    result
}

pub fn close_statement_if_needed(
    host: &mut impl HaltServices,
    journal: Option<StatementJournal>,
    action: StatementClose,
) -> DbResult<()> {
    if let Some(journal) = journal {
        if host.transaction_state().statements != 0 {
            return close_statement(host, journal, action);
        }
    }
    Ok(())
}

const ABORT_ROLLBACK: ResultCode = ResultCode(ResultCode::ABORT.0 | (2 << 8));

fn rollback_and_close_savepoints(host: &mut impl HaltServices) {
    host.rollback_all(ABORT_ROLLBACK);
    let state = host.transaction_state();
    state.savepoints.clear();
    state.transaction_savepoint = false;
    state.statements = 0;
    state.autocommit = true;
}

fn commit_statement_error(
    host: &impl HaltServices,
    code: ResultCode,
    previous: Option<&DbError>,
    message: Option<Cow<'static, [u8]>>,
) -> DbError {
    if let Some(message) = message {
        DbError::from_bytes(code, message)
    } else if let Some(mut error) = previous.cloned() {
        error.code = code;
        error
    } else {
        DbError::new(code, host.err_str(code))
    }
}

/// The host calls this from `VmHost::finalize_statement`, after frame cleanup
/// and the VM-local immediate FK check. `journal` carries the deferred FK
/// snapshot from when `halt.statement_journal` was opened.
pub fn finalize_on_connection(
    host: &mut impl HaltServices,
    halt: HaltContext<'_>,
    metadata: StatementMetadata,
    uses_statement_journal: bool,
    journal: Option<StatementJournal>,
) -> Result<HaltOutcome, NonterminalError> {
    if journal.map(|journal| journal.token) != halt.statement_journal {
        return Ok(HaltOutcome::ReplaceError(invalid(
            "statement journal token differs from its connection snapshot",
        )));
    }
    let primary = halt
        .error
        .map_or(ResultCode::OK, |error| error.code.primary());
    let special = matches!(
        primary,
        ResultCode::NOMEM
            | ResultCode::IOERR
            | ResultCode::INTERRUPT
            | ResultCode::FULL
            | ResultCode::TOOBIG
    );
    let read_only = halt.program.read_only();
    let try_commit = halt.error.is_none() || (halt.action == ConflictAction::Fail && !special);
    let mut disposition = HaltOutcome::Complete;
    let mut statement_action = None;
    let mut rolled_back = false;
    if halt.program.is_reader() {
        if special && (!read_only || !matches!(primary, ResultCode::INTERRUPT | ResultCode::TOOBIG))
        {
            if uses_statement_journal
                && matches!(
                    primary,
                    ResultCode::NOMEM | ResultCode::FULL | ResultCode::TOOBIG
                )
            {
                statement_action = Some(StatementClose::Rollback);
            } else {
                rollback_and_close_savepoints(host);
                rolled_back = true;
            }
        }

        let in_sync = host.virtual_in_sync();
        let state = host.transaction_state();
        if !in_sync && state.autocommit && state.active_writers == u32::from(!read_only) {
            if try_commit {
                let mut message = None;
                let result = match check_fk_deferred(state.foreign_keys.counts()) {
                    Err(error) if read_only => {
                        return Err(NonterminalError {
                            error,
                            action: ConflictAction::Abort,
                        });
                    }
                    Err(error) => {
                        message = Some(Cow::Borrowed(FOREIGN_KEY_MESSAGE.as_bytes()));
                        Err(error)
                    }
                    Ok(()) if state.corrupt_readonly => {
                        state.corrupt_readonly = false;
                        Err(DbError::new(
                            ResultCode::CORRUPT,
                            "database disk image is malformed",
                        ))
                    }
                    Ok(()) => commit_with_statement_message(host, &mut message),
                };
                match result {
                    Ok(()) => {
                        if let Some(message) = message {
                            disposition = HaltOutcome::ReplaceMessage(message);
                        }
                        host.transaction_state().foreign_keys.set_counts((0, 0));
                        host.clear_deferred_fk_mode();
                        host.commit_internal_changes();
                    }
                    Err(error) if read_only && error.code == ResultCode::BUSY => {
                        let retry = if message.is_some() {
                            HaltOutcome::RetryWithMessage
                        } else {
                            HaltOutcome::Retry
                        };
                        return Ok(retry(commit_statement_error(
                            host, error.code, halt.error, message,
                        )));
                    }
                    Err(error) => {
                        host.system_error(&error);
                        disposition = HaltOutcome::ReplaceError(commit_statement_error(
                            host, error.code, halt.error, message,
                        ));
                        host.rollback_all(ResultCode::OK);
                        rolled_back = true;
                    }
                }
            } else {
                if !halt
                    .error
                    .is_some_and(|error| error.code == ResultCode::SCHEMA)
                    || host.active_statements() <= 1
                {
                    host.rollback_all(ResultCode::OK);
                }
                rolled_back = true;
            }
            host.transaction_state().statements = 0;
        } else if statement_action.is_none() {
            if halt.error.is_none() || halt.action == ConflictAction::Fail {
                statement_action = Some(StatementClose::Release);
            } else if halt.action == ConflictAction::Abort {
                statement_action = Some(StatementClose::Rollback);
            } else {
                rollback_and_close_savepoints(host);
                rolled_back = true;
            }
        }

        if let Some(action) = statement_action {
            if let Err(error) = close_statement_if_needed(host, journal, action) {
                disposition = if matches!(primary, ResultCode::OK | ResultCode::CONSTRAINT) {
                    HaltOutcome::ReplaceError(DbError::new(error.code, host.err_str(error.code)))
                } else {
                    HaltOutcome::CleanupError(error)
                };
                rollback_and_close_savepoints(host);
                rolled_back = true;
            }
            rolled_back |= action == StatementClose::Rollback;
        }
        if let Some(changes) = metadata.changes_to_publish(&halt, rolled_back) {
            host.publish_changes(changes);
        }
    }
    host.statement_halted(halt.program);
    if host.transaction_state().autocommit {
        host.connection_unlocked();
    }
    if host.active_statements() == 0 {
        host.reset_pending_schemas();
    }
    Ok(disposition)
}

#[cfg(test)]
mod tests {
    use std::{cell::RefCell, rc::Rc};

    use core::sqliteint::{Encoding, Expr, FunctionImplementation, InterruptFlag, Savepoint};

    use crate::vdbe::{Step, TriggerCounters};

    use super::*;

    #[test]
    fn tail_jump_is_reclaimed_but_earlier_targets_and_noop_slots_stay_addressable() {
        let mut builder = ProgramBuilder::with_opcode_limit(ProgramLayout::default(), 4);
        let label = builder.new_label().unwrap();
        let goto = builder.emit_goto(Operand::Label(label)).unwrap();
        let bytes: Arc<[u8]> = Arc::from(&b"unused"[..]);
        let erased = builder
            .emit_op4(Opcode::Noop, 0, 0, 0, P4::Bytes(bytes.clone()))
            .unwrap();
        builder.change_to_noop(erased).unwrap();
        assert_eq!(Arc::strong_count(&bytes), 1);

        let tail = builder.emit_op0(Opcode::Once).unwrap();
        builder.jump_here_or_pop(tail).unwrap();
        builder.resolve_label(label).unwrap();
        assert_eq!(builder.next_pc(), tail);
        let marker = builder.run_only_once().unwrap();
        builder.make_reusable(marker).unwrap();
        builder.emit_op0(Opcode::Halt).unwrap();
        let program = builder.finish().unwrap();
        assert_eq!(program.instructions().len(), 4);
        assert_eq!(
            program.instruction(goto).unwrap().p2,
            Operand::Address(tail)
        );
        assert_eq!(program.instruction(marker).unwrap().opcode, Opcode::Noop);
    }

    #[test]
    fn multi_load_uses_consecutive_registers_and_honors_suppression() {
        let mut builder = ProgramBuilder::new(ProgramLayout {
            registers: 3,
            result_columns: 3,
            ..Default::default()
        });
        let literals = [
            LoadLiteral::String(Some(b"\xff\0ignored")),
            LoadLiteral::String(None),
            LoadLiteral::Integer(i32::MIN),
        ];
        builder
            .emit_multi_load(Register(1), &literals, true)
            .unwrap();
        builder
            .emit_multi_load(Register(1), &literals[..1], false)
            .unwrap();
        let program = builder.finish().unwrap();
        let [string, null, integer, row, next_string] = program.instructions() else {
            panic!("unexpected literal program");
        };
        assert!(matches!(&string.p4, P4::Bytes(bytes) if bytes.as_ref() == b"\xff"));
        assert_eq!((null.opcode, null.p2), (Opcode::Null, Operand::Int(2)));
        assert_eq!(
            (integer.p1, integer.p2),
            (Operand::Int(i32::MIN), Operand::Int(3))
        );
        assert_eq!((row.opcode, row.p2), (Opcode::ResultRow, Operand::Int(3)));
        assert_eq!(next_string.opcode, Opcode::String8);
    }

    #[test]
    fn label_heavy_prepare_observes_progress_cancellation_and_interrupts() {
        for interrupted in [false, true] {
            let mut host = Host::default();
            let mut parse = Parse::default();
            let mut draft = VdbeBuilder::new(&mut parse, 256).unwrap();
            for _ in 0..16 {
                let label = draft.new_label().unwrap();
                draft.code().emit_goto(Operand::Label(label)).unwrap();
                draft.resolve_label(label, &mut host).unwrap();
            }

            assert_eq!(host.prepare_progress_calls, 0);

            let target = draft.new_label().unwrap();
            draft.code().emit_goto(Operand::Label(target)).unwrap();
            for _ in 0..200 {
                draft.new_label().unwrap();
            }
            host.cancel_prepare = true;
            host.interrupts.store(interrupted);
            assert_eq!(
                draft.resolve_label(target, &mut host).unwrap_err().code,
                ResultCode::INTERRUPT
            );
            assert_eq!(host.prepare_progress_calls, usize::from(!interrupted));
            assert!(matches!(draft.prepare_code(false, false), Err(error)
                if error.code == ResultCode::INTERRUPT));
        }
    }

    #[test]
    fn labels_issued_through_code_still_require_the_first_progress_check() {
        let mut host = Host {
            cancel_prepare: true,
            ..Host::default()
        };
        let mut parse = Parse::default();
        let mut draft = VdbeBuilder::new(&mut parse, 16).unwrap();
        let label = draft.code().new_label().unwrap();
        draft.code().emit_goto(Operand::Label(label)).unwrap();
        for _ in 1..75 {
            draft.code().new_label().unwrap();
        }
        assert!(draft.code().resolve_label(label).is_err());
        assert_eq!(
            draft.resolve_label(label, &mut host).unwrap_err().code,
            ResultCode::INTERRUPT
        );
        assert_eq!(host.prepare_progress_calls, 1);
        assert!(
            matches!(draft.prepare_code(false, false), Err(error) if error.code == ResultCode::INTERRUPT)
        );
    }

    #[test]
    fn prepare_clears_dependencies_recorded_after_legacy_sql() {
        use crate::vdbeaux::part_02::BindReprepare;
        for (flags, policy) in [
            (0, BindReprepare::None),
            (PREPARE_SAVESQL, BindReprepare::SmallInteger),
        ] {
            let mut parse = Parse::default();
            let mut draft = VdbeBuilder::new(&mut parse, 4).unwrap();
            draft
                .set_sql(b"SELECT ?", PrepareFlags(u32::from(flags)))
                .unwrap();
            draft.code().layout.parameters = 1;
            draft.reprepare_on_bind().register(1, true).unwrap();
            draft.code().emit_op0(Opcode::Halt).unwrap();
            let prepared = draft.prepare_code(false, false).unwrap();
            assert_eq!(prepared.reprepare_on_bind.policy(1).unwrap(), policy);
        }
    }

    #[test]
    fn trigger_abort_risk_requires_the_root_multi_write_statement_journal() {
        for can_abort in [false, true] {
            let mut root_parse = Parse {
                registers: 1,
                multi_write: true,
                ..Parse::default()
            };
            let mut trigger_parse = Parse {
                registers: 1,
                ..Parse::default()
            };
            let mut root = VdbeBuilder::new(&mut root_parse, 8).unwrap();
            let mut trigger = VdbeBuilder::new(&mut trigger_parse, 4).unwrap();
            if can_abort {
                let function = Arc::new(FuncDef {
                    implementation: FunctionImplementation::Scalar(Arc::new(|ctx, _| {
                        ctx.set_error(DbError::new(ResultCode::ERROR, "trigger function failed"));
                    })),
                    ..FuncDef::disabled(Arc::from(&b"trigger_fn"[..]), 0, Encoding::Utf8)
                });
                trigger
                    .add_function_call(function, 0, 0, None, Register(1), NameFlags::default())
                    .unwrap();
            }
            trigger.code().emit_op0(Opcode::Halt).unwrap();
            let mut max_arguments = 0;
            let program = trigger
                .take_subprogram(&mut root, &mut max_arguments)
                .unwrap();
            let id = root
                .code()
                .link_subprogram(SubProgram {
                    program: Arc::new(program),
                    trigger: None,
                })
                .unwrap();
            root.code()
                .emit_op4(Opcode::Program, 0, 2, 1, P4::SubProgram(id))
                .unwrap();
            root.code().emit_op0(Opcode::Halt).unwrap();
            let code = root.prepare_code(false, false).unwrap();
            assert_eq!(code.uses_statement_journal, can_abort);
        }
    }

    #[test]
    fn make_ready_packages_explain_parents_columns_and_virtual_argument_count() {
        let mut parse = Parse {
            registers: 8,
            cursors: 1,
            multi_write: true,
            may_abort: true,
            ..Default::default()
        };
        parse.tail.explain = 2;
        parse.tail.variables = 1;
        let mut draft = VdbeBuilder::new(&mut parse, 20).unwrap();
        draft.set_num_columns(4).unwrap();
        draft
            .result_columns()
            .set_name(3, ColumnNameSlot::Name, Some(b"detail\0unused"))
            .unwrap();
        let root = draft
            .explain(true, true, Arc::from(&b"root"[..]))
            .unwrap()
            .unwrap();
        let child = draft
            .explain(true, true, Arc::from(&b"child"[..]))
            .unwrap()
            .unwrap();
        assert_eq!(draft.explain_parent().unwrap(), Some(root));
        draft.explain_pop().unwrap();
        assert_eq!(draft.parser().tail.explain_pc, Some(root));
        draft.explain_pop().unwrap();
        assert_eq!(draft.parser().tail.explain_pc, None);
        draft.code().emit_op2(Opcode::Integer, 3, 3).unwrap();
        let done = draft.new_label().unwrap();
        let vfilter = draft.code().emit_op3(Opcode::VFilter, 0, 0, 2).unwrap();
        draft
            .code()
            .change_p2(vfilter, Operand::Label(done))
            .unwrap();
        let mut host = Host::default();
        draft.resolve_label(done, &mut host).unwrap();
        draft.code().emit_op0(Opcode::Halt).unwrap();
        let ready = draft.make_ready(&host, false, true).unwrap();
        assert_eq!(ready.max_arguments, 3);
        assert!(ready.uses_statement_journal);
        assert_eq!(ready.vm.bindings().len(), 1);
        assert_eq!(ready.vm.program().metadata().scan_status[1].explain, child);
        assert_eq!(
            ready.columns.name(3, ColumnNameSlot::Name),
            Some(&b"detail"[..])
        );
        assert_eq!(
            ready.explain,
            Some(ExplainMode::QueryPlan {
                include_triggers: true
            })
        );
    }

    #[test]
    fn reset_copies_diagnostic_only_for_a_statement_that_ran() {
        let mut parse = Parse::default();
        let mut draft = VdbeBuilder::new(&mut parse, 4).unwrap();
        draft
            .code()
            .emit_op4(
                Opcode::Halt,
                ResultCode::CONSTRAINT.0,
                ConflictAction::Abort as i32,
                0,
                P4::Bytes(Arc::from(&b"\xff constraint"[..])),
            )
            .unwrap();
        let mut host = Host::default();
        let mut ready = draft.make_ready(&host, false, false).unwrap();
        ready
            .reset(&mut host, |_, _, _| panic!("never stepped"))
            .unwrap();
        let Err(step) = ready.vm.step(&mut host) else {
            panic!("expected constraint failure");
        };
        assert_eq!(
            ready
                .reset(&mut host, |code, text, offset| {
                    assert_eq!(
                        (code, text, offset),
                        (step.code, Some(step.message_bytes()), -1)
                    );
                    assert!(text.unwrap().contains(&0xff));
                })
                .unwrap_err(),
            step
        );
    }

    const AUX: DbId = DbId::new(2).unwrap();
    const IOERR_WRITE: ResultCode = ResultCode(ResultCode::IOERR.0 | (3 << 8));
    const IOERR_DIR_FSYNC: ResultCode = ResultCode(ResultCode::IOERR.0 | (5 << 8));
    const IOERR_DELETE: ResultCode = ResultCode(ResultCode::IOERR.0 | (10 << 8));

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Event {
        SyncVirtual,
        Lock(DbId),
        Hook,
        Open(Vec<u8>),
        Write(u64, Vec<u8>),
        Sync,
        Close,
        One(DbId, bool),
        Delete(bool),
        Two(DbId, bool),
        CommitVirtual,
        CleanupError(ResultCode),
        Savepoint(DbId, SavepointOp, i32),
        VirtualSavepoint(SavepointOp, i32),
        Rollback(ResultCode),
        ClearDeferredFkMode,
        CommitInternalChanges,
        Publish(i64),
        Halt,
    }

    struct Journal {
        events: Rc<RefCell<Vec<Event>>>,
        write_fails: bool,
    }

    impl SuperJournalFile for Journal {
        fn write(&mut self, offset: u64, data: &[u8]) -> DbResult<()> {
            self.events
                .borrow_mut()
                .push(Event::Write(offset, data.to_vec()));
            if self.write_fails {
                return Err(DbError::new(IOERR_WRITE, "super-journal write failed"));
            }
            Ok(())
        }

        fn is_sequential(&self) -> bool {
            false
        }

        fn sync_normal(&mut self) -> DbResult<()> {
            self.events.borrow_mut().push(Event::Sync);
            Ok(())
        }

        fn close(self) -> DbResult<()> {
            self.events.borrow_mut().push(Event::Close);
            Ok(())
        }
    }

    #[derive(Default)]
    struct Host {
        events: Rc<RefCell<Vec<Event>>>,
        interrupts: InterruptFlag,
        state: TransactionState,
        files: Vec<(DbId, FileName)>,
        main: Option<FileName>,
        active: usize,
        veto: bool,
        write_fails: bool,
        phase_one_fails: bool,
        synced_delete_fails: bool,
        phase_two_cleanup_fails: bool,
        savepoint_fails: bool,
        lock_busy: bool,
        lock_extended_busy: bool,
        vtab_sync_message: Option<Cow<'static, [u8]>>,
        defer_foreign_keys: bool,
        cancel_prepare: bool,
        prepare_progress_calls: usize,
    }

    impl DiagnosticHost for Host {
        fn progress_check(&mut self, parse: &mut Parse<'_>) -> DbResult<()> {
            core::util::progress_check(
                parse,
                &self.interrupts,
                Some((1, &mut || {
                    self.prepare_progress_calls += 1;
                    self.cancel_prepare
                })),
            )
        }

        fn report_error(&mut self, _: ResultCode, _: u32, _: &str) -> ResultCode {
            unreachable!()
        }
        fn corrupt_error(&mut self, _: u32) -> ResultCode {
            unreachable!()
        }
        fn misuse_error(&mut self, _: u32) -> ResultCode {
            unreachable!()
        }
        fn cantopen_error(&mut self, _: u32) -> ResultCode {
            unreachable!()
        }
        fn error_msg(&mut self, _: &mut Parse<'_>, _: DbError) {
            unreachable!()
        }
        fn error_to_parser(&mut self, _: &mut Parse<'_>, _: ResultCode) -> ResultCode {
            unreachable!()
        }
        fn err_str(&self, code: ResultCode) -> &'static str {
            HaltServices::err_str(self, code)
        }
        fn error(&mut self, _: ResultCode) {
            unreachable!()
        }
        fn error_clear(&mut self) {
            unreachable!()
        }
        fn error_with_msg(&mut self, _: DbError) {
            unreachable!()
        }
        fn system_error(&mut self, _: ResultCode) {
            unreachable!()
        }
        fn record_error_byte_offset(&mut self, _: Option<usize>) {
            unreachable!()
        }
        fn record_error_offset_of_expr(&mut self, _: &Expr) {
            unreachable!()
        }
        fn api_exit(&mut self, _: ResultCode) -> ResultCode {
            unreachable!()
        }
    }

    impl Host {
        fn record(&self, event: Event) {
            self.events.borrow_mut().push(event);
        }

        fn two_writes() -> Self {
            let file = |path: &[u8]| FileName {
                path: Box::from(path),
                parameters: Vec::new(),
            };
            Self {
                main: Some(file(b"main")),
                files: vec![
                    (DbId::MAIN, file(b"main-journal")),
                    (AUX, file(b"aux-journal")),
                ],
                ..Self::default()
            }
        }
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupts
        }

        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }

        fn publish_trigger_changes(&mut self, _: i64) {}

        fn restore_trigger_counters(&mut self, _: TriggerCounters) {}

        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }
    }

    impl CommitServices for Host {
        type Journal = Journal;

        fn virtual_sync(
            &mut self,
            statement_message: &mut Option<Cow<'static, [u8]>>,
        ) -> DbResult<()> {
            self.record(Event::SyncVirtual);
            if let Some(message) = self.vtab_sync_message.take() {
                *statement_message = Some(message);
            }
            Ok(())
        }

        fn virtual_commit(&mut self) {
            self.record(Event::CommitVirtual);
        }

        fn database(&self, db: DbId) -> Option<CommitDatabase> {
            self.journal_filename(db).map(|_| CommitDatabase {
                transaction: BtreeTransaction::Write,
                journal_mode: JournalMode::Delete,
                synchronous: true,
                in_memory: false,
            })
        }

        fn exclusive_lock(&mut self, db: DbId) -> DbResult<()> {
            self.record(Event::Lock(db));
            if self.lock_busy {
                return Err(DbError::new(ResultCode::BUSY, "database is locked"));
            }
            if self.lock_extended_busy {
                return Err(DbError::new(
                    ResultCode(ResultCode::BUSY.0 | 2 << 8),
                    "database is locked",
                ));
            }
            Ok(())
        }

        fn commit_hook_vetoed(&mut self) -> bool {
            self.record(Event::Hook);
            self.veto
        }

        fn phase_one(&mut self, db: DbId, journal: Option<&FileName>) -> DbResult<()> {
            self.record(Event::One(db, journal.is_some()));
            if self.phase_one_fails {
                return Err(DbError::new(IOERR_WRITE, "phase one failed"));
            }
            Ok(())
        }

        fn phase_two(&mut self, db: DbId, cleanup: bool) -> DbResult<()> {
            self.record(Event::Two(db, cleanup));
            if self.phase_two_cleanup_fails && cleanup && db == DbId::MAIN {
                return Err(DbError::new(
                    IOERR_DELETE,
                    "rollback journal deletion failed",
                ));
            }
            Ok(())
        }

        fn main_filename(&self) -> Option<&FileName> {
            self.main.as_ref()
        }

        fn journal_filename(&self, db: DbId) -> Option<&FileName> {
            self.files
                .iter()
                .find(|(id, _)| *id == db)
                .map(|(_, name)| name)
        }

        fn random_u32(&mut self) -> u32 {
            0x01ab_fec0
        }

        fn adjust_super_journal_suffix(&self, _: &mut Vec<u8>) {}

        fn super_journal_exists(&mut self, _: &FileName) -> DbResult<bool> {
            Ok(false)
        }

        fn open_super_journal(&mut self, path: &FileName) -> DbResult<Journal> {
            self.record(Event::Open(path.path.to_vec()));
            Ok(Journal {
                events: self.events.clone(),
                write_fails: self.write_fails,
            })
        }

        fn delete_super_journal(&mut self, _: &FileName, sync_directory: bool) -> DbResult<()> {
            self.record(Event::Delete(sync_directory));
            if self.synced_delete_fails && sync_directory {
                return Err(DbError::new(IOERR_DIR_FSYNC, "directory sync failed"));
            }
            Ok(())
        }

        fn report_super_journal_collision(&mut self, _: &FileName, _: SuperJournalCollision) {
            panic!("unexpected filename collision");
        }

        fn report_cleanup_error(&mut self, error: &DbError) {
            self.record(Event::CleanupError(error.code));
        }
    }

    impl HaltServices for Host {
        fn transaction_state(&mut self) -> &mut TransactionState {
            &mut self.state
        }

        fn active_statements(&self) -> usize {
            self.active
        }

        fn virtual_in_sync(&self) -> bool {
            false
        }

        fn apply_savepoint(&mut self, db: DbId, op: SavepointOp, index: i32) -> DbResult<()> {
            self.record(Event::Savepoint(db, op, index));
            if self.savepoint_fails && db == DbId::MAIN {
                return Err(DbError::new(IOERR_WRITE, "savepoint failed"));
            }
            Ok(())
        }

        fn virtual_savepoint(&mut self, op: SavepointOp, index: i32) -> DbResult<()> {
            self.record(Event::VirtualSavepoint(op, index));
            Ok(())
        }

        fn rollback_all(&mut self, reason: ResultCode) {
            self.record(Event::Rollback(reason));
            self.state.foreign_keys.set_counts((0, 0));
            self.defer_foreign_keys = false;
        }

        fn clear_deferred_fk_mode(&mut self) {
            self.record(Event::ClearDeferredFkMode);
            self.defer_foreign_keys = false;
        }

        fn commit_internal_changes(&mut self) {
            assert!(!self.defer_foreign_keys);
            self.record(Event::CommitInternalChanges);
        }

        fn system_error(&mut self, _: &DbError) {}

        fn err_str(&self, code: ResultCode) -> &'static str {
            match code.primary() {
                ResultCode::IOERR => "disk I/O error",
                ResultCode::BUSY => "database is locked",
                ResultCode::CONSTRAINT => "constraint failed",
                _ => panic!("unexpected result code: {code:?}"),
            }
        }

        fn publish_changes(&mut self, changes: i64) {
            self.record(Event::Publish(changes));
        }

        fn statement_halted(&mut self, _: &Program) {
            self.record(Event::Halt);
            self.active -= 1;
        }

        fn connection_unlocked(&mut self) {}

        fn reset_pending_schemas(&mut self) {}
    }

    #[test]
    fn super_journal_commits_at_synced_deletion_and_preserves_recovery_on_phase_one_failure() {
        use Event::*;
        let mut host = Host::two_writes();
        commit(&mut host).unwrap();
        assert_eq!(
            *host.events.borrow(),
            [
                SyncVirtual,
                Lock(DbId::MAIN),
                Lock(AUX),
                Hook,
                Open(b"main-mj01ABFE9C0".to_vec()),
                Write(0, b"main-journal\0".to_vec()),
                Write(13, b"aux-journal\0".to_vec()),
                Sync,
                One(DbId::MAIN, true),
                One(AUX, true),
                Close,
                Delete(true),
                Two(DbId::MAIN, true),
                Two(AUX, true),
                CommitVirtual,
            ]
        );
        for write_fails in [true, false] {
            host.events.borrow_mut().clear();
            host.write_fails = write_fails;
            host.phase_one_fails = !write_fails;
            assert_eq!(commit(&mut host).unwrap_err().code, IOERR_WRITE);
            let events = host.events.borrow();
            assert_eq!(events.contains(&Delete(false)), write_fails);
            assert!(!events.contains(&Delete(true)));
            assert!(!events.contains(&CommitVirtual));
        }
    }

    #[test]
    fn super_journal_delete_failure_blocks_commit_but_phase_two_errors_do_not() {
        use Event::*;
        let mut host = Host::two_writes();
        host.synced_delete_fails = true;
        assert_eq!(commit(&mut host).unwrap_err().code, IOERR_DIR_FSYNC);
        {
            let events = host.events.borrow();
            assert!(events.ends_with(&[Close, Delete(true)]));
            assert!(!events
                .iter()
                .any(|event| matches!(event, Two(..) | CommitVirtual)));
        }

        host.events.borrow_mut().clear();
        host.synced_delete_fails = false;
        host.phase_two_cleanup_fails = true;
        commit(&mut host).unwrap();
        assert!(host.events.borrow().ends_with(&[
            Delete(true),
            Two(DbId::MAIN, true),
            CleanupError(IOERR_DELETE),
            Two(AUX, true),
            CommitVirtual,
        ]));
    }

    #[test]
    fn commit_hook_veto_precedes_phase_one() {
        let mut host = Host::two_writes();
        host.veto = true;
        assert_eq!(commit(&mut host).unwrap_err().code, CONSTRAINT_COMMITHOOK);
        assert_eq!(
            *host.events.borrow(),
            [
                Event::SyncVirtual,
                Event::Lock(DbId::MAIN),
                Event::Lock(AUX),
                Event::Hook
            ]
        );
    }

    #[test]
    fn statement_rollback_keeps_first_error_and_restores_both_fk_counters() {
        use Event::*;
        let mut host = Host::two_writes();
        host.state.statements = 1;
        host.state.foreign_keys.set_counts((10, 20));
        host.savepoint_fails = true;
        let journal = StatementJournal {
            token: NonZeroU32::MIN,
            saved_constraints: (2, 3),
        };
        let error = close_statement(&mut host, journal, StatementClose::Rollback).unwrap_err();
        assert_eq!(error.code, IOERR_WRITE);
        assert_eq!(host.state.foreign_keys.counts(), (2, 3));
        assert_eq!(host.state.statements, 0);
        assert_eq!(
            *host.events.borrow(),
            [
                Savepoint(DbId::MAIN, SavepointOp::Rollback, 0),
                Savepoint(AUX, SavepointOp::Rollback, 0),
                Savepoint(AUX, SavepointOp::Release, 0),
            ]
        );
    }

    fn writer_program() -> Program {
        let mut builder = ProgramBuilder::new(ProgramLayout::default());
        builder.emit_op2(Opcode::Transaction, 0, 1).unwrap();
        builder.emit_op0(Opcode::Halt).unwrap();
        builder.finish().unwrap()
    }

    #[test]
    fn full_rollback_discards_a_statement_journal_even_with_another_writer() {
        let program = writer_program();
        let mut host = Host::two_writes();
        host.active = 2;
        host.state.active_writers = 2;
        host.state.autocommit = false;
        host.state.transaction_savepoint = true;
        host.state.savepoints.push(Savepoint {
            name: Box::from(&b"transaction"[..]),
            deferred_constraints: 0,
            deferred_immediate_constraints: 0,
        });
        host.state.statements = 1;
        host.state.foreign_keys.set_counts((4, 5));
        let error = DbError::new(IOERR_WRITE, "write failed");
        let journal = StatementJournal {
            token: NonZeroU32::MIN,
            saved_constraints: (2, 3),
        };
        let outcome = finalize_on_connection(
            &mut host,
            HaltContext {
                program: &program,
                error: Some(&error),
                action: ConflictAction::Abort,
                statement_journal: Some(journal.token),
                changes: 7,
            },
            StatementMetadata::default(),
            true,
            Some(journal),
        );
        assert!(matches!(outcome, Ok(HaltOutcome::Complete)));
        assert!(host.state.autocommit);
        assert!(host.state.savepoints.is_empty());
        assert!(!host.state.transaction_savepoint);
        assert_eq!(host.state.statements, 0);
        assert_eq!(host.state.foreign_keys.counts(), (0, 0));
        assert_eq!(
            *host.events.borrow(),
            [Event::Rollback(ABORT_ROLLBACK), Event::Halt]
        );
    }

    #[test]
    fn completed_autocommit_clears_fk_deferral_before_committing_schema_changes() {
        let program = writer_program();
        let mut host = Host::two_writes();
        host.active = 1;
        host.state.active_writers = 1;
        host.state.foreign_keys.set_counts((2, -2));
        host.defer_foreign_keys = true;
        let outcome = finalize_on_connection(
            &mut host,
            HaltContext {
                program: &program,
                error: None,
                action: ConflictAction::None,
                statement_journal: None,
                changes: 1,
            },
            StatementMetadata::default(),
            false,
            None,
        );
        assert!(matches!(outcome, Ok(HaltOutcome::Complete)));
        assert_eq!(host.state.foreign_keys.counts(), (0, 0));
        assert!(!host.defer_foreign_keys);
        assert!(host.events.borrow().ends_with(&[
            Event::CommitVirtual,
            Event::ClearDeferredFkMode,
            Event::CommitInternalChanges,
            Event::Halt,
        ]));
    }

    #[test]
    fn successful_commit_of_fail_updates_only_an_imported_diagnostic() {
        let program = writer_program();
        let constraint = DbError::from_bytes(ResultCode(2067), &b"UNIQUE: \xff"[..]);
        for callback in [None, Some(&b"xSync diagnostic: \xfe"[..])] {
            let mut host = Host::two_writes();
            host.active = 1;
            host.state.active_writers = 1;
            host.vtab_sync_message = callback.map(Cow::Borrowed);
            let mut metadata = StatementMetadata::default();
            metadata.count_changes();
            let outcome = finalize_on_connection(
                &mut host,
                HaltContext {
                    program: &program,
                    error: Some(&constraint),
                    action: ConflictAction::Fail,
                    statement_journal: None,
                    changes: 1,
                },
                metadata,
                false,
                None,
            );
            match (callback, outcome) {
                (None, Ok(HaltOutcome::Complete)) => {}
                (Some(expected), Ok(HaltOutcome::ReplaceMessage(message))) => {
                    assert_eq!(message.as_ref(), expected);
                }
                _ => panic!("successful commit must not replace the statement error code"),
            }
            assert!(host.events.borrow().ends_with(&[
                Event::CommitVirtual,
                Event::ClearDeferredFkMode,
                Event::CommitInternalChanges,
                Event::Publish(1),
                Event::Halt,
            ]));
        }
    }

    #[test]
    fn successful_commit_imports_xsync_message_without_an_incoming_error() {
        let program = writer_program();
        let mut host = Host::two_writes();
        host.active = 1;
        host.state.active_writers = 1;
        let message = b"xSync completed with detail";
        host.vtab_sync_message = Some(Cow::Borrowed(message));
        let outcome = finalize_on_connection(
            &mut host,
            HaltContext {
                program: &program,
                error: None,
                action: ConflictAction::None,
                statement_journal: None,
                changes: 0,
            },
            StatementMetadata::default(),
            false,
            None,
        );
        assert!(
            matches!(outcome, Ok(HaltOutcome::ReplaceMessage(actual)) if actual.as_ref() == message)
        );
        assert_eq!(host.active, 0);
    }

    #[test]
    fn commit_failure_promotes_the_code_and_only_explicitly_replaces_the_diagnostic() {
        let program = writer_program();
        let constraint = DbError::from_bytes(ResultCode::CONSTRAINT, &b"UNIQUE: \xff"[..]);
        for callback in [None, Some(&b"virtual table diagnostic: \xfe"[..])] {
            let mut host = Host::two_writes();
            host.active = 1;
            host.state.active_writers = 1;
            host.veto = true;
            host.vtab_sync_message = callback.map(Cow::Borrowed);
            let outcome = finalize_on_connection(
                &mut host,
                HaltContext {
                    program: &program,
                    error: Some(&constraint),
                    action: ConflictAction::Fail,
                    statement_journal: None,
                    changes: 1,
                },
                StatementMetadata::default(),
                false,
                None,
            );
            assert!(matches!(outcome, Ok(HaltOutcome::ReplaceError(error))
                if error.code == CONSTRAINT_COMMITHOOK
                    && error.message_bytes() == callback.unwrap_or(constraint.message_bytes())));
        }
    }

    #[test]
    fn promoted_savepoint_error_uses_the_standard_diagnostic() {
        let program = writer_program();
        let constraint = DbError::new(ResultCode::CONSTRAINT, "detailed constraint");
        let mut host = Host::two_writes();
        host.active = 1;
        host.state.autocommit = false;
        host.state.statements = 1;
        host.savepoint_fails = true;
        let journal = StatementJournal {
            token: NonZeroU32::MIN,
            saved_constraints: (0, 0),
        };
        let outcome = finalize_on_connection(
            &mut host,
            HaltContext {
                program: &program,
                error: Some(&constraint),
                action: ConflictAction::Abort,
                statement_journal: Some(journal.token),
                changes: 1,
            },
            StatementMetadata::default(),
            true,
            Some(journal),
        );
        assert!(matches!(outcome, Ok(HaltOutcome::ReplaceError(error))
            if error.code == IOERR_WRITE && error.message_bytes() == b"disk I/O error"));
    }

    #[test]
    fn read_only_commit_busy_does_not_halt_or_consume_statement_state() {
        let mut builder = ProgramBuilder::new(ProgramLayout::default());
        builder.emit_op2(Opcode::Transaction, 0, 0).unwrap();
        let program = builder.finish().unwrap();
        for message in [None, Some(&b"xSync diagnostic"[..]), Some(&b""[..])] {
            let mut host = Host::two_writes();
            host.lock_busy = true;
            host.active = 1;
            host.vtab_sync_message = message.map(Cow::Borrowed);
            let outcome = finalize_on_connection(
                &mut host,
                HaltContext {
                    program: &program,
                    error: None,
                    action: ConflictAction::None,
                    statement_journal: None,
                    changes: 0,
                },
                StatementMetadata::default(),
                false,
                None,
            );
            match (message, outcome) {
                (None, Ok(HaltOutcome::Retry(error))) => assert_eq!(error.code, ResultCode::BUSY),
                (Some(message), Ok(HaltOutcome::RetryWithMessage(error))) => {
                    assert_eq!(error, DbError::from_bytes(ResultCode::BUSY, message));
                }
                _ => panic!("expected a retry preserving any xSync diagnostic"),
            }
            assert_eq!(host.active, 1);
            assert_eq!(
                *host.events.borrow(),
                [Event::SyncVirtual, Event::Lock(DbId::MAIN)]
            );
        }

        let mut host = Host::two_writes();
        host.lock_extended_busy = true;
        host.active = 1;
        let outcome = finalize_on_connection(
            &mut host,
            HaltContext {
                program: &program,
                error: None,
                action: ConflictAction::None,
                statement_journal: None,
                changes: 0,
            },
            StatementMetadata::default(),
            false,
            None,
        );
        assert!(matches!(outcome, Ok(HaltOutcome::ReplaceError(error))
            if error.code == ResultCode(ResultCode::BUSY.0 | 2 << 8)));
        assert_eq!(host.active, 0);
        assert!(host
            .events
            .borrow()
            .iter()
            .any(|event| matches!(event, Event::Rollback(..))));
    }

    #[test]
    fn reprepare_preserves_statement_identity_but_replaces_change_counting_policy() {
        let mut parse = Parse::default();
        parse.tail.variables = 1;
        let mut draft = VdbeBuilder::new(&mut parse, 3).unwrap();
        let sql = b"SELECT ?1 /* \xff */";
        let flags = PrepareFlags(u32::from(PREPARE_SAVESQL)).union(PrepareFlags::PERSISTENT);
        draft.set_sql(sql, flags).unwrap();
        draft
            .code()
            .emit_op4(
                Opcode::Halt,
                ResultCode::SCHEMA.0,
                ConflictAction::Abort as i32,
                0,
                P4::Bytes(Arc::from(&b"database schema has changed"[..])),
            )
            .unwrap();
        let mut host = Host::default();
        let mut ready = draft.make_ready(&host, false, false).unwrap();
        let mut value = host.make_cell();
        value.set_int64(i64::MAX);
        ready.vm.bind(1, value).unwrap();
        assert!(matches!(ready.vm.step(&mut host), Ok(Step::Reprepare(_))));
        let steps = ready.vm.vm_steps();

        let mut parse = Parse::default();
        parse.tail.variables = 1;
        let mut draft = VdbeBuilder::new(&mut parse, 4).unwrap();
        draft.code().emit_op2(Opcode::Transaction, 0, 1).unwrap();
        draft.code().jump_here(Pc(0)).unwrap();
        draft.code().emit_op0(Opcode::Halt).unwrap();
        let mut replacement = draft.prepare_code(false, false).unwrap();
        replacement.metadata.count_changes();
        ready.replace_program(replacement, &host).unwrap();
        assert_eq!(ready.vm.vm_steps(), steps);
        assert_eq!(ready.reprepare_count(), 1);
        assert_eq!(
            ready
                .vm
                .statement_status(crate::vdbe::VmCounter::Reprepare, true),
            1
        );
        assert_eq!(ready.reprepare_count(), 0);
        assert_eq!(ready.vm.saved_sql(), Some(sql.as_slice()));
        assert_eq!(ready.metadata.prepare_flags(), flags);
        ready
            .reset(&mut host, |_, _, _| panic!("discarded program result"))
            .unwrap();
        assert!(matches!(ready.vm.step(&mut host), Ok(Step::Done)));
        ready
            .reset(&mut host, |code, _, _| assert_eq!(code, ResultCode::OK))
            .unwrap();
        assert_eq!(ready.vm.bindings()[0].as_integer(), Some(i64::MAX));

        host.active = 1;
        host.state.active_writers = 1;
        let outcome = finalize_on_connection(
            &mut host,
            HaltContext {
                program: ready.vm.program(),
                error: None,
                action: ConflictAction::None,
                statement_journal: None,
                changes: 7,
            },
            ready.metadata,
            ready.uses_statement_journal,
            None,
        );
        assert!(matches!(outcome, Ok(HaltOutcome::Complete)));
        assert!(host
            .events
            .borrow()
            .ends_with(&[Event::Publish(7), Event::Halt]));
    }
}
