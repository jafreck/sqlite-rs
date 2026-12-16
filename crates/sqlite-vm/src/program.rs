use std::{mem, num::NonZeroU16, ops::RangeInclusive, sync::{Arc, OnceLock}};

use core::sqliteint::{
    Affinity, DbError, DbId, DbMask, DbResult, Encoding, Expr, FuncDef, IndexId, KeyInfo, LogEst,
    ResultCode, SubProgramId, TableId, TriggerId, Value, VirtualTableId, OPFLAG_P2ISREG,
    OPFLAG_PERMUTE,
};
use core::sqlitelimit::SQLITE_MAX_VDBE_OP;

use crate::{CursorId, Opcode, OpcodeProperties, Pc, Register};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Label(usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operand {
    Int(i32),
    Register(Register),
    Cursor(CursorId),
    Address(Pc),
    Database(DbId),
    Label(Label),
}

impl Operand {
    pub fn as_i32(self) -> DbResult<i32> {
        let number = match self {
            Self::Int(value) => return Ok(value),
            Self::Register(Register(number))
            | Self::Cursor(CursorId(number))
            | Self::Address(Pc(number)) => number,
            Self::Database(db) => return Ok(db.index() as i32),
            Self::Label(_) => return Err(invalid("unresolved instruction label")),
        };
        i32::try_from(number).map_err(|_| invalid("operand is outside the signed 32-bit range"))
    }

    pub fn as_register(self) -> DbResult<Register> {
        match self {
            Self::Register(Register(n)) if n > 0 => Ok(Register(n)),
            Self::Int(n) if n > 0 => Ok(Register(n as u32)),
            _ => Err(invalid("expected a positive register number")),
        }
    }

    pub fn as_cursor(self) -> DbResult<CursorId> {
        match self {
            Self::Cursor(id) => Ok(id),
            Self::Int(n) if n >= 0 => Ok(CursorId(n as u32)),
            _ => Err(invalid("expected a cursor number")),
        }
    }

    pub fn as_address(self) -> DbResult<Pc> {
        match self {
            Self::Address(pc) => Ok(pc),
            Self::Int(n) if n >= 0 => Ok(Pc(n as u32)),
            _ => Err(invalid("expected an instruction address")),
        }
    }

    pub fn as_database(self) -> DbResult<DbId> {
        match self {
            Self::Database(db) => Some(db),
            Self::Int(n) => u8::try_from(n).ok().and_then(DbId::new),
            _ => None,
        }
        .ok_or_else(|| invalid("expected a database number"))
    }
}

#[derive(Clone, Copy, Debug)]
pub enum OperandSlot {
    P1,
    P2,
    P3,
}

#[derive(Clone)]
pub enum P4 {
    None,
    Bytes(Arc<[u8]>),
    Int32(i32),
    Collation {
        name: Arc<[u8]>,
        encoding: Encoding,
    },
    Function(Arc<FuncDef>),
    /// Scalar call-site arity, which can differ from a variadic function's declared arity.
    FunctionCall {
        function: Arc<FuncDef>,
        argc: u32,
    },
    KeyInfo(Arc<KeyInfo>),
    Value(Arc<Value>),
    SubProgram(SubProgramId),
    Table(TableId),
    Index(IndexId),
    VirtualTable(VirtualTableId),
    IntArray(Arc<[u32]>),
    Expr(Arc<Expr>),
    Affinities(Arc<[Affinity]>),
    Subroutine(Arc<SubroutineSignature>),
}

pub struct SubroutineSignature {
    pub select_id: i32,
    pub affinities: Arc<[Affinity]>,
    pub cursor: CursorId,
    pub return_register: Register,
    pub entry: Pc,
    pub complete: bool,
}

/// Mutable while lowering; only shared references are exposed by `Program`.
#[derive(Clone)]
pub struct Instruction {
    pub opcode: Opcode,
    pub p1: Operand,
    pub p2: Operand,
    pub p3: Operand,
    pub p4: P4,
    pub p5: u16,
}

impl Instruction {
    pub const fn new(opcode: Opcode, p1: i32, p2: i32, p3: i32) -> Self {
        Self {
            opcode,
            p1: Operand::Int(p1),
            p2: Operand::Int(p2),
            p3: Operand::Int(p3),
            p4: P4::None,
            p5: 0,
        }
    }

    pub const fn with_packed_bits(opcode: Opcode, destination: Register, bits: u64) -> Self {
        let mut op = Self::new(opcode, bits as i32, 0, (bits >> 32) as i32);
        op.p2 = Operand::Register(destination);
        op
    }

    pub fn packed_bits(&self) -> DbResult<u64> {
        Ok(u64::from(self.p1.as_i32()? as u32) | (u64::from(self.p3.as_i32()? as u32) << 32))
    }

    pub(crate) fn scalar_call(&self) -> DbResult<(&FuncDef, u32)> {
        match &self.p4 {
            P4::FunctionCall { function, argc } => Ok((function, *argc)),
            P4::Function(function) => {
                let argc = u32::try_from(function.arity)
                    .map_err(|_| invalid("variadic function needs a call-site argument count"))?;
                Ok((function, argc))
            }
            _ => Err(invalid("expected a scalar function in P4")),
        }
    }

    fn operand_mut(&mut self, slot: OperandSlot) -> &mut Operand {
        match slot {
            OperandSlot::P1 => &mut self.p1,
            OperandSlot::P2 => &mut self.p2,
            OperandSlot::P3 => &mut self.p3,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ProgramLayout {
    pub registers: u32,
    pub cursors: u32,
    pub parameters: u32,
    pub result_columns: u32,
}

#[derive(Default)]
pub struct ProgramMetadata {
    pub sql: Option<Arc<[u8]>>,
    pub databases: DbMask,
    pub lock_mask: DbMask,
    pub scan_status: Vec<ScanStatus>,
    /// The root program owns the table; nested programs refer to entries by ID.
    pub subprograms: Vec<SubProgram>,
}

pub struct SubProgram {
    pub program: Arc<Program>,
    pub trigger: Option<TriggerId>,
}

pub struct ScanStatus {
    pub explain: Pc,
    pub loop_counter: Option<Pc>,
    pub visit_counter: Option<Pc>,
    pub cycle_ranges: [Option<RangeInclusive<Pc>>; 3],
    pub select_id: i32,
    pub estimate: LogEst,
    pub name: Arc<[u8]>,
}

pub struct Program {
    instructions: Vec<Instruction>,
    preupdate_insert_columns: Vec<(Pc, NonZeroU16)>,
    layout: ProgramLayout,
    metadata: ProgramMetadata,
    required_root_registers: u32,
    linked_root: bool,
    read_only: bool,
    is_reader: bool,
    statement_memory: OnceLock<usize>,
}

impl Program {
    pub fn instructions(&self) -> &[Instruction] {
        &self.instructions
    }

    pub fn instruction(&self, Pc(pc): Pc) -> Option<&Instruction> {
        self.instructions.get(pc as usize)
    }

    pub(crate) fn preupdate_insert_columns(&self, pc: Pc) -> Option<NonZeroU16> {
        let entries = &self.preupdate_insert_columns;
        let index = entries
            .binary_search_by_key(&pc, |&(address, _)| address)
            .ok()?;
        Some(entries[index].1)
    }

    pub fn layout(&self) -> ProgramLayout {
        self.layout
    }

    pub fn metadata(&self) -> &ProgramMetadata {
        &self.metadata
    }

    pub fn subprogram(&self, SubProgramId(id): SubProgramId) -> Option<&SubProgram> {
        self.metadata.subprograms.get(id as usize)
    }

    pub(crate) fn statement_memory(&self) -> usize {
        *self.statement_memory.get_or_init(|| {
            self.metadata.subprograms.iter().fold(self.local_memory(), |bytes, child| {
                bytes.saturating_add(child.program.local_memory())
            })
        })
    }

    fn local_memory(&self) -> usize {
        let layout_bytes = mem::size_of::<Self>()
            + self.instructions.capacity() * mem::size_of::<Instruction>()
            + self.preupdate_insert_columns.capacity() * mem::size_of::<(Pc, NonZeroU16)>()
            + self.metadata.scan_status.capacity() * mem::size_of::<ScanStatus>()
            + self.metadata.subprograms.capacity() * mem::size_of::<SubProgram>();
        let sql_bytes = self.metadata.sql.as_ref().map_or(0, |sql| sql.len());
        let bytes = self
            .metadata
            .scan_status
            .iter()
            .fold(layout_bytes.saturating_add(sql_bytes), |bytes, scan| {
                bytes.saturating_add(scan.name.len())
            });
        self.instructions.iter().fold(bytes, |bytes, op| {
            let payload = match &op.p4 {
                P4::Bytes(value) | P4::Collation { name: value, .. } => value.len(),
                P4::IntArray(value) => mem::size_of_val(value.as_ref()),
                P4::Affinities(value) => mem::size_of_val(value.as_ref()),
                P4::Value(value) => {
                    let buffer = match value.as_ref() {
                        Value::Text { bytes, .. } | Value::Blob(bytes) => bytes.capacity(),
                        Value::BlobWithZeros { prefix, .. } => prefix.capacity(),
                        _ => 0,
                    };
                    mem::size_of::<Value>().saturating_add(buffer)
                }
                P4::Subroutine(signature) => mem::size_of::<SubroutineSignature>()
                    .saturating_add(mem::size_of_val(signature.affinities.as_ref())),
                _ => 0,
            };
            bytes.saturating_add(payload)
        })
    }

    pub(crate) fn validate_root_layout(&self, root: ProgramLayout) -> DbResult<()> {
        if self.required_root_registers > root.registers {
            return Err(invalid("register operand is outside the root frame layout"));
        }
        Ok(())
    }

    pub(crate) fn require_linked_root(&self) -> DbResult<()> {
        if self.linked_root {
            Ok(())
        } else {
            Err(invalid(
                "detached subprogram cannot execute as a root program",
            ))
        }
    }

    pub fn read_only(&self) -> bool {
        self.read_only
    }

    pub fn is_reader(&self) -> bool {
        self.is_reader
    }
}

pub struct ProgramBuilder {
    instructions: Vec<Instruction>,
    preupdate_insert_columns: Vec<(Pc, NonZeroU16)>,
    labels: Vec<Option<Pc>>,
    track_label_progress: bool,
    opcode_limit: usize,
    pub layout: ProgramLayout,
    pub metadata: ProgramMetadata,
}

impl ProgramBuilder {
    pub fn new(layout: ProgramLayout) -> Self {
        Self::with_opcode_limit(layout, SQLITE_MAX_VDBE_OP as usize)
    }

    /// Use the connection's opcode limit, capped by SQLite's hard limit.
    pub fn with_opcode_limit(layout: ProgramLayout, opcode_limit: usize) -> Self {
        Self {
            instructions: Vec::new(),
            preupdate_insert_columns: Vec::new(),
            labels: Vec::new(),
            track_label_progress: false,
            opcode_limit: opcode_limit.min(SQLITE_MAX_VDBE_OP as usize),
            layout,
            metadata: ProgramMetadata::default(),
        }
    }

    pub fn next_pc(&self) -> Pc {
        Pc(self.instructions.len() as u32)
    }

    pub fn new_label(&mut self) -> DbResult<Label> {
        let label = Label(self.labels.len());
        self.labels.try_reserve(1)?;
        self.labels.push(None);
        Ok(label)
    }

    pub fn resolve_label(&mut self, label: Label) -> DbResult<()> {
        if self.track_label_progress {
            return Err(invalid("resolve parser labels through VdbeBuilder"));
        }
        self.resolve_parser_label(label)
    }

    pub(crate) fn track_label_progress(&mut self) {
        self.track_label_progress = true;
    }

    pub(crate) fn label_count(&self) -> usize {
        self.labels.len()
    }

    pub(crate) fn resolve_parser_label(&mut self, Label(label): Label) -> DbResult<()> {
        let pc = self.next_pc();
        let entry = self
            .labels
            .get_mut(label)
            .ok_or_else(|| invalid("unknown instruction label"))?;
        if entry.is_some() {
            return Err(invalid("instruction label was already resolved"));
        }
        *entry = Some(pc);
        Ok(())
    }

    pub fn emit(&mut self, op: Instruction) -> DbResult<Pc> {
        self.reserve_ops(1)?;
        let pc = self.next_pc();
        self.instructions.push(op);
        Ok(pc)
    }

    /// Emit an Insert whose owned table name and column count are used only
    /// by the preupdate hook. No catalog table ID is needed. The name is
    /// stored in P4 for EXPLAIN; a plain `P4::Bytes` does not enable the hook.
    pub fn emit_preupdate_insert(
        &mut self,
        mut op: Instruction,
        name: Arc<[u8]>,
        columns: NonZeroU16,
    ) -> DbResult<Pc> {
        if op.opcode != Opcode::Insert || !matches!(op.p4, P4::None) {
            return Err(invalid(
                "preupdate-only operand requires an Insert with no P4",
            ));
        }
        self.preupdate_insert_columns.try_reserve(1)?;
        op.p4 = P4::Bytes(name);
        let pc = self.emit(op)?;
        self.preupdate_insert_columns.push((pc, columns));
        Ok(pc)
    }

    /// Remove the instruction at `expected` only if it is the current tail,
    /// reclaiming its address without rewriting existing targets.
    /// Preupdate-only inserts cannot be detached from their column metadata.
    pub fn pop_last_instruction(&mut self, expected: Pc) -> DbResult<Instruction> {
        let Pc(next) = self.next_pc();
        if next.checked_sub(1) != Some(expected.0) {
            return Err(invalid("instruction address is not the program tail"));
        }
        if self
            .preupdate_insert_columns
            .last()
            .is_some_and(|&(pc, _)| pc == expected)
        {
            return Err(invalid("cannot detach a preupdate-only Insert"));
        }
        self.instructions
            .pop()
            .ok_or_else(|| invalid("instruction address is not the program tail"))
    }

    /// Replace the last instruction only if its opcode matches. As in SQLite,
    /// leave a Noop in its slot so existing addresses and metadata stay valid.
    pub fn delete_prior_opcode(&mut self, opcode: Opcode) -> bool {
        let tail = self.instructions.len().saturating_sub(1) as u32;
        let Some(op) = self
            .instructions
            .last_mut()
            .filter(|op| op.opcode == opcode)
        else {
            return false;
        };
        op.opcode = Opcode::Noop;
        op.p4 = P4::None;
        if self
            .preupdate_insert_columns
            .last()
            .is_some_and(|&(pc, _)| pc == Pc(tail))
        {
            self.preupdate_insert_columns.pop();
        }
        for operand in [&mut op.p1, &mut op.p2, &mut op.p3] {
            if matches!(operand, Operand::Label(_)) {
                *operand = Operand::Int(0);
            }
        }
        true
    }

    pub fn add_subprogram(&mut self, program: SubProgram) -> DbResult<SubProgramId> {
        let programs = &mut self.metadata.subprograms;
        let id = u32::try_from(programs.len()).map_err(|_| invalid("too many subprograms"))?;
        programs.try_reserve(1)?;
        programs.push(program);
        Ok(SubProgramId(id))
    }

    /// Like VdbeAddOpList, relocate only positive, flagged P2 targets.
    pub fn emit_relative(&mut self, ops: &[(Opcode, i8, i8, i8)]) -> DbResult<Pc> {
        let start = self.next_pc();
        if ops.iter().any(|&(_, _, p2, _)| p2 < 0) {
            return Err(invalid("negative P2 in a relative opcode list"));
        }
        self.reserve_ops(ops.len())?;
        for &(opcode, p1, p2, p3) in ops {
            let mut op = Instruction::new(opcode, i32::from(p1), i32::from(p2), i32::from(p3));
            if p2 > 0 && opcode.properties().contains(OpcodeProperties::JUMP) {
                op.p2 = Operand::Address(Pc(start.0 + p2 as u32));
            }
            self.instructions.push(op);
        }
        Ok(start)
    }

    fn reserve_ops(&mut self, count: usize) -> DbResult<()> {
        if count > self.opcode_limit - self.instructions.len() {
            return Err(DbError::new(ResultCode::NOMEM, "too many VM instructions"));
        }
        self.instructions.try_reserve(count)?;
        Ok(())
    }

    pub fn instruction_mut(&mut self, Pc(pc): Pc) -> DbResult<&mut Instruction> {
        self.instructions
            .get_mut(pc as usize)
            .ok_or_else(|| invalid("instruction address is outside the program"))
    }

    pub fn finish(self) -> DbResult<Program> {
        let mut program = self.link()?;
        program.validate_root_layout(program.layout())?;
        let children = &program.metadata.subprograms;
        if children
            .iter()
            .any(|child| !child.program.metadata.subprograms.is_empty())
        {
            return Err(invalid("subprogram table belongs to the root program"));
        }
        for op in program.instructions.iter().chain(
            children
                .iter()
                .flat_map(|child| child.program.instructions.iter()),
        ) {
            if let P4::SubProgram(id) = op.p4 {
                if op.opcode != Opcode::Program || children.get(id.0 as usize).is_none() {
                    return Err(invalid("invalid subprogram reference"));
                }
            }
        }
        program.linked_root = true;
        Ok(program)
    }

    /// Validate local operands; the root builder links detached trigger references.
    pub(crate) fn finish_subprogram(self) -> DbResult<Program> {
        if !self.metadata.subprograms.is_empty() {
            return Err(invalid("subprogram table belongs to the root program"));
        }
        self.link()
    }

    fn link(mut self) -> DbResult<Program> {
        let end = self.next_pc();
        if end == Pc(0) {
            return Err(invalid("empty VM program"));
        }
        for &(Pc(pc), _) in &self.preupdate_insert_columns {
            if !matches!(
                self.instructions.get(pc as usize),
                Some(Instruction {
                    opcode: Opcode::Insert,
                    p4: P4::Bytes(_),
                    ..
                })
            ) {
                return Err(invalid("invalid preupdate-only Insert operand"));
            }
        }
        let mut required_root_registers = self
            .metadata
            .subprograms
            .iter()
            .map(|child| child.program.required_root_registers)
            .max()
            .unwrap_or(0);
        let (mut read_only, mut is_reader) = (true, false);
        for index in 0..self.instructions.len() {
            let (preceding, current) = self.instructions.split_at_mut(index);
            let op = &mut current[0];
            let opcode = op.opcode;
            let flags = opcode.properties();
            for (slot, is_jump, zero_ok) in [
                (OperandSlot::P1, opcode == Opcode::Jump, true),
                (
                    OperandSlot::P2,
                    flags.contains(OpcodeProperties::JUMP)
                        || matches!(
                            opcode,
                            Opcode::SequenceTest
                                | Opcode::SorterCompare
                                | Opcode::SeekScan
                                | Opcode::Trace
                        ),
                    flags.contains(OpcodeProperties::JUMP0)
                        || matches!(
                            opcode,
                            Opcode::Last
                                | Opcode::Rewind
                                | Opcode::Sort
                                | Opcode::SorterSort
                                | Opcode::SeekRowid
                                | Opcode::NotExists
                        ),
                ),
                (
                    OperandSlot::P3,
                    matches!(
                        opcode,
                        Opcode::Jump | Opcode::Init | Opcode::Trace | Opcode::InitCoroutine
                    ),
                    true,
                ),
            ] {
                let operand = op.operand_mut(slot);
                if let Operand::Label(Label(index)) = *operand {
                    if !is_jump {
                        return Err(invalid("label in a non-jump operand"));
                    }
                    *operand = Operand::Address(
                        self.labels
                            .get(index)
                            .copied()
                            .flatten()
                            .ok_or_else(|| invalid("unresolved instruction label"))?,
                    );
                }
                operand.as_i32()?;
                if is_jump {
                    let pc = operand.as_address()?;
                    if pc > end
                        || (!zero_ok && pc == Pc(0))
                        || (opcode == Opcode::InitCoroutine && pc == end)
                    {
                        return Err(invalid("jump target is outside the program"));
                    }
                }
            }
            for (operand, input, output) in [
                (op.p1, OpcodeProperties::IN1, None),
                (op.p2, OpcodeProperties::IN2, Some(OpcodeProperties::OUT2)),
                (op.p3, OpcodeProperties::IN3, Some(OpcodeProperties::OUT3)),
            ] {
                if flags.contains(input) || output.is_some_and(|flag| flags.contains(flag)) {
                    validate_register(self.layout, operand, 0)?;
                }
            }
            validate_opcode_operands(self.layout, op, preceding.last())?;
            match opcode {
                Opcode::Transaction => {
                    is_reader = true;
                    read_only &= op.p2.as_i32()? == 0;
                }
                Opcode::AutoCommit | Opcode::Savepoint => is_reader = true,
                Opcode::Checkpoint | Opcode::JournalMode | Opcode::Vacuum => {
                    is_reader = true;
                    read_only = false;
                }
                Opcode::NewRowid if op.p3 != Operand::Int(0) => {
                    // Even in a trigger, P3 addresses the statement's root frame.
                    required_root_registers = required_root_registers.max(op.p3.as_register()?.0);
                }
                Opcode::MemMax => {
                    required_root_registers = required_root_registers.max(op.p1.as_register()?.0);
                }
                Opcode::ResultRow => {
                    let start = op.p1.as_register()?;
                    if u32::try_from(op.p2.as_i32()?) != Ok(self.layout.result_columns) {
                        return Err(invalid("result row width differs from the program layout"));
                    }
                    row_range(self.layout, start, self.layout.result_columns)?;
                }
                _ => {}
            }
        }
        Ok(Program {
            instructions: self.instructions,
            preupdate_insert_columns: self.preupdate_insert_columns,
            layout: self.layout,
            metadata: self.metadata,
            required_root_registers,
            linked_root: false,
            read_only,
            is_reader,
            statement_memory: OnceLock::new(),
        })
    }
}

fn validate_register(layout: ProgramLayout, operand: Operand, tail: u32) -> DbResult<()> {
    let first = operand.as_register()?.0;
    if first
        .checked_add(tail)
        .is_none_or(|last| last > layout.registers)
    {
        return Err(invalid("register operand is outside the program layout"));
    }
    Ok(())
}

fn validate_register_span(layout: ProgramLayout, first: Operand, count: u32) -> DbResult<()> {
    let tail = count
        .checked_sub(1)
        .ok_or_else(|| invalid("empty register span"))?;
    validate_register(layout, first, tail)
}

fn register_count(value: i32) -> DbResult<u32> {
    u32::try_from(value).map_err(|_| invalid("negative register count"))
}

fn p4_register_count(op: &Instruction) -> DbResult<u32> {
    match op.p4 {
        P4::Int32(count) => register_count(count),
        _ => Err(invalid("expected a register count in P4")),
    }
}

fn validate_zero_or_register(layout: ProgramLayout, operand: Operand) -> DbResult<()> {
    if operand == Operand::Int(0) {
        Ok(())
    } else {
        validate_register(layout, operand, 0)
    }
}

fn validate_nonpositive_or_register(layout: ProgramLayout, operand: Operand) -> DbResult<()> {
    match operand {
        Operand::Int(value) if value <= 0 => Ok(()),
        _ => validate_register(layout, operand, 0),
    }
}

fn validate_opcode_operands(
    layout: ProgramLayout,
    op: &Instruction,
    previous: Option<&Instruction>,
) -> DbResult<()> {
    use Opcode::*;

    // OPFLG describes interpreter preloads, not all cursor and register uses.
    let cursor_p1 = match op.opcode {
        IsType => op.p1 != Operand::Int(-1),
        IfNullRow | SeekLT | SeekLE | SeekGE | SeekGT | SeekRowid | IfNoHope | NoConflict
        | NotFound | Found | NotExists | Last | IfSizeBetween | SorterSort | Sort | Rewind
        | IfEmpty | SorterNext | Prev | Next | IdxLE | IdxGT | IdxLT | IdxGE | IFindKey
        | Offset | Column | Count | ReopenIdx | OpenRead | OpenWrite | OpenDup | OpenAutoindex
        | OpenEphemeral | SorterOpen | SequenceTest | OpenPseudo | Close | ColumnsUsed
        | SeekHit | Sequence | NewRowid | Insert | RowCell | Delete | SorterCompare
        | SorterData | RowData | Rowid | Stale | NullRow | SeekEnd | IdxInsert | SorterInsert
        | IdxDelete | DeferredSeek | IdxRowid | FinishSeek | ResetSorter | CursorLock
        | CursorUnlock | VOpen | VFilter | VColumn | VNext | VInitIn | CursorHint => true,
        _ => false,
    };
    for (operand, is_cursor) in [
        (op.p1, cursor_p1),
        (op.p2, matches!(op.opcode, OpenDup | RowCell)),
        (
            op.p3,
            matches!(op.opcode, SorterData | DeferredSeek)
                || (op.opcode == CursorHint && matches!(op.p4, P4::None)),
        ),
    ] {
        if (is_cursor || matches!(operand, Operand::Cursor(_)))
            && operand.as_cursor()?.0 >= layout.cursors
        {
            return Err(invalid("cursor operand is outside the program layout"));
        }
    }

    match op.opcode {
        Gosub | InitCoroutine | SoftNull | SCopy | IntCopy | Filter | FilterAdd | AggValue
        | AggFinal | VRename => {
            validate_register(layout, op.p1, 0)?;
        }
        Move | Copy | Compare => {
            let count = register_count(op.p3.as_i32()?)?;
            let tail = match op.opcode {
                Copy => count,
                Compare if op.p5 & u16::from(OPFLAG_PERMUTE) != 0 => {
                    // Permutation P4 stores the array length followed by register offsets.
                    let Some(Instruction {
                        opcode: Permutation,
                        p4: P4::IntArray(offsets),
                        ..
                    }) = previous
                    else {
                        return Err(invalid("Compare requires a preceding Permutation"));
                    };
                    offsets
                        .split_first()
                        .filter(|(length, offsets)| **length as usize == offsets.len())
                        .and_then(|(_, offsets)| offsets.get(..count as usize))
                        .and_then(|offsets| offsets.iter().copied().max())
                        .ok_or_else(|| invalid("invalid Compare register permutation"))?
                }
                _ => count
                    .checked_sub(1)
                    .ok_or_else(|| invalid("empty register span"))?,
            };
            validate_register(layout, op.p1, tail)?;
            validate_register(layout, op.p2, tail)?;
            if op.opcode == Move && op.p1.as_register()?.0.abs_diff(op.p2.as_register()?.0) < count
            {
                return Err(invalid("overlapping Move register spans"));
            }
        }
        TypeCheck | Affinity | MakeRecord => {
            validate_register_span(layout, op.p1, register_count(op.p2.as_i32()?)?)?;
        }
        ReleaseReg => {
            let count = register_count(op.p2.as_i32()?)?;
            validate_register(layout, op.p1, count.saturating_sub(1))?;
        }
        CollSeq => validate_zero_or_register(layout, op.p1)?,
        IntegrityCk => validate_register(layout, op.p1, 1)?,
        Program => {
            validate_nonpositive_or_register(layout, op.p1)?;
            if !matches!(op.p4, P4::SubProgram(_)) {
                return Err(invalid("Program requires a P4 subprogram"));
            }
        }
        Variable if !matches!(op.p1, Operand::Int(index) if index > 0 && index as u32 <= layout.parameters) =>
        {
            return Err(invalid("parameter operand is outside the program layout"));
        }
        _ => {}
    }
    match op.opcode {
        BeginSubrtn | Insert | SorterData | RowData | VCreate => {
            validate_register(layout, op.p2, 0)?;
        }
        IdxDelete => validate_register_span(layout, op.p2, u32::from(op.p5))?,
        OpenWrite if op.p5 & u16::from(OPFLAG_P2ISREG) != 0 => {
            validate_register(layout, op.p2, 0)?;
        }
        Vacuum => validate_zero_or_register(layout, op.p2)?,
        OpenPseudo => validate_nonpositive_or_register(layout, op.p2)?,
        Function | PureFunc => {
            let (_, argc) = op.scalar_call()?;
            if argc != 0 {
                validate_register_span(layout, op.p2, argc)?;
            }
        }
        AggStep | AggStep1 | AggInverse if op.p5 != 0 => {
            validate_register_span(layout, op.p2, u32::from(op.p5))?;
        }
        _ => {}
    }
    match op.opcode {
        Column | MakeRecord | Insert | SorterCompare | Program | AggStep | AggStep1
        | AggInverse | AggValue | VColumn | VInitIn | Function | PureFunc => {
            validate_register(layout, op.p3, 0)?;
        }
        VUpdate | IntegrityCk => {
            validate_register_span(layout, op.p3, register_count(op.p2.as_i32()?)?)?;
        }
        SeekLT | SeekLE | SeekGE | SeekGT if matches!(op.p4, P4::None) => {
            // Table seeks take a single rowid register, already checked by IN3.
        }
        SeekLT | SeekLE | SeekGE | SeekGT | IfNoHope | NoConflict | NotFound | Found | IdxLE
        | IdxGT | IdxLT | IdxGE | Filter | FilterAdd => {
            validate_register_span(layout, op.p3, p4_register_count(op)?.max(1))?;
        }
        IFindKey => {
            let found = previous
                .filter(|previous| previous.opcode == Found)
                .ok_or_else(|| invalid("IFindKey requires a preceding Found"))?;
            validate_register_span(layout, op.p3, p4_register_count(found)?)?;
        }
        IdxInsert => {
            let count = if matches!(op.p4, P4::None) {
                0
            } else {
                p4_register_count(op)?
            };
            if count == 0 {
                validate_zero_or_register(layout, op.p3)?;
            } else {
                validate_register_span(layout, op.p3, count)?;
            }
        }
        IsType if !cursor_p1 => validate_register(layout, op.p3, 0)?,
        // The two header registers are static; argc is read from the second at runtime.
        VFilter => validate_register(layout, op.p3, 1)?,
        Checkpoint => validate_register(layout, op.p3, 2)?,
        Halt if matches!(op.p4, P4::None) && op.p1.as_i32()? != ResultCode::OK.0 => {
            validate_nonpositive_or_register(layout, op.p3)?;
        }
        RowCell | IdxDelete => validate_zero_or_register(layout, op.p3)?,
        IfNullRow | Once | Null | BeginSubrtn | String | String8 | OpenEphemeral | Clear => {
            validate_nonpositive_or_register(layout, op.p3)?;
        }
        _ => {}
    }
    Ok(())
}

pub(crate) fn row_range(
    layout: ProgramLayout,
    start: Register,
    width: u32,
) -> DbResult<std::ops::Range<usize>> {
    let first = start
        .0
        .checked_sub(1)
        .ok_or_else(|| invalid("result row starts at register zero"))?;
    let end = first
        .checked_add(width)
        .filter(|&end| end <= layout.registers)
        .ok_or_else(|| invalid("result row is outside the register file"))?;
    Ok(first as usize..end as usize)
}

pub(crate) fn invalid(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deleting_preupdate_insert_does_not_leave_metadata_at_its_address() {
        let mut builder = ProgramBuilder::new(ProgramLayout {
            registers: 2,
            cursors: 1,
            ..Default::default()
        });
        let insert = Instruction::new(Opcode::Insert, 0, 1, 2);
        let address = builder
            .emit_preupdate_insert(insert.clone(), b"sqlite_stat1"[..].into(), NonZeroU16::MIN)
            .unwrap();
        assert!(builder.pop_last_instruction(address).is_err());
        assert!(builder.delete_prior_opcode(Opcode::Insert));
        let removed = builder.pop_last_instruction(address).unwrap();
        assert_eq!(removed.opcode, Opcode::Noop);
        assert_eq!(builder.emit(insert).unwrap(), address);
        assert!(builder
            .finish()
            .unwrap()
            .preupdate_insert_columns(address)
            .is_none());
    }

    #[test]
    fn pop_last_instruction_returns_the_instruction_and_reclaims_its_address() {
        let mut builder = ProgramBuilder::with_opcode_limit(ProgramLayout::default(), 1);
        let mut halt = Instruction::new(Opcode::Halt, ResultCode::ERROR.0, 0, 0);
        halt.p4 = P4::Bytes(Arc::from(&b"failure"[..]));
        let tail = builder.emit(halt).unwrap();

        let popped = builder.pop_last_instruction(tail).unwrap();
        assert_eq!(popped.opcode, Opcode::Halt);
        assert_eq!(popped.p1, Operand::Int(ResultCode::ERROR.0));
        assert!(matches!(popped.p4, P4::Bytes(bytes) if bytes.as_ref() == b"failure"));
        assert_eq!(builder.next_pc(), tail);
        assert_eq!(
            builder
                .emit(Instruction::new(Opcode::Halt, 0, 0, 0))
                .unwrap(),
            tail
        );
    }

    #[test]
    fn pop_last_instruction_rejects_empty_and_non_tail_addresses_without_mutation() {
        let mut builder = ProgramBuilder::new(ProgramLayout::default());
        assert_eq!(
            builder.pop_last_instruction(Pc(0)).err().unwrap().code,
            ResultCode::INTERNAL
        );

        let first = builder
            .emit(Instruction::new(Opcode::Noop, 0, 0, 0))
            .unwrap();
        let tail = builder
            .emit(Instruction::new(Opcode::Halt, 0, 0, 0))
            .unwrap();
        for expected in [first, builder.next_pc(), Pc(u32::MAX)] {
            assert_eq!(
                builder.pop_last_instruction(expected).err().unwrap().code,
                ResultCode::INTERNAL
            );
        }

        let program = builder.finish().unwrap();
        assert_eq!(program.instructions().len(), 2);
        assert_eq!(program.instruction(first).unwrap().opcode, Opcode::Noop);
        assert_eq!(program.instruction(tail).unwrap().opcode, Opcode::Halt);
    }

    #[test]
    fn delete_prior_opcode_keeps_incoming_jumps_and_releases_p4() {
        let mut builder = ProgramBuilder::new(ProgramLayout::default());
        assert!(!builder.delete_prior_opcode(Opcode::Goto));

        let target = builder.new_label().unwrap();
        let mut jump = Instruction::new(Opcode::Goto, 0, 0, 0);
        jump.p2 = Operand::Label(target);
        builder.emit(jump).unwrap();
        builder.resolve_label(target).unwrap();

        let bytes: Arc<[u8]> = Arc::from(&b"payload"[..]);
        let payload = Arc::downgrade(&bytes);
        let mut tail = Instruction::new(Opcode::Goto, 0, 0, 0);
        tail.p2 = Operand::Label(builder.new_label().unwrap());
        tail.p4 = P4::Bytes(bytes);
        let tail_pc = builder.emit(tail).unwrap();
        assert!(!builder.delete_prior_opcode(Opcode::Halt));
        assert!(payload.upgrade().is_some());
        assert!(builder.delete_prior_opcode(Opcode::Goto));
        assert!(payload.upgrade().is_none());
        assert_eq!(
            builder
                .emit(Instruction::new(Opcode::Halt, 0, 0, 0))
                .unwrap(),
            Pc(2)
        );

        let program = builder.finish().unwrap();
        assert_eq!(program.instructions()[0].p2, Operand::Address(tail_pc));
        assert_eq!(program.instruction(tail_pc).unwrap().opcode, Opcode::Noop);
    }

    #[test]
    fn link_rejects_overlapping_moves_missing_programs_and_root_register_overruns() {
        let layout = ProgramLayout {
            registers: 4,
            ..Default::default()
        };
        let mut dangling = Instruction::new(Opcode::Program, 0, 0, 1);
        dangling.p4 = P4::SubProgram(SubProgramId(1));
        for op in [
            Instruction::new(Opcode::Move, 1, 2, 2),
            Instruction::new(Opcode::MemMax, 5, 1, 0),
            Instruction::new(Opcode::Program, 0, 0, 1),
            dangling.clone(),
        ] {
            let mut builder = ProgramBuilder::new(layout);
            builder.emit(op).unwrap();
            assert!(builder.finish().is_err());
        }
        for op in [dangling, Instruction::new(Opcode::MemMax, 5, 1, 0)] {
            let mut child = ProgramBuilder::new(layout);
            child.emit(op).unwrap();
            let child = child.finish_subprogram().unwrap();
            assert!(child.require_linked_root().is_err());
            let mut root = ProgramBuilder::new(layout);
            let id = root
                .add_subprogram(SubProgram {
                    program: Arc::new(child),
                    trigger: None,
                })
                .unwrap();
            let mut call = Instruction::new(Opcode::Program, 0, 0, 1);
            call.p4 = P4::SubProgram(id);
            root.emit(call).unwrap();
            assert!(root.finish().is_err());
        }
    }

    #[test]
    fn opcode_limit_rejects_both_single_and_batched_growth() {
        let mut builder = ProgramBuilder::with_opcode_limit(ProgramLayout::default(), 2);
        builder
            .emit(Instruction::new(Opcode::Noop, 0, 0, 0))
            .unwrap();
        let ops = [(Opcode::Noop, 0, 0, 0), (Opcode::Halt, 0, 0, 0)];
        assert_eq!(
            builder.emit_relative(&ops).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(builder.emit_relative(&ops[1..]).unwrap(), Pc(1));
        assert_eq!(
            builder
                .emit(Instruction::new(Opcode::Noop, 0, 0, 0))
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
        let program = builder.finish().unwrap();
        assert_eq!(program.instructions().len(), 2);
        assert_eq!(program.instructions()[1].opcode, Opcode::Halt);
    }
}
