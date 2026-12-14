//! Internal VDBE declarations and packed integer primitives. The VM spine
//! owns frames and cursors; `Mem` and callback/value APIs are defined in `core`.

use std::{cmp::Ordering, num::NonZeroU16, sync::Arc};

use core::printf::{
    sqlite3_str_accum_finish, sqlite3_str_append, sqlite3_str_appendall, sqlite3_str_appendf,
    sqlite3_str_new, PrintfArg, PrintfContext,
};
pub use core::sqliteint::{
    ConnectionOperations, FunctionContext, FunctionValue, PreUpdate, StatementAuxDataStore,
    VirtualTableHost,
};
use core::sqliteint::{
    DbError, DbId, DbMask, DbResult, Encoding, FuncDef, KeyCollation, KeyInfo, NameFlags, Pc,
    Register, ResultCode, SortFlags, SubProgramId, Value,
};
pub use core::vdbemem::{set_array_int64, Mem};

use crate::opcodes::Opcode;
pub use crate::program::{
    Instruction, Label, Operand, OperandSlot, Program, ProgramBuilder, ProgramLayout, ScanStatus,
    SubProgram, SubroutineSignature, P4,
};
pub use crate::vdbe::{
    SorterCursor, SqlExpander, Step, VirtualCursorId, VmCursor, VmHost, VmState,
};

pub const MAX_SCHEMA_RETRY: usize = 50;
pub const CACHE_STALE: u32 = 0;
pub const PREPARE_SAVESQL: u8 = 0x80;
pub const PREPARE_PUBLIC_MASK: u8 = 0x3f;

pub type OpListEntry = (Opcode, i8, i8, i8);

impl ProgramBuilder {
    pub fn emit_int64(&mut self, value: i64, destination: Register) -> DbResult<Pc> {
        self.emit(Instruction::with_packed_bits(
            Opcode::Int64,
            destination,
            value as u64,
        ))
    }

    pub fn emit_real(&mut self, value: f64, destination: Register) -> DbResult<Pc> {
        self.emit(Instruction::with_packed_bits(
            Opcode::Real,
            destination,
            value.to_bits(),
        ))
    }

    pub fn emit_scalar_call(
        &mut self,
        function: Arc<FuncDef>,
        argc: u32,
        constant_mask: u32,
        first_argument: Option<Register>,
        destination: Register,
        context: NameFlags,
    ) -> DbResult<Pc> {
        if argc != 0 && first_argument.is_none() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "scalar call with arguments has no first argument register",
            ));
        }
        let opcode = if context.0 == 0 {
            Opcode::Function
        } else {
            Opcode::PureFunc
        };
        let mut op = Instruction::new(opcode, constant_mask as i32, 0, 0);
        if let Some(first) = first_argument {
            op.p2 = Operand::Register(first);
        }
        op.p3 = Operand::Register(destination);
        op.p4 = P4::FunctionCall { function, argc };
        op.p5 = (context.0 & NameFlags::SELF_REF.0) as u16;
        self.emit(op)
    }

    /// Every attached schema may be read during reparsing, not just `db`.
    pub fn emit_parse_schema(
        &mut self,
        db: DbId,
        filter: Option<Arc<[u8]>>,
        flags: u16,
        attached: impl IntoIterator<Item = (DbId, bool)>,
    ) -> DbResult<Pc> {
        if flags != 0 && filter.is_some() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "ParseSchema cannot combine a filter and initialization flags",
            ));
        }
        let (mut databases, mut lock_mask) = (DbMask::default(), DbMask::default());
        for (database, sharable) in attached {
            databases.set(database);
            if sharable && database != DbId::TEMP {
                lock_mask.set(database);
            }
        }
        if !databases.test(db) {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "ParseSchema database is not attached",
            ));
        }
        let mut op = Instruction::new(Opcode::ParseSchema, 0, 0, 0);
        op.p1 = Operand::Database(db);
        op.p4 = filter.map_or(P4::None, P4::Bytes);
        op.p5 = flags;
        let address = self.emit(op)?;
        self.metadata.databases.union(databases);
        self.metadata.lock_mask.union(lock_mask);
        Ok(address)
    }
}

pub trait IndexSorterCursor: SorterCursor + Send {
    /// Compare the serialized probe to the current sorter key using exactly
    /// this prefix (excluding the rowid or primary-key suffix). If any field
    /// of the current prefix is NULL, return `Less` even for a NULL probe.
    fn compare_prefix(&mut self, probe: &Mem<'_>, fields: NonZeroU16) -> DbResult<Ordering>;
}

pub trait SorterHost: VmHost {
    /// Use `stable_prefix` instead of the key descriptor's field count only
    /// when the sorter can guarantee stable ordering of ties.
    fn open_sorter(
        &mut self,
        key: Arc<KeyInfo>,
        stable_prefix: Option<NonZeroU16>,
    ) -> DbResult<Box<dyn IndexSorterCursor>>;
}

/// Engine-side cursor and output slot for the RHS of an all-at-once IN.
pub trait ValueListCursor {
    fn first(&mut self) -> DbResult<Option<&mut Mem<'static>>>;
    fn next(&mut self) -> DbResult<Option<&mut Mem<'static>>>;
}

/// A callback-scoped loan from the VM, not a SQL value or application pointer.
pub struct ValueList<'call> {
    cursor: &'call mut dyn ValueListCursor,
}

impl ValueList<'_> {
    /// Rewind. `None` denotes an empty set; `Some` may contain SQL NULL.
    pub fn first(&mut self) -> DbResult<Option<&mut Mem<'static>>> {
        self.cursor.first()
    }

    /// Advance. The previous output borrow must end before this call.
    pub fn advance(&mut self) -> DbResult<Option<&mut Mem<'static>>> {
        self.cursor.next()
    }
}

pub enum VirtualFilterArg<'call> {
    Value(&'call mut Mem<'static>),
    InList(ValueList<'call>),
}

impl<'call> VirtualFilterArg<'call> {
    /// Constructed by VInitIn/VFilter from the VM's materialized RHS cursor,
    /// never by interpreting a scalar argument as an iterator.
    pub fn in_list(cursor: &'call mut dyn ValueListCursor) -> Self {
        Self::InList(ValueList { cursor })
    }
}

/// Adapt the live xFilter argument to the API's callback-scoped value list.
pub fn with_virtual_in_argument<T>(
    host: &mut dyn VmHost,
    argument: &Mem<'static>,
    fetch: &mut crate::vdbe::VirtualInRun<'_>,
    output: &mut Mem<'static>,
    use_argument: impl FnOnce(&mut VirtualFilterArg<'_>) -> DbResult<T>,
) -> DbResult<T> {
    struct Live<'a, 'run> {
        host: &'a mut dyn VmHost,
        argument: &'a Mem<'static>,
        fetch: &'a mut crate::vdbe::VirtualInRun<'run>,
        output: &'a mut Mem<'static>,
    }
    impl Live<'_, '_> {
        fn read(&mut self, first: bool) -> DbResult<Option<&mut Mem<'static>>> {
            Ok((self.fetch)(self.host, self.argument, first, self.output)?.then_some(self.output))
        }
    }
    impl ValueListCursor for Live<'_, '_> {
        fn first(&mut self) -> DbResult<Option<&mut Mem<'static>>> {
            self.read(true)
        }
        fn next(&mut self) -> DbResult<Option<&mut Mem<'static>>> {
            self.read(false)
        }
    }
    let mut list = Live {
        host,
        argument,
        fetch,
        output,
    };
    use_argument(&mut VirtualFilterArg::in_list(&mut list))
}

pub trait VirtualFilterHost: VmHost {
    /// The argument and output loans cannot outlive this xFilter invocation.
    fn virtual_filter_with_in(
        &mut self,
        cursor: VirtualCursorId,
        index: i32,
        plan: Option<&[u8]>,
        args: &mut [VirtualFilterArg<'_>],
    ) -> DbResult<()>;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExplainMode {
    Bytecode,
    QueryPlan { include_triggers: bool },
}

pub struct ListedInstruction<'program> {
    /// Address within this program, restarting from zero for each subprogram.
    pub address: Pc,
    pub subprogram: Option<SubProgramId>,
    pub instruction: &'program Instruction,
}

#[derive(Debug, Eq, PartialEq)]
pub enum ExplainRow {
    Bytecode {
        address: Pc,
        opcode: Opcode,
        p1: i32,
        p2: i32,
        p3: i32,
        p4: Option<Vec<u8>>,
        p5: u16,
        comment: Option<Vec<u8>>,
    },
    QueryPlan {
        id: i32,
        parent: i32,
        auxiliary: i32,
        detail: Option<Vec<u8>>,
    },
}

pub trait P4Display {
    /// `None` denotes SQL NULL, not an empty textual operand.
    fn display_p4(&mut self, instruction: &Instruction) -> DbResult<Option<Vec<u8>>>;
}

/// Display a typed P4. The host resolves operands whose display depends on
/// schema objects, virtual-table identities, or optional cursor hints.
pub fn display_p4(
    instruction: &Instruction,
    resolve: impl FnOnce(&P4) -> DbResult<Option<Vec<u8>>>,
) -> DbResult<Option<Vec<u8>>> {
    use PrintfArg::{Integer, Real, Text, Unsigned};

    let mut output = sqlite3_str_new(None);
    let mut printf = PrintfContext::default();
    match &instruction.p4 {
        P4::None => return Ok(None),
        p4 @ (P4::Table(_) | P4::Index(_) | P4::VirtualTable(_) | P4::Expr(_)) => {
            return resolve(p4)
        }
        P4::Bytes(bytes) => sqlite3_str_appendall(&mut output, Some(bytes))?,
        P4::Int32(value) => {
            sqlite3_str_appendf(
                &mut output,
                b"%d",
                &[Integer(i64::from(*value))],
                &mut printf,
            )?;
        }
        P4::Collation { name, encoding } => {
            let encoding: &[u8] = match encoding {
                Encoding::Utf8 => b"8",
                Encoding::Utf16Le => b"16LE",
                Encoding::Utf16Be => b"16BE",
            };
            sqlite3_str_appendf(
                &mut output,
                b"%.18s-%s",
                &[Text(Some(name)), Text(Some(encoding))],
                &mut printf,
            )?;
        }
        P4::Function(function) | P4::FunctionCall { function, .. } => {
            sqlite3_str_appendf(
                &mut output,
                b"%s(%d)",
                &[
                    Text(Some(&function.name)),
                    Integer(i64::from(function.arity)),
                ],
                &mut printf,
            )?;
        }
        P4::KeyInfo(info) => {
            let KeyInfo::Index {
                key_fields, fields, ..
            } = info.as_ref()
            else {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "EXPLAIN KeyInfo is not an index key",
                ));
            };
            let fields = fields.get(..usize::from(*key_fields)).ok_or_else(|| {
                DbError::new(ResultCode::MISUSE, "EXPLAIN index key is missing fields")
            })?;
            sqlite3_str_appendf(
                &mut output,
                b"k(%d",
                &[Integer(i64::from(*key_fields))],
                &mut printf,
            )?;
            for field in fields {
                let name: &[u8] = match &field.collation {
                    KeyCollation::IntrinsicBinary => b"",
                    KeyCollation::Named(name) if name.as_ref() == b"BINARY" => b"B",
                    KeyCollation::Named(name) => name,
                };
                sqlite3_str_append(&mut output, b",")?;
                if field.sort.contains(SortFlags::DESC) {
                    sqlite3_str_append(&mut output, b"-")?;
                }
                if field.sort.contains(SortFlags::BIG_NULL) {
                    sqlite3_str_append(&mut output, b"N.")?;
                }
                sqlite3_str_appendall(&mut output, Some(name))?;
            }
            sqlite3_str_append(&mut output, b")")?;
        }
        P4::Value(value) => match value.as_ref() {
            Value::Text { bytes, .. } => sqlite3_str_appendall(&mut output, Some(bytes))?,
            Value::Integer(integer) | Value::IntReal(integer) => {
                sqlite3_str_appendf(&mut output, b"%lld", &[Integer(*integer)], &mut printf)?;
            }
            Value::Real(real) => {
                sqlite3_str_appendf(&mut output, b"%.16g", &[Real(*real)], &mut printf)?;
            }
            Value::Null | Value::NoChange => sqlite3_str_append(&mut output, b"NULL")?,
            Value::Blob(_) | Value::ZeroBlob(_) | Value::BlobWithZeros { .. } => {
                sqlite3_str_append(&mut output, b"(blob)")?;
            }
        },
        P4::IntArray(words) => {
            let Some((count, values)) = words.split_first() else {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "EXPLAIN P4 array lacks a count",
                ));
            };
            if *count as usize != values.len() {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "EXPLAIN P4 array has an invalid count",
                ));
            }
            for (index, &number) in values.iter().enumerate() {
                let format: &[u8] = if index == 0 { b"[%u" } else { b",%u" };
                sqlite3_str_appendf(
                    &mut output,
                    format,
                    &[Unsigned(u64::from(number))],
                    &mut printf,
                )?;
            }
            sqlite3_str_append(&mut output, b"]")?;
        }
        P4::SubProgram(_) => sqlite3_str_append(&mut output, b"program")?,
        P4::Affinities(affinities) => {
            for &affinity in affinities.iter() {
                sqlite3_str_append(&mut output, &[affinity as u8])?;
            }
        }
        P4::Subroutine(signature) => {
            sqlite3_str_appendf(
                &mut output,
                b"subrtnsig:%d,",
                &[Integer(i64::from(signature.select_id))],
                &mut printf,
            )?;
            for &affinity in signature.affinities.iter() {
                sqlite3_str_append(&mut output, &[affinity as u8])?;
            }
        }
    }
    sqlite3_str_accum_finish(output)?
        .map(|formatted| {
            let mut bytes = Vec::new();
            bytes.try_reserve_exact(formatted.len())?;
            bytes.extend_from_slice(&formatted);
            Ok(bytes)
        })
        .transpose()
}

/// An independent listing continuation. It never executes an instruction.
pub trait ProgramListing<'program>: Sized {
    fn new(program: &'program Program, mode: ExplainMode) -> DbResult<Self>;

    /// List the root first, then subprograms once each in first-reference
    /// order. EQP emits only Explain and, if enabled, trigger Init opcodes.
    fn next_opcode(&mut self) -> DbResult<Option<ListedInstruction<'program>>>;

    /// Render the next row in the selected mode, honoring interruption.
    fn next_row(
        &mut self,
        host: &dyn VmHost,
        display: &mut dyn P4Display,
    ) -> DbResult<Option<ExplainRow>>;
}

pub struct ExplainListing<'program> {
    root: &'program Program,
    mode: ExplainMode,
    position: ListingPosition,
}

pub(crate) struct ListingPosition {
    subprograms: Vec<SubProgramId>,
    program_index: usize,
    address: Pc,
}

impl ListingPosition {
    pub(crate) fn new() -> Self {
        Self {
            subprograms: Vec::new(),
            program_index: 0,
            address: Pc(0),
        }
    }

    pub(crate) fn next<'p>(
        &mut self,
        root: &Program,
        mode: ExplainMode,
        instruction_at: impl Fn(Option<SubProgramId>, Pc) -> Option<&'p Instruction>,
    ) -> DbResult<Option<ListedInstruction<'p>>> {
        let include_triggers = !matches!(
            mode,
            ExplainMode::QueryPlan {
                include_triggers: false
            }
        );
        loop {
            let subprogram = if self.program_index == 0 {
                None
            } else if !include_triggers {
                return Ok(None);
            } else {
                let Some(&id) = self.subprograms.get(self.program_index - 1) else {
                    return Ok(None);
                };
                Some(id)
            };
            let address = self.address;
            let Some(instruction) = instruction_at(subprogram, address) else {
                self.program_index += 1;
                self.address = Pc(0);
                continue;
            };
            if include_triggers {
                if let P4::SubProgram(id) = instruction.p4 {
                    if root.subprogram(id).is_none() {
                        return Err(bad_explain_subprogram());
                    }
                    if !self.subprograms.contains(&id) {
                        self.subprograms.try_reserve(1)?;
                        self.subprograms.push(id);
                    }
                }
            }
            self.address.0 += 1;
            if matches!(mode, ExplainMode::Bytecode)
                || instruction.opcode == Opcode::Explain
                || (instruction.opcode == Opcode::Init
                    && (self.program_index != 0 || address != Pc(0)))
            {
                return Ok(Some(ListedInstruction {
                    address,
                    subprogram,
                    instruction,
                }));
            }
        }
    }
}

impl<'program> ProgramListing<'program> for ExplainListing<'program> {
    fn new(program: &'program Program, mode: ExplainMode) -> DbResult<Self> {
        Ok(Self {
            root: program,
            mode,
            position: ListingPosition::new(),
        })
    }

    fn next_opcode(&mut self) -> DbResult<Option<ListedInstruction<'program>>> {
        self.position
            .next(self.root, self.mode, |program, address| {
                match program {
                    None => self.root,
                    Some(id) => &self.root.subprogram(id)?.program,
                }
                .instruction(address)
            })
    }

    fn next_row(
        &mut self,
        host: &dyn VmHost,
        display: &mut dyn P4Display,
    ) -> DbResult<Option<ExplainRow>> {
        let Some(ListedInstruction {
            address,
            instruction,
            ..
        }) = self.next_opcode()?
        else {
            return Ok(None);
        };
        if host.interrupt_flag().load() {
            return Err(DbError::new(ResultCode::INTERRUPT, "interrupted"));
        }
        let p4 = display.display_p4(instruction)?;
        let (p1, p2, p3) = (
            instruction.p1.as_i32()?,
            instruction.p2.as_i32()?,
            instruction.p3.as_i32()?,
        );
        Ok(Some(match self.mode {
            ExplainMode::Bytecode => ExplainRow::Bytecode {
                address,
                opcode: instruction.opcode,
                p1,
                p2,
                p3,
                p4,
                p5: instruction.p5,
                comment: None,
            },
            ExplainMode::QueryPlan { .. } => ExplainRow::QueryPlan {
                id: p1,
                parent: p2,
                auxiliary: p3,
                detail: p4,
            },
        }))
    }
}

fn bad_explain_subprogram() -> DbError {
    DbError::new(ResultCode::MISUSE, "invalid EXPLAIN subprogram reference")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum ColumnNameSlot {
    Name = 0,
    DeclaredType = 1,
    Database = 2,
    Table = 3,
    Column = 4,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u16)]
pub enum HaltConstraint {
    NotNull = 1,
    Unique = 2,
    Check = 3,
    ForeignKey = 4,
}

impl HaltConstraint {
    pub const fn from_p5(p5: u16) -> Option<Self> {
        match p5 {
            1 => Some(Self::NotNull),
            2 => Some(Self::Unique),
            3 => Some(Self::Check),
            4 => Some(Self::ForeignKey),
            _ => None,
        }
    }
}

pub const fn join_i32(low: i32, high: i32) -> i64 {
    ((high as i64) << 32) | ((low as u32) as i64)
}

pub const fn split_i64(value: i64) -> (i32, i32) {
    (value as i32, (value >> 32) as i32)
}

/// Decode the signed, big-endian widths used by integer serial types 1–6.
/// An exact-size array makes it impossible to read beyond the field.
pub const fn one_byte_int([a]: [u8; 1]) -> i64 {
    (a as i8) as i64
}

pub const fn two_byte_int(bytes: [u8; 2]) -> i64 {
    i16::from_be_bytes(bytes) as i64
}

pub const fn three_byte_int([a, b, c]: [u8; 3]) -> i64 {
    (i32::from_be_bytes([a, b, c, 0]) >> 8) as i64
}

pub const fn four_byte_int(bytes: [u8; 4]) -> i64 {
    i32::from_be_bytes(bytes) as i64
}

pub const fn four_byte_uint(bytes: [u8; 4]) -> u32 {
    u32::from_be_bytes(bytes)
}

pub const fn four_byte_u64(bytes: [u8; 4]) -> u64 {
    four_byte_uint(bytes) as u64
}

pub const fn six_byte_int([a, b, c, d, e, f]: [u8; 6]) -> i64 {
    i64::from_be_bytes([a, b, c, d, e, f, 0, 0]) >> 16
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_codegen_keeps_packed_literals_and_call_site_arity() {
        let mut builder = ProgramBuilder::new(ProgramLayout {
            registers: 3,
            ..ProgramLayout::default()
        });
        let literal = builder
            .emit_int64(i64::MIN + 0xffff_ffff, Register(1))
            .unwrap();
        let real = builder.emit_real(-0.0, Register(2)).unwrap();
        let function = Arc::new(FuncDef::disabled(
            Arc::from(&b"variadic"[..]),
            -1,
            Encoding::Utf8,
        ));
        let call = builder
            .emit_scalar_call(
                Arc::clone(&function),
                2,
                1 << 31,
                Some(Register(1)),
                Register(3),
                NameFlags::IS_CHECK.union(NameFlags::FROM_DDL),
            )
            .unwrap();
        assert_eq!(
            builder
                .emit_scalar_call(function, 1, 0, None, Register(3), NameFlags::default())
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        let program = builder.finish().unwrap();
        assert_eq!(program.instructions().len(), 3);
        assert_eq!(
            program.instruction(literal).unwrap().packed_bits().unwrap() as i64,
            i64::MIN + 0xffff_ffff
        );
        assert_eq!(
            program.instruction(real).unwrap().packed_bits().unwrap(),
            (-0.0f64).to_bits()
        );
        let op = program.instruction(call).unwrap();
        assert_eq!(op.opcode, Opcode::PureFunc);
        assert_eq!(op.p5, NameFlags::IS_CHECK.0 as u16);
        assert_eq!(op.p1, Operand::Int(i32::MIN));
        assert!(matches!(op.p4, P4::FunctionCall { argc: 2, .. }));
        assert_eq!(
            display_p4(op, |_| panic!("scalar operand needs no host"))
                .unwrap()
                .as_deref(),
            Some(&b"variadic(-1)"[..])
        );
    }

    #[test]
    fn parse_schema_marks_every_database_but_never_locks_temp() {
        let mut builder = ProgramBuilder::new(ProgramLayout::default());
        let other = DbId::new(2).unwrap();
        let attached = [(DbId::MAIN, true), (DbId::TEMP, true), (other, false)];
        let filter = Arc::from(&b"tbl_name='t'"[..]);
        assert_eq!(
            builder
                .emit_parse_schema(other, Some(filter), 2, attached)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(builder.next_pc(), Pc(0));
        assert!(builder.metadata.databases.is_empty());
        let addr = builder.emit_parse_schema(other, None, 2, attached).unwrap();
        let program = builder.finish().unwrap();
        let op = program.instruction(addr).unwrap();
        assert_eq!(op.opcode, Opcode::ParseSchema);
        assert_eq!(op.p1, Operand::Database(other));
        assert_eq!(op.p5, 2);
        for (db, _) in attached {
            assert!(program.metadata().databases.test(db));
            assert_eq!(program.metadata().lock_mask.test(db), db == DbId::MAIN);
        }
    }

    #[test]
    fn explain_lists_subprograms_in_first_reference_order_without_repeating_cycles() {
        fn builder() -> ProgramBuilder {
            let mut builder = ProgramBuilder::new(ProgramLayout {
                registers: 1,
                ..ProgramLayout::default()
            });
            builder
                .emit(Instruction::new(Opcode::Init, 0, 0, 0))
                .unwrap();
            builder
        }

        fn call(builder: &mut ProgramBuilder, id: u32) {
            let mut op = Instruction::new(Opcode::Program, 0, 0, 1);
            op.p4 = P4::SubProgram(SubProgramId(id));
            builder.emit(op).unwrap();
        }

        let mut root = builder();
        call(&mut root, 1);
        call(&mut root, 0);
        call(&mut root, 1);
        root.emit(Instruction::new(Opcode::Explain, 4, 0, 0))
            .unwrap();
        for target in [None, Some(2), Some(2)] {
            let mut child = builder();
            if let Some(target) = target {
                call(&mut child, target);
            }
            root.add_subprogram(SubProgram {
                program: Arc::new(child.finish_subprogram().unwrap()),
                trigger: None,
            })
            .unwrap();
        }
        let root = root.finish().unwrap();
        let collect = |mode| {
            let mut listing = ExplainListing::new(&root, mode).unwrap();
            std::iter::from_fn(|| listing.next_opcode().unwrap())
                .map(|op| {
                    (
                        op.subprogram.map(|id| id.0),
                        op.address.0,
                        op.instruction.opcode,
                    )
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(
            collect(ExplainMode::Bytecode),
            [
                (None, 0, Opcode::Init),
                (None, 1, Opcode::Program),
                (None, 2, Opcode::Program),
                (None, 3, Opcode::Program),
                (None, 4, Opcode::Explain),
                (Some(1), 0, Opcode::Init),
                (Some(1), 1, Opcode::Program),
                (Some(0), 0, Opcode::Init),
                (Some(2), 0, Opcode::Init),
                (Some(2), 1, Opcode::Program),
            ]
        );
        assert_eq!(
            collect(ExplainMode::QueryPlan {
                include_triggers: false
            }),
            [(None, 4, Opcode::Explain)]
        );
        assert_eq!(
            collect(ExplainMode::QueryPlan {
                include_triggers: true
            }),
            [
                (None, 4, Opcode::Explain),
                (Some(1), 0, Opcode::Init),
                (Some(0), 0, Opcode::Init),
                (Some(2), 0, Opcode::Init),
            ]
        );
    }

    #[test]
    fn explain_p4_renders_sort_modifiers_and_preserves_invalid_text_bytes() {
        use core::sqliteint::KeyField;

        let mut op = Instruction::new(Opcode::OpenRead, 0, 0, 0);
        op.p4 = P4::KeyInfo(Arc::new(KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 2,
            fields: vec![
                KeyField {
                    collation: KeyCollation::Named(Box::from(&b"BINARY"[..])),
                    sort: SortFlags::DESC.union(SortFlags::BIG_NULL),
                },
                KeyField {
                    collation: KeyCollation::Named(Box::from(&b"\xFF"[..])),
                    sort: SortFlags::default(),
                },
                KeyField {
                    collation: KeyCollation::IntrinsicBinary,
                    sort: SortFlags::default(),
                },
            ],
        }));
        let render = |op: &Instruction| display_p4(op, |_| panic!("key descriptor needs no host"));
        assert_eq!(
            render(&op).unwrap().as_deref(),
            Some(&b"k(2,-N.B,\xFF)"[..])
        );
        op.p4 = P4::IntArray(Arc::from([2, 0, u32::MAX]));
        assert_eq!(
            render(&op).unwrap().as_deref(),
            Some(&b"[0,4294967295]"[..])
        );
        op.p4 = P4::IntArray(Arc::from([2, 0]));
        assert_eq!(render(&op).unwrap_err().code, ResultCode::MISUSE);
    }

    #[test]
    fn packed_instruction_words_do_not_sign_extend_the_low_word() {
        for value in [i64::MIN, -1, 0, 0x1234_5678_89ab_cdef, i64::MAX] {
            let (low, high) = split_i64(value);
            assert_eq!(join_i32(low, high), value);
        }
        assert_eq!(join_i32(-1, 0), 4_294_967_295);
    }

    #[test]
    fn exact_width_decoders_extend_only_the_sign_bit() {
        assert_eq!(three_byte_int([0x80, 0, 0]), -8_388_608);
        assert_eq!(three_byte_int([0x7f, 0xff, 0xff]), 8_388_607);
        assert_eq!(six_byte_int([0x80, 0, 0, 0, 0, 0]), -(1 << 47));
        assert_eq!(six_byte_int([0xff, 0xff, 0xff, 0xff, 0xff, 0xfe]), -2);
        assert_eq!(four_byte_int([0xff; 4]), -1);
        assert_eq!(four_byte_u64([0xff; 4]), 4_294_967_295);
    }

    #[test]
    fn filter_in_list_distinguishes_null_end_and_cursor_error() {
        struct Cursor {
            step: u8,
            output: Mem<'static>,
        }

        impl ValueListCursor for Cursor {
            fn first(&mut self) -> DbResult<Option<&mut Mem<'static>>> {
                self.step = 0;
                self.output.set_null();
                Ok(Some(&mut self.output))
            }

            fn next(&mut self) -> DbResult<Option<&mut Mem<'static>>> {
                self.step += 1;
                match self.step {
                    1 => {
                        self.output.set_int64(42);
                        Ok(Some(&mut self.output))
                    }
                    2 => Ok(None),
                    _ => Err(DbError::new(ResultCode::CORRUPT, "invalid IN cursor")),
                }
            }
        }

        let mut rhs = Cursor {
            step: 0,
            output: Mem::default(),
        };
        let mut scalar = Mem::default();
        let mut args = [
            VirtualFilterArg::Value(&mut scalar),
            VirtualFilterArg::in_list(&mut rhs),
        ];
        let [VirtualFilterArg::Value(scalar), VirtualFilterArg::InList(list)] = &mut args else {
            panic!("expected a scalar and an IN list")
        };
        assert!(scalar.is_null());
        assert!(list.first().unwrap().unwrap().is_null());
        assert_eq!(list.advance().unwrap().unwrap().int_value(), 42);
        assert!(list.advance().unwrap().is_none());
        assert_eq!(list.advance().err().unwrap().code, ResultCode::CORRUPT);
        assert!(list.first().unwrap().unwrap().is_null());
    }
}
