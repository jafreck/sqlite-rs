//! Register, expression and record instructions (`vdbe.c` lines 1426-3975).

use std::{cmp::Ordering, ops::Range};

use core::sqliteint::{
    Affinity, ColumnFlags, ColumnType, DbError, DbResult, Encoding, IntegerParse, KeyCollation,
    KeyInfo, Pc, Register, ResultCode, SortFlags, TableFlags, Value, OPFLAG_BYTELENARG,
    OPFLAG_PERMUTE, OPFLAG_TYPEOFARG, SQLITE_AFF_MASK, SQLITE_JUMPIFNULL, SQLITE_NULLEQ,
};
use core::sqlitelimit::SQLITE_MAX_LENGTH;
use core::util::{atoi64, get_varint32, put_varint, varint_len};
use core::vdbemem::{real_same_as_int, real_to_i64, Mem, ValueRef};
use storage::btree::page::sqlite3_btree_cursor_has_moved;

use crate::exec::helpers::{
    apply_affinity, move_deephemeralized, numeric_type, out2_prerelease, vdbe_column_from_overflow,
    vdbe_mem_type_name, Numeric, OverflowColumn,
};
use crate::opcodes::Opcode;
use crate::program::{invalid, Instruction, Operand, P4};
use crate::vdbe::{
    register_index, unsupported, BtreeSource, CachedColumn, ColumnCache, CursorSlot, Flow,
    VmCursor, VmHost, VmState,
};
use crate::vdbeaux::part_02::{
    blob_compare, compare_collated_text, int_float_compare, serial_get, serial_type_len, BlobBytes,
    EncodedText,
};

use super::sorter_index_schema::{finish_seek, with_index_ops};

const INTREAL_RANGE: Range<i64> = -(1 << 47)..(1 << 47);
const MAX_RECORD_HEADER: u32 = 98_307;
const CONSTRAINT_DATATYPE: ResultCode = ResultCode(ResultCode::CONSTRAINT.0 | (12 << 8));

pub(crate) const fn handles(opcode: Opcode) -> bool {
    use Opcode::*;
    matches!(
        opcode,
        Integer
            | Int64
            | Real
            | String8
            | String
            | BeginSubrtn
            | Null
            | SoftNull
            | Blob
            | Variable
            | Move
            | Copy
            | SCopy
            | IntCopy
            | FkCheck
            | ResultRow
            | Concat
            | Add
            | Subtract
            | Multiply
            | Divide
            | Remainder
            | CollSeq
            | BitAnd
            | BitOr
            | ShiftLeft
            | ShiftRight
            | AddImm
            | MustBeInt
            | RealAffinity
            | Cast
            | Eq
            | Ne
            | Lt
            | Le
            | Gt
            | Ge
            | ElseEq
            | Permutation
            | Compare
            | Jump
            | And
            | Or
            | IsTrue
            | Not
            | BitNot
            | Once
            | If
            | IfNot
            | IsNull
            | IsType
            | ZeroOrNull
            | NotNull
            | IfNullRow
            | Column
            | TypeCheck
            | Affinity
            | MakeRecord
    )
}

pub(crate) fn run(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    use Opcode::*;
    match op.opcode {
        Integer => {
            let value = i64::from(op.p1.as_i32()?);
            out2_prerelease(vm, op)?.set_int64(value);
        }
        Int64 => {
            let value = op.packed_bits()? as i64;
            out2_prerelease(vm, op)?.set_int64(value);
        }
        Real => vm
            .register_mut(op.p2.as_register()?)?
            .set_double(f64::from_bits(op.packed_bits()?)),
        String8 | String => string(vm, op, host)?,
        Blob => blob(vm, op, host.register_encoding())?,
        Null | BeginSubrtn => {
            let (frame, _) = vm.register_frame_mut();
            let first = index(op.p2, frame.registers)?;
            let last = if op.p3.as_i32()? > op.p2.as_i32()? {
                index(op.p3, frame.registers)?
            } else {
                first
            };
            for value in &mut frame.registers[first..=last] {
                if op.p1.as_i32()? == 0 {
                    value.set_null();
                } else {
                    value.set_cleared_null();
                }
            }
        }
        SoftNull => {
            let cell = vm.register_mut(op.p1.as_register()?)?;
            if matches!(cell.value_ref(), Ok(ValueRef::Blob { .. }))
                && cell.callback_value().borrowed_blob().is_none()
            {
                // The implicit-zero flag becomes the no-change marker on NULL.
                // Zero-tail BLOBs own or share their bytes; SCopy keeps its share.
                let subtype = cell.subtype();
                keep_bind(cell, |cell| cell.set_no_change());
                cell.set_subtype(subtype);
            } else {
                cell.soft_null();
            }
        }
        Variable => {
            let (frame, bindings) = vm.register_frame_mut();
            let input = index(op.p1, bindings)?;
            let out = index(op.p2, frame.registers)?;
            let parameter = &mut bindings[input];
            if parameter.too_big()
                || byte_size(parameter.value_ref()?) > frame.registers[out].length_limit() as u64
            {
                return Err(too_big());
            }
            frame.registers[out].copy_shared_from(parameter)?;
            frame.registers[out].mark_from_bind();
        }
        Move | Copy | SCopy | IntCopy => transfer(vm, op)?,
        FkCheck => vm.check_immediate_fk()?,
        ResultRow => {
            if host
                .connection_memory()
                .is_some_and(|memory| memory.malloc_failed())
            {
                return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
            }
            return Ok(Flow::Row {
                first: op.p1.as_register()?,
                width: count(op.p2)? as u32,
            });
        }
        Concat => concat(vm, op, host)?,
        Add | Subtract | Multiply | Divide | Remainder => arithmetic(vm, op)?,
        BitAnd | BitOr | ShiftLeft | ShiftRight => bitwise(vm, op)?,
        CollSeq => {
            if !matches!(op.p4, P4::Collation { .. }) {
                return Err(invalid("CollSeq P4 must be a collation"));
            }
            // Function opcodes look up the preceding CollSeq instruction.
            if op.p1.as_i32()? != 0 {
                vm.register_mut(op.p1.as_register()?)?.set_int64(0);
            }
        }
        AddImm => {
            let value = vm.register_mut(op.p1.as_register()?)?;
            let sum = value.int_value().wrapping_add(i64::from(op.p2.as_i32()?));
            keep_bind(value, |cell| cell.set_int64(sum));
        }
        MustBeInt => return must_be_int(vm, op, host.register_encoding()),
        RealAffinity => {
            let value = vm.register_mut(op.p1.as_register()?)?;
            if matches!(
                value.value_ref()?,
                ValueRef::Integer(_) | ValueRef::IntReal(_)
            ) {
                value.realify()?;
            }
        }
        Cast => {
            use core::sqliteint::Affinity;

            let kind = affinity_code(op.p2.as_i32()?)?;
            if !matches!(
                kind,
                Affinity::Blob
                    | Affinity::Text
                    | Affinity::Numeric
                    | Affinity::Integer
                    | Affinity::Real
            ) {
                return Err(invalid("invalid Cast affinity"));
            }
            let value = vm.register_mut(op.p1.as_register()?)?;
            value.expand_blob()?;
            value.cast(kind, host.register_encoding())?;
        }
        Eq | Ne | Lt | Le | Gt | Ge => return scalar_compare(vm, op, host),
        ElseEq => return branch(op, *vm.comparison_mut() == Some(Ordering::Equal)),
        Permutation => {
            if !matches!(op.p4, P4::IntArray(_))
                || !vm
                    .active_instruction(Pc(vm.active_pc().0 + 1))
                    .is_some_and(|next| {
                        next.opcode == Compare && next.p5 & u16::from(OPFLAG_PERMUTE) != 0
                    })
            {
                return Err(invalid("Permutation must precede a permuted Compare"));
            }
        }
        Compare => vector_compare(vm, op, host)?,
        Jump => {
            let target = match vm
                .comparison_mut()
                .ok_or_else(|| invalid("Jump without Compare"))?
            {
                Ordering::Less => op.p1,
                Ordering::Equal => op.p2,
                Ordering::Greater => op.p3,
            };
            return Ok(Flow::Jump(target.as_address()?));
        }
        And | Or => {
            let left = truth(vm, op.p1)?;
            let right = truth(vm, op.p2)?;
            let decisive = op.opcode == Or;
            let result = if left == Some(decisive) || right == Some(decisive) {
                Some(decisive)
            } else {
                left.zip(right).map(|_| !decisive)
            };
            keep_bind(vm.register_mut(op.p3.as_register()?)?, |cell| {
                set_integer(cell, result.map(i64::from));
            });
        }
        IsTrue => {
            let fallback = op.p3.as_i32()?;
            let invert = int_p4(op)?;
            if !(0..=1).contains(&fallback) || !(0..=1).contains(&invert) {
                return Err(invalid("IsTrue requires boolean flags"));
            }
            let result = truth(vm, op.p1)?.map_or(fallback, i32::from) ^ invert;
            vm.register_mut(op.p2.as_register()?)?
                .set_int64(i64::from(result));
        }
        Not => {
            let result = truth(vm, op.p1)?.map(|value| i64::from(!value));
            set_integer(vm.register_mut(op.p2.as_register()?)?, result);
        }
        BitNot => {
            let dest = op.p2.as_register()?;
            vm.register_mut(dest)?.set_null();
            let value = vm.register(op.p1.as_register()?)?;
            if !value.is_null() {
                let inverted = !value.int_value();
                vm.register_mut(dest)?.set_int64(inverted);
            }
        }
        Once => return once(vm, op),
        If | IfNot => {
            let taken = truth(vm, op.p1)?
                .map(|value| value == (op.opcode == If))
                .unwrap_or(op.p3.as_i32()? != 0);
            return branch(op, taken);
        }
        IsNull | NotNull => {
            return branch(
                op,
                vm.register(op.p1.as_register()?)?.is_null() == (op.opcode == IsNull),
            );
        }
        IsType => return is_type(vm, op),
        ZeroOrNull => {
            let null = vm.register(op.p1.as_register()?)?.is_null()
                || vm.register(op.p3.as_register()?)?.is_null();
            set_integer(vm.register_mut(op.p2.as_register()?)?, (!null).then_some(0));
        }
        IfNullRow => {
            if vm
                .cursor_slot(op.p1.as_cursor()?)?
                .as_ref()
                .is_some_and(|slot| slot.null_row)
            {
                if op.p3.as_i32()? > 0 {
                    vm.register_mut(op.p3.as_register()?)?.set_null();
                }
                return branch(op, true);
            }
        }
        Column => return column(vm, op, host),
        TypeCheck => type_check(vm, op, host)?,
        Affinity => {
            let (frame, _) = vm.register_frame_mut();
            let fields = span(op.p1, count(op.p2)?, frame.registers)?;
            apply_affinities(
                &mut frame.registers[fields],
                &op.p4,
                host.register_encoding(),
                RealStorage::Affinity(op.p5 != 0),
            )?;
        }
        MakeRecord => make_record(vm, op, host.register_encoding())?,
        other => return Err(unsupported(other)),
    }
    Ok(Flow::Next)
}

fn branch(op: &Instruction, taken: bool) -> DbResult<Flow> {
    if taken {
        Ok(Flow::Jump(op.p2.as_address()?))
    } else {
        Ok(Flow::Next)
    }
}

fn index(operand: Operand, registers: &[Mem<'_>]) -> DbResult<usize> {
    register_index(operand.as_register()?, registers.len())
}

fn count(operand: Operand) -> DbResult<usize> {
    usize::try_from(operand.as_i32()?).map_err(|_| invalid("negative opcode count"))
}

fn span(operand: Operand, width: usize, registers: &[Mem<'_>]) -> DbResult<Range<usize>> {
    let start = index(operand, registers)?;
    let end = start
        .checked_add(width)
        .filter(|&end| width > 0 && end <= registers.len())
        .ok_or_else(|| invalid("invalid register range"))?;
    Ok(start..end)
}

fn int_p4(op: &Instruction) -> DbResult<i32> {
    match op.p4 {
        P4::Int32(value) => Ok(value),
        _ => Err(invalid("expected an integer P4")),
    }
}

fn too_big() -> DbError {
    DbError::new(ResultCode::TOOBIG, "string or blob too big")
}

fn bytes_copy(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn byte_size(value: ValueRef<'_>) -> u64 {
    match value {
        ValueRef::Text(bytes, _) => bytes.len() as u64,
        ValueRef::Blob {
            prefix, zero_tail, ..
        } => (prefix.len() as u64).saturating_add(zero_tail),
        _ => 0,
    }
}

fn string(vm: &mut VmState, op: &Instruction, host: &dyn VmHost) -> DbResult<()> {
    let P4::Bytes(literal) = &op.p4 else {
        return Err(invalid("String requires byte data"));
    };
    let encoding = host.register_encoding();
    let dest = op.p2.as_register()?;
    let blob_mode = if op.p3.as_i32()? > 0 {
        let control = vm
            .register(op.p3.as_register()?)?
            .as_integer()
            .ok_or_else(|| invalid("String blob control is not an integer"))?;
        control == i64::from(op.p5)
    } else {
        false
    };
    let bytes = if op.opcode == Opcode::String8 {
        let len = literal
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(literal.len());
        let limit = vm.register(dest)?.length_limit();
        let mut specialized = op.clone();
        specialized.p1 = Operand::Int(i32::try_from(len).map_err(|_| too_big())?);
        vm.rewrite_active_instruction(specialized.clone())?;
        if len > limit {
            return Err(too_big());
        }
        if encoding != Encoding::Utf8 {
            let mut cell = host.make_cell();
            cell.set_value(Value::Text {
                bytes: bytes_copy(&literal[..len])?,
                encoding: Encoding::Utf8,
            });
            cell.change_encoding(encoding)?;
            let Value::Text { bytes, .. } = cell.into_value()? else {
                return Err(invalid("literal encoding conversion lost its text value"));
            };
            specialized.p1 = Operand::Int(i32::try_from(bytes.len()).map_err(|_| too_big())?);
            specialized.p4 = P4::Bytes(bytes.into());
            if count(specialized.p1)? > limit {
                vm.rewrite_active_instruction(specialized)?;
                return Err(too_big());
            }
        }
        let P4::Bytes(bytes) = &specialized.p4 else {
            unreachable!()
        };
        let bytes = bytes_copy(&bytes[..count(specialized.p1)?])?;
        specialized.opcode = Opcode::String;
        vm.rewrite_active_instruction(specialized)?;
        bytes
    } else {
        bytes_copy(
            literal
                .get(..count(op.p1)?)
                .ok_or_else(|| invalid("invalid String length"))?,
        )?
    };
    let value = vm.register_mut(dest)?;
    if blob_mode {
        value.set_value(Value::Blob(bytes));
        value.change_encoding(encoding)?;
    } else {
        value.set_value(Value::Text { bytes, encoding });
        value.nul_terminate()?;
    }
    Ok(())
}

fn blob(vm: &mut VmState, op: &Instruction, encoding: Encoding) -> DbResult<()> {
    let value = vm.register_mut(op.p2.as_register()?)?;
    let len = op.p1.as_i32()?;
    if len > SQLITE_MAX_LENGTH {
        return Err(too_big());
    }
    match &op.p4 {
        P4::None => {
            value.set_zero_blob(i64::from(len));
            value.expand_blob()?;
        }
        P4::Bytes(bytes) => {
            let len = usize::try_from(len).map_err(|_| invalid("negative Blob length"))?;
            let bytes = bytes
                .get(..len)
                .ok_or_else(|| invalid("invalid Blob length"))?;
            if len > value.length_limit() {
                // OP_Blob ignores the literal setter's length error at runtime.
                value.set_null();
            } else {
                value.set_value(Value::Blob(bytes_copy(bytes)?));
            }
        }
        _ => return Err(invalid("Blob requires byte data or an absent P4")),
    }
    value.change_encoding(encoding)
}

fn transfer(vm: &mut VmState, op: &Instruction) -> DbResult<()> {
    let (frame, _) = vm.register_frame_mut();
    let cells = frame.registers;
    let width = match op.opcode {
        Opcode::Move => count(op.p3)?,
        Opcode::Copy => count(op.p3)? + 1,
        _ => 1,
    };
    let source = span(op.p1, width, cells)?;
    let dest = span(op.p2, width, cells)?;
    if source.start == dest.start
        || (op.opcode == Opcode::Move && source.start < dest.end && dest.start < source.end)
    {
        return Err(invalid("overlapping register transfer"));
    }
    for (input, output) in source.zip(dest) {
        let (src, dst) = if input < output {
            let (before, after) = cells.split_at_mut(output);
            (&mut before[input], &mut after[0])
        } else {
            let (before, after) = cells.split_at_mut(input);
            (&mut after[0], &mut before[output])
        };
        match op.opcode {
            Opcode::Move => move_deephemeralized(dst, src),
            Opcode::Copy => {
                dst.copy_from(src)?;
                if op.p5 & 2 != 0 {
                    dst.set_subtype(None);
                }
            }
            Opcode::SCopy => dst.copy_shared_from(src)?,
            Opcode::IntCopy => dst.set_int64(
                src.as_integer()
                    .ok_or_else(|| invalid("IntCopy requires an integer"))?,
            ),
            _ => unreachable!(),
        }
    }
    Ok(())
}

fn set_integer(dest: &mut Mem<'_>, value: Option<i64>) {
    match value {
        Some(value) => dest.set_int64(value),
        None => dest.set_null(),
    }
}

// MemSetTypeFlag leaves the parameter-origin bit intact.
fn keep_bind(cell: &mut Mem<'_>, change_type: impl FnOnce(&mut Mem<'_>)) {
    let was_bound = cell.is_from_bind();
    change_type(cell);
    if was_bound {
        cell.mark_from_bind();
    }
}

fn truth(vm: &mut VmState, operand: Operand) -> DbResult<Option<bool>> {
    vm.register_mut(operand.as_register()?)?.boolean_value(None)
}

fn concat(vm: &mut VmState, op: &Instruction, host: &dyn VmHost) -> DbResult<()> {
    let (l, r, dest) = (
        op.p2.as_register()?,
        op.p1.as_register()?,
        op.p3.as_register()?,
    );
    if r == dest {
        return Err(invalid("Concat output aliases its right operand"));
    }
    if vm.register(l)?.is_null() || vm.register(r)?.is_null() {
        vm.register_mut(dest)?.set_null();
        return Ok(());
    }
    let encoding = host.register_encoding();
    let mut rendered_left = host.make_cell();
    let mut rendered_right = host.make_cell();
    let mut render = |reg, rendered: &mut Mem<'static>| {
        let value = vm.register_mut(reg)?;
        if value.cached_text().is_some() {
            return Ok(());
        }
        match value.value_ref()? {
            ValueRef::Integer(_) | ValueRef::IntReal(_) | ValueRef::Real(_) => {
                rendered.copy_from(value)?;
                rendered.stringify(encoding, true)?;
                clear_translated_bind(value, encoding)
            }
            _ => value.expand_blob(),
        }
    };
    render(r, &mut rendered_right)?;
    render(l, &mut rendered_left)?;
    let left = concat_bytes(vm.register(l)?, &rendered_left)?;
    let right = concat_bytes(vm.register(r)?, &rendered_right)?;
    let limit = vm.register(dest)?.length_limit();
    let len = left
        .len()
        .checked_add(right.len())
        .filter(|&len| len <= limit && len <= i32::MAX as usize - 2)
        .ok_or_else(too_big)?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(len)?;
    bytes.extend_from_slice(left);
    bytes.extend_from_slice(right);
    if encoding != Encoding::Utf8 {
        bytes.truncate(len & !1);
    }
    let out = vm.register_mut(dest)?;
    keep_bind(out, |cell| cell.set_value(Value::Text { bytes, encoding }));
    out.nul_terminate()
}

fn clear_translated_bind(cell: &mut Mem<'_>, encoding: Encoding) -> DbResult<()> {
    if encoding == Encoding::Utf8 || !cell.is_from_bind() {
        return Ok(());
    }
    let subtype = cell.subtype();
    match cell.value_ref()? {
        ValueRef::Integer(n) => cell.set_int64(n),
        ValueRef::IntReal(n) => cell.set_int_real(n),
        ValueRef::Real(n) => cell.set_double(n),
        _ => return Ok(()),
    }
    cell.set_subtype(subtype);
    Ok(())
}

fn concat_bytes<'a>(input: &'a Mem<'_>, rendered: &'a Mem<'_>) -> DbResult<&'a [u8]> {
    if let Some((bytes, _)) = input.cached_text() {
        return Ok(bytes);
    }
    match input.value_ref()? {
        ValueRef::Blob { prefix: bytes, .. } => Ok(bytes),
        _ => match rendered.value_ref()? {
            ValueRef::Text(bytes, _) => Ok(bytes),
            _ => Err(invalid("Concat operand did not yield bytes")),
        },
    }
}

fn arithmetic_integer(value: &mut Mem<'_>) -> DbResult<Option<i64>> {
    Ok(match numeric_type(value)? {
        Numeric::Integer(value) => Some(value),
        _ => None,
    })
}

fn arithmetic(vm: &mut VmState, op: &Instruction) -> DbResult<()> {
    use Opcode::*;
    let (l, r) = (op.p2.as_register()?, op.p1.as_register()?);
    let dest = op.p3.as_register()?;
    if vm.register(l)?.is_null() || vm.register(r)?.is_null() {
        vm.register_mut(dest)?.set_null();
        return Ok(());
    }
    let right = arithmetic_integer(vm.register_mut(r)?)?;
    let left = arithmetic_integer(vm.register_mut(l)?)?;
    if let (Some(left), Some(right)) = (left, right) {
        if right == 0 && matches!(op.opcode, Divide | Remainder) {
            vm.register_mut(dest)?.set_null();
            return Ok(());
        }
        let integer = match op.opcode {
            Add => left.checked_add(right),
            Subtract => left.checked_sub(right),
            Multiply => left.checked_mul(right),
            Divide => left.checked_div(right),
            Remainder => Some(left % if right == -1 { 1 } else { right }),
            _ => unreachable!(),
        };
        if let Some(integer) = integer {
            keep_bind(vm.register_mut(dest)?, |cell| cell.set_int64(integer));
            return Ok(());
        }
    }
    let result = if op.opcode == Remainder {
        let right = vm.register(r)?.int_value();
        let left = vm.register(l)?.int_value();
        if right == 0 {
            f64::NAN
        } else {
            (left % if right == -1 { 1 } else { right }) as f64
        }
    } else {
        let right = vm.register_mut(r)?.real_value()?;
        let left = vm.register_mut(l)?.real_value()?;
        match op.opcode {
            Add => left + right,
            Subtract => left - right,
            Multiply => left * right,
            Divide if right == 0.0 => f64::NAN,
            Divide => left / right,
            _ => unreachable!(),
        }
    };
    let out = vm.register_mut(dest)?;
    if result.is_nan() {
        out.set_null();
    } else {
        keep_bind(out, |cell| cell.set_double(result));
    }
    Ok(())
}

fn bitwise(vm: &mut VmState, op: &Instruction) -> DbResult<()> {
    use Opcode::*;
    let left = vm.register(op.p2.as_register()?)?;
    let right = vm.register(op.p1.as_register()?)?;
    let result = if left.is_null() || right.is_null() {
        None
    } else {
        let (left, right) = (left.int_value(), right.int_value());
        Some(match op.opcode {
            BitAnd => left & right,
            BitOr => left | right,
            ShiftLeft | ShiftRight => {
                let shift_left = (op.opcode == ShiftLeft) != (right < 0);
                match (shift_left, right.unsigned_abs()) {
                    (true, n @ 0..=63) => left << n,
                    (false, n @ 0..=63) => left >> n,
                    (false, _) if left < 0 => -1,
                    _ => 0,
                }
            }
            _ => unreachable!(),
        })
    };
    let out = vm.register_mut(op.p3.as_register()?)?;
    if let Some(result) = result {
        keep_bind(out, |cell| cell.set_int64(result));
    } else {
        out.set_null();
    }
    Ok(())
}

fn must_be_int(vm: &mut VmState, op: &Instruction, encoding: Encoding) -> DbResult<Flow> {
    let value = vm.register_mut(op.p1.as_register()?)?;
    let integer = if let ValueRef::Real(real) = value.value_ref()? {
        let int = real_to_i64(real);
        (real >= i64::MIN as f64 && real < -(i64::MIN as f64) && int as f64 == real).then_some(int)
    } else {
        apply_affinity(value, Affinity::Numeric, encoding)?;
        value.as_integer()
    };
    if let Some(int) = integer {
        keep_bind(value, |cell| cell.set_int64(int));
        Ok(Flow::Next)
    } else if op.p2.as_i32()? == 0 {
        Err(DbError::new(ResultCode::MISMATCH, "datatype mismatch"))
    } else {
        branch(op, true)
    }
}

fn once(vm: &mut VmState, op: &Instruction) -> DbResult<Flow> {
    let init = vm
        .active_instruction(Pc(0))
        .filter(|init| init.opcode == Opcode::Init)
        .ok_or_else(|| invalid("Once requires an Init instruction"))?;
    if if vm.is_root_frame() {
        op.p1 == init.p1
    } else {
        vm.has_active_instruction_rewrite()
    } {
        return branch(op, true);
    }
    let mut updated = op.clone();
    updated.p1 = init.p1;
    vm.rewrite_active_instruction(updated)?;
    Ok(Flow::Next)
}

fn scalar_compare(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let left = op.p3.as_register()?;
    let right = op.p1.as_register()?;
    let lval = vm.register(left)?;
    let rval = vm.register(right)?;
    let fast_int = lval.as_integer().zip(rval.as_integer());
    let null_eq = op.p5 & u16::from(SQLITE_NULLEQ) != 0;
    let order = if let Some((l, r)) = fast_int {
        l.cmp(&r)
    } else if lval.is_null() || rval.is_null() {
        if null_eq {
            if lval.is_null() && rval.is_null() && !lval.is_cleared_null() {
                Ordering::Equal
            } else if lval.is_null() {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        } else if op.p5 & u16::from(SQLITE_JUMPIFNULL) != 0 {
            return branch(op, true);
        } else {
            *vm.comparison_mut() = Some(Ordering::Greater);
            return Ok(Flow::Next);
        }
    } else {
        let affinity = (op.p5 & u16::from(SQLITE_AFF_MASK)) as u8;
        let named = match &op.p4 {
            P4::None => None,
            P4::Collation { name, encoding } => Some((name.as_ref(), *encoding)),
            _ => return Err(invalid("comparison P4 must be a collation")),
        };
        if affinity >= Affinity::Numeric as u8 {
            let lnum = comparison_number(vm.register_mut(left)?)?;
            let rnum = comparison_number(vm.register_mut(right)?)?;
            compare_values(
                lnum.unwrap_or(vm.register(left)?.value_ref()?),
                rnum.unwrap_or(vm.register(right)?.value_ref()?),
                named,
                host,
            )?
        } else {
            let (mut text_left, mut text_right) = (host.make_cell(), host.make_cell());
            // TEXT affinity is only applied when a string representation is present.
            if affinity == Affinity::Text as u8
                && (lval.cached_text().is_some() || rval.cached_text().is_some())
            {
                let encoding = host.register_encoding();
                prepare_comparison_text(vm.register_mut(right)?, &mut text_right, encoding)?;
                prepare_comparison_text(vm.register_mut(left)?, &mut text_left, encoding)?;
                compare_values(
                    comparison_text(vm.register(left)?, &text_left)?,
                    comparison_text(vm.register(right)?, &text_right)?,
                    named,
                    host,
                )?
            } else {
                compare_values(lval.value_ref()?, rval.value_ref()?, named, host)?
            }
        }
    };
    let taken = match op.opcode {
        Opcode::Eq => order.is_eq(),
        Opcode::Ne => order.is_ne(),
        Opcode::Lt => order.is_lt(),
        Opcode::Le => order.is_le(),
        Opcode::Gt => order.is_gt(),
        Opcode::Ge => order.is_ge(),
        _ => unreachable!(),
    };
    if fast_int.is_none() || !taken {
        *vm.comparison_mut() = Some(order);
    }
    branch(op, taken)
}

fn comparison_number(cell: &mut Mem<'_>) -> DbResult<Option<ValueRef<'static>>> {
    let ValueRef::Text(bytes, enc) = cell.value_ref()? else {
        return Ok(None);
    };
    let integer = atoi64(bytes, enc);
    let (real, rc) = cell.real_value_rc()?;
    if rc <= 0 || rc & 0x10 != 0 {
        return Ok(None);
    }
    if rc & 2 == 0 {
        let closest = real_to_i64(real);
        if real_same_as_int(real, closest) {
            return Ok(Some(ValueRef::Integer(closest)));
        }
        if let IntegerParse::Exact(int) = integer {
            return Ok(Some(ValueRef::Integer(int)));
        }
    }
    Ok(Some(ValueRef::Real(real)))
}

fn prepare_comparison_text(
    cell: &mut Mem<'_>,
    scratch: &mut Mem<'_>,
    encoding: Encoding,
) -> DbResult<()> {
    if cell.cached_text().is_some() {
        return Ok(());
    }
    let value = cell.value_ref()?;
    match value {
        ValueRef::Integer(n) => scratch.set_int64(n),
        ValueRef::IntReal(n) => scratch.set_int_real(n),
        ValueRef::Real(n) => scratch.set_double(n),
        _ => return Ok(()),
    }
    scratch.stringify(encoding, true)?;
    clear_translated_bind(cell, encoding)
}

fn comparison_text<'a>(cell: &'a Mem<'_>, scratch: &'a Mem<'_>) -> DbResult<ValueRef<'a>> {
    match cell.cached_text().or_else(|| scratch.cached_text()) {
        Some((bytes, encoding)) => Ok(ValueRef::Text(bytes, encoding)),
        None => cell.value_ref(),
    }
}

fn is_text(value: ValueRef<'_>) -> bool {
    matches!(value, ValueRef::Text(..))
}

fn storage_class(value: ValueRef<'_>) -> u16 {
    match value {
        ValueRef::Integer(_) => 1,
        ValueRef::Real(_) | ValueRef::IntReal(_) => 2,
        ValueRef::Text(..) => 3,
        ValueRef::Blob { .. } => 4,
        ValueRef::Null | ValueRef::NoChange => 5,
    }
}

fn compare_values(
    left: ValueRef<'_>,
    right: ValueRef<'_>,
    named: Option<(&[u8], Encoding)>,
    host: &mut dyn VmHost,
) -> DbResult<Ordering> {
    use ValueRef::*;
    Ok(match (left, right) {
        (Integer(l) | IntReal(l), Integer(r) | IntReal(r)) => l.cmp(&r),
        (Integer(l) | IntReal(l), Real(r)) => int_float_compare(l, r),
        (Real(l), Integer(r) | IntReal(r)) => int_float_compare(r, l).reverse(),
        (Real(l), Real(r)) => l
            .partial_cmp(&r)
            .ok_or_else(|| invalid("NaN in comparison"))?,
        (Text(l, le), Text(r, re)) => {
            if let Some((name, encoding)) = named {
                return compare_collated_text(
                    EncodedText {
                        bytes: l,
                        encoding: le,
                    },
                    EncodedText {
                        bytes: r,
                        encoding: re,
                    },
                    host.resolve_collation(name, encoding)?,
                );
            }
            l.cmp(r)
        }
        (
            Blob {
                prefix: l,
                zero_tail: lt,
                ..
            },
            Blob {
                prefix: r,
                zero_tail: rt,
                ..
            },
        ) => blob_compare(
            BlobBytes {
                prefix: l,
                zero_tail: lt,
            },
            BlobBytes {
                prefix: r,
                zero_tail: rt,
            },
        ),
        _ => {
            let rank = |v| match storage_class(v) {
                1 | 2 => 1,
                3 => 2,
                4 => 3,
                _ => 0,
            };
            rank(left).cmp(&rank(right))
        }
    })
}

fn vector_compare(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<()> {
    let P4::KeyInfo(info) = &op.p4 else {
        return Err(invalid("Compare requires key info"));
    };
    let KeyInfo::Index {
        fields,
        encoding,
        key_fields,
    } = info.as_ref()
    else {
        return Err(invalid("Compare requires index key info"));
    };
    let width = count(op.p3)?;
    if width == 0 || width > usize::from(*key_fields) || width > fields.len() {
        return Err(invalid("invalid Compare width"));
    }
    let permutation = if op.p5 & u16::from(OPFLAG_PERMUTE) != 0 {
        let Some(Instruction {
            opcode: Opcode::Permutation,
            p4: P4::IntArray(offsets),
            ..
        }) = vm
            .active_pc()
            .0
            .checked_sub(1)
            .and_then(|pc| vm.active_instruction(Pc(pc)))
        else {
            return Err(invalid("Compare requires a preceding Permutation"));
        };
        let offsets = offsets
            .split_first()
            .filter(|(len, offsets)| **len as usize == offsets.len())
            .and_then(|(_, offsets)| offsets.get(..width))
            .ok_or_else(|| invalid("invalid Compare permutation"))?;
        Some(offsets)
    } else {
        None
    };
    let (left, right) = (op.p1.as_register()?, op.p2.as_register()?);
    let mut order = Ordering::Equal;
    for (i, field) in fields[..width].iter().enumerate() {
        let offset = permutation.map_or(i as u32, |p| p[i]);
        let at = |r: Register| {
            r.0.checked_add(offset)
                .map(Register)
                .ok_or_else(|| invalid("Compare register offset overflow"))
        };
        let (l, r) = (vm.register(at(left)?)?, vm.register(at(right)?)?);
        let named = match &field.collation {
            KeyCollation::IntrinsicBinary => None,
            KeyCollation::Named(name) => Some((name.as_ref(), *encoding)),
        };
        order = compare_values(l.value_ref()?, r.value_ref()?, named, host)?;
        if order != Ordering::Equal {
            if field.sort.contains(SortFlags::DESC)
                ^ (field.sort.contains(SortFlags::BIG_NULL) && (l.is_null() || r.is_null()))
            {
                order = order.reverse();
            }
            break;
        }
    }
    *vm.comparison_mut() = Some(order);
    Ok(())
}

fn is_type(vm: &mut VmState, op: &Instruction) -> DbResult<Flow> {
    let datatype = if op.p1 == Operand::Int(-1) {
        storage_class(vm.register(op.p3.as_register()?)?.value_ref()?)
    } else {
        let (mut frame, _) = vm.register_frame_mut();
        let slot = open_cursor(frame.cursor_slot(op.p1.as_cursor()?)?)?;
        let col = count(op.p3)?;
        if let Some(cached) = slot.execution.column_cache.columns.get(col) {
            match cached.serial_type {
                1..=6 | 8..=9 => 1,
                7 => 2,
                0 | 10 | 11 => 5,
                serial if serial & 1 != 0 => 3,
                _ => 4,
            }
        } else {
            u16::try_from(int_p4(op)?)
                .ok()
                .filter(|n| (1..=5).contains(n))
                .ok_or_else(|| invalid("invalid IsType default datatype"))?
        }
    };
    branch(op, op.p5 & (1 << (datatype - 1)) != 0)
}

fn affinity_code(code: i32) -> DbResult<Affinity> {
    use Affinity::*;
    [None, Blob, Text, Numeric, Integer, Real, FlexNum, Defer]
        .into_iter()
        .find(|&affinity| code == i32::from(affinity as u8))
        .ok_or_else(|| invalid("unknown affinity"))
}

#[derive(Clone, Copy)]
enum RealStorage {
    Affinity(bool),
    TypeCheck(bool),
    Record,
}

fn force_real(cell: &mut Mem<'_>, storage: RealStorage) -> DbResult<()> {
    let Some(int) = cell.as_integer() else {
        return Ok(());
    };
    if matches!(storage, RealStorage::Record)
        || (matches!(
            storage,
            RealStorage::Affinity(true) | RealStorage::TypeCheck(true)
        ) && INTREAL_RANGE.contains(&int))
    {
        cell.retag_int_as_int_real();
        // Only OP_Affinity retains the cached text when retagging an integer.
        if !matches!(storage, RealStorage::Affinity(_)) {
            cell.numerify()?;
        }
    } else {
        promote_real_preserving_subtype(cell)?;
    }
    Ok(())
}

fn promote_real_preserving_subtype(cell: &mut Mem<'_>) -> DbResult<()> {
    let subtype = cell.subtype();
    cell.realify()?;
    cell.set_subtype(subtype);
    Ok(())
}

fn apply_affinities(
    cells: &mut [Mem<'_>],
    p4: &P4,
    encoding: Encoding,
    storage: RealStorage,
) -> DbResult<()> {
    let (affinities, bytes) = match p4 {
        P4::Affinities(affinities) => (Some(affinities.as_ref()), None),
        P4::Bytes(bytes) => (
            None,
            Some(bytes.split(|&byte| byte == 0).next().unwrap_or_default()),
        ),
        P4::None if matches!(storage, RealStorage::Record) => return Ok(()),
        _ => return Err(invalid("expected an affinity list")),
    };
    let width = affinities.map_or_else(|| bytes.map_or(0, <[u8]>::len), <[Affinity]>::len);
    if width > cells.len() || (matches!(storage, RealStorage::Affinity(_)) && width != cells.len())
    {
        return Err(invalid("affinity list does not match register range"));
    }
    for (i, cell) in cells[..width].iter_mut().enumerate() {
        let affinity = if let Some(affinities) = affinities {
            affinities[i]
        } else {
            affinity_code(i32::from(
                bytes.ok_or_else(|| invalid("missing affinity bytes"))?[i],
            ))?
        };
        apply_affinity(cell, affinity, encoding)?;
        if affinity == Affinity::Real {
            force_real(cell, storage)?;
        }
    }
    Ok(())
}

fn type_check(vm: &mut VmState, op: &Instruction, host: &dyn VmHost) -> DbResult<()> {
    if host.typecheck_expired() {
        return Err(DbError::new(
            ResultCode::SCHEMA,
            "database schema has changed",
        ));
    }
    let P4::Table(table) = op.p4 else {
        return Err(invalid("TypeCheck requires a table"));
    };
    let table = host.strict_table(table)?;
    if !table.flags.contains(TableFlags::STRICT) {
        return Err(invalid("TypeCheck requires a STRICT table"));
    }
    let width = count(op.p2)?;
    let mode = count(op.p3)?;
    let columns = if mode < 2 && width == usize::from(table.non_virtual_columns) {
        &table.columns[..]
    } else if mode >= 2 && width == 1 {
        table
            .columns
            .get(mode - 2)
            .filter(|col| col.flags.contains(ColumnFlags::VIRTUAL))
            .map(std::slice::from_ref)
            .ok_or_else(|| invalid("TypeCheck requires a virtual column"))?
    } else {
        return Err(invalid("invalid TypeCheck width"));
    };
    let (frame, _) = vm.register_frame_mut();
    let range = span(op.p1, width, frame.registers)?;
    let mut cells = frame.registers[range].iter_mut();
    let encoding = host.register_encoding();
    for column in columns {
        if mode < 2 && column.flags.contains(ColumnFlags::VIRTUAL) {
            continue;
        }
        let cell = cells
            .next()
            .ok_or_else(|| invalid("TypeCheck column count mismatch"))?;
        if mode == 1 && column.flags.intersects(ColumnFlags::GENERATED) {
            continue;
        }
        apply_affinity(cell, column.affinity, encoding)?;
        let class = storage_class(cell.value_ref()?);
        let valid = class == 5
            || match column.standard_type {
                ColumnType::Blob => class == 4,
                ColumnType::Int | ColumnType::Integer => class == 1,
                ColumnType::Text => class == 3,
                ColumnType::Real => {
                    force_real(cell, RealStorage::TypeCheck(mode < 2))?;
                    class <= 2
                }
                ColumnType::Any | ColumnType::Custom => true,
            };
        if !valid {
            let actual = vdbe_mem_type_name(cell)?.as_bytes();
            let declared = column
                .standard_type
                .standard_name()
                .ok_or_else(|| invalid("TypeCheck column lacks a standard type"))?;
            let parts = [
                b"cannot store ",
                actual,
                b" value in ",
                declared,
                b" column ",
                &table.name,
                b".",
                &column.name,
            ];
            let mut message = Vec::new();
            message.try_reserve_exact(parts.iter().map(|part| part.len()).sum())?;
            for part in parts {
                message.extend_from_slice(part);
            }
            return Err(DbError::from_bytes(CONSTRAINT_DATATYPE, message));
        }
    }
    if cells.next().is_some() {
        return Err(invalid("TypeCheck column count mismatch"));
    }
    Ok(())
}

fn integer_serial(value: i64, format: u8) -> u32 {
    if format >= 4 && matches!(value, 0 | 1) {
        return 8 + value as u32;
    }
    match if value < 0 { !value } else { value } {
        0..=127 => 1,
        128..=32_767 => 2,
        32_768..=8_388_607 => 3,
        8_388_608..=2_147_483_647 => 4,
        2_147_483_648..=140_737_488_355_327 => 5,
        _ => 6,
    }
}

fn make_record(vm: &mut VmState, op: &Instruction, encoding: Encoding) -> DbResult<()> {
    let format = vm.min_write_file_format();
    let (frame, _) = vm.register_frame_mut();
    let range = span(op.p1, count(op.p2)?, frame.registers)?;
    let dest = index(op.p3, frame.registers)?;
    if range.contains(&dest) {
        return Err(invalid("MakeRecord output aliases its inputs"));
    }
    let limit = frame.registers[dest].length_limit() as u64;
    let cells = &mut frame.registers[range];
    apply_affinities(cells, &op.p4, encoding, RealStorage::Record)?;

    let mut serials = Vec::new();
    serials.try_reserve_exact(cells.len())?;
    let (mut header, mut data, mut zeros) = (0_u64, 0_u64, 0_u64);
    // Implicit zeros can remain virtual only beyond the last materialized byte.
    for cell in cells.iter_mut().rev() {
        let value = cell.value_ref()?;
        let (serial, len) = match value {
            ValueRef::Null => (0, 0),
            ValueRef::NoChange => (10, 0),
            ValueRef::Integer(n) | ValueRef::IntReal(n) => {
                let mut serial = integer_serial(n, format);
                if serial == 6 && matches!(value, ValueRef::IntReal(_)) {
                    promote_real_preserving_subtype(cell)?;
                    serial = 7;
                }
                (serial, u64::from(serial_type_len(serial)))
            }
            ValueRef::Real(_) => (7, 8),
            ValueRef::Text(..) | ValueRef::Blob { .. } => {
                let bytes = byte_size(value);
                if bytes > limit {
                    return Err(too_big());
                }
                let serial = bytes
                    .checked_mul(2)
                    .and_then(|size| u32::try_from(size + 12 + u64::from(is_text(value))).ok())
                    .ok_or_else(too_big)?;
                let mut len = bytes;
                if let ValueRef::Blob { zero_tail, .. } = value {
                    if zero_tail != 0 && data != 0 {
                        cell.expand_blob()?;
                    } else {
                        zeros = zeros.checked_add(zero_tail).ok_or_else(too_big)?;
                        len -= zero_tail;
                    }
                }
                (serial, len)
            }
        };
        serials.push(serial);
        header += u64::from(varint_len(u64::from(serial)));
        data = data.checked_add(len).ok_or_else(too_big)?;
    }
    let size_len = u64::from(varint_len(header));
    header += size_len;
    if u64::from(varint_len(header)) > size_len {
        header += 1;
    }
    let packed = header.checked_add(data).ok_or_else(too_big)?;
    if packed.checked_add(zeros).is_none_or(|size| size > limit) {
        return Err(too_big());
    }
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(usize::try_from(packed).map_err(|_| too_big())?)?;
    push_varint(&mut bytes, header)?;
    for &serial in serials.iter().rev() {
        push_varint(&mut bytes, u64::from(serial))?;
    }
    for (cell, serial) in cells.iter().zip(serials.into_iter().rev()) {
        match cell.value_ref()? {
            ValueRef::Integer(n) | ValueRef::IntReal(n) => {
                bytes.extend_from_slice(&n.to_be_bytes()[8 - serial_type_len(serial) as usize..]);
            }
            ValueRef::Real(n) => bytes.extend_from_slice(&n.to_be_bytes()),
            ValueRef::Text(bytes_in, _)
            | ValueRef::Blob {
                prefix: bytes_in, ..
            } => {
                bytes.extend_from_slice(bytes_in);
            }
            _ => {}
        }
    }
    frame.registers[dest].set_value(if zeros == 0 {
        Value::Blob(bytes)
    } else {
        Value::BlobWithZeros {
            prefix: bytes,
            tail: zeros,
        }
    });
    Ok(())
}

fn push_varint(bytes: &mut Vec<u8>, value: u64) -> DbResult<()> {
    let mut buf = [0; 9];
    let width = put_varint(&mut buf, value)?;
    bytes.extend_from_slice(&buf[..usize::from(width)]);
    Ok(())
}

enum ColumnRead {
    NullRow,
    Missing,
    Value(Value),
    Overflow(OverflowColumn),
    Loaded,
    MalformedRecord,
}

fn open_cursor(slot: &mut Option<CursorSlot>) -> DbResult<&mut CursorSlot> {
    slot.as_mut()
        .ok_or_else(|| invalid("expected an open cursor"))
}

fn column(vm: &mut VmState, op: &Instruction, host: &mut dyn VmHost) -> DbResult<Flow> {
    let generation = vm.cache_generation();
    let encoding = host.register_encoding();
    let (frame, overflow) = vm.column_frame_mut();
    let dest = index(op.p3, frame.registers)?;
    let limit = frame.registers[dest].length_limit();
    let mut id = op.p1.as_cursor()?;
    let mut request = ColumnRequest {
        index: count(op.p2)?,
        flags: op.p5,
        limit,
        encoding,
    };
    let cursor_count = frame.cursors.len();
    let mut hops = 0;
    let result = loop {
        let slot = open_cursor(
            frame
                .cursors
                .get_mut(id.0 as usize)
                .ok_or_else(|| invalid("Column cursor is outside the active frame"))?,
        )?;
        if !slot.null_row && slot.execution.cache_generation != Some(generation) {
            if let Some(deferred) = &slot.execution.deferred {
                if let Some(&mapped) = deferred
                    .map
                    .as_deref()
                    .and_then(|map| map.get(request.index + 1))
                {
                    if mapped != 0 {
                        hops += 1;
                        if hops >= cursor_count {
                            return Err(invalid("cyclic covering-column map"));
                        }
                        id = deferred.index;
                        request.index = mapped as usize - 1;
                        continue;
                    }
                }
                finish_seek(slot, host)?;
            }
        }
        let valid = slot.execution.cache_generation == Some(generation);
        if !valid {
            overflow.invalidate(id);
        }
        let result = match &mut slot.cursor {
            VmCursor::Pseudo {
                record: Some(record),
                columns,
            } => {
                if request.index >= *columns as usize {
                    return Err(invalid("Column index exceeds pseudo cursor width"));
                }
                let value =
                    frame.registers[register_index(*record, frame.registers.len())?].value_ref()?;
                let ValueRef::Blob {
                    prefix, zero_tail, ..
                } = value
                else {
                    return Err(invalid("pseudo cursor requires a packed record"));
                };
                let size = u32::try_from(byte_size(value)).map_err(|_| too_big())?;
                let read = |offset: u32, dest: &mut [u8]| {
                    let offset = offset as usize;
                    let n = dest.len().min(prefix.len().saturating_sub(offset));
                    if n > 0 {
                        dest[..n].copy_from_slice(&prefix[offset..offset + n]);
                    }
                    dest[n..].fill(0);
                    Ok(())
                };
                let local = if zero_tail > 0 {
                    size
                } else {
                    prefix.len() as u32
                };
                read_column(
                    &mut slot.execution.column_cache,
                    valid,
                    size,
                    local,
                    &request,
                    read,
                )?
            }
            VmCursor::Pseudo { record: None, .. } if slot.null_row => ColumnRead::NullRow,
            VmCursor::Btree { .. } if slot.null_row && !valid => ColumnRead::NullRow,
            VmCursor::Btree { source, cursor } => {
                let source = *source;
                let exec = &mut slot.execution;
                let null_row = &mut slot.null_row;
                with_source(host, source, |host| {
                    let mut valid = valid;
                    if sqlite3_btree_cursor_has_moved(Some(cursor)) {
                        valid = false;
                        overflow.invalidate(id);
                        exec.invalidate_column_cache();
                        let moved = if exec.key.is_some() {
                            let access = host.column_index_access(source)?;
                            with_index_ops(access.records, |ops| {
                                cursor.restore(access.tree, access.guard, Some(ops))
                            })?
                        } else {
                            let (tree, guard) = host.btree(source)?;
                            cursor.restore(tree, guard, None)?
                        };
                        *null_row |= moved;
                    }
                    if *null_row {
                        return Ok(ColumnRead::NullRow);
                    }
                    let (tree, guard) = host.btree(source)?;
                    let (size, local, result) =
                        cursor.with_record_prefix(tree, guard, |size, prefix| {
                            let local = prefix.len() as u32;
                            let size = if valid {
                                exec.column_cache.payload_size
                            } else {
                                size
                            };
                            let result = if local == size {
                                Some(read_column(
                                    &mut exec.column_cache,
                                    valid,
                                    size,
                                    local,
                                    &request,
                                    |offset, dest| {
                                        let start = offset as usize;
                                        let bytes = prefix
                                            .get(start..start + dest.len())
                                            .ok_or_else(|| {
                                                DbError::new(
                                                    ResultCode::CORRUPT,
                                                    "payload request exceeds record size",
                                                )
                                            })?;
                                        dest.copy_from_slice(bytes);
                                        Ok(())
                                    },
                                )?)
                            } else {
                                None
                            };
                            Ok((size, local, result))
                        })?;
                    if let Some(result) = result {
                        return Ok(result);
                    }
                    let result = read_column(
                        &mut exec.column_cache,
                        valid,
                        size,
                        local,
                        &request,
                        |offset, dest| cursor.read_payload(tree, guard, offset, dest),
                    )?;
                    let ColumnRead::Overflow(column) = result else {
                        return Ok(result);
                    };
                    let table_cache = if exec.key.is_none() && serial_type_len(column.serial) > 4000
                    {
                        Some((overflow.get_mut(id)?, cursor.payload_offset(tree, guard)?))
                    } else {
                        None
                    };
                    let bound = cursor.max_record_size(tree, guard)? as u64;
                    let out = &mut frame.registers[dest];
                    out.set_null();
                    out.change_encoding(encoding)?;
                    vdbe_column_from_overflow(
                        column,
                        table_cache,
                        bound,
                        |offset, dest| cursor.read_payload(tree, guard, offset, dest),
                        out,
                    )?;
                    Ok(ColumnRead::Loaded)
                })?
            }
            _ => return Err(invalid("Column requires a B-tree or pseudo cursor")),
        };
        if matches!(
            result,
            ColumnRead::Missing | ColumnRead::Value(_) | ColumnRead::Loaded
        ) {
            slot.execution.cache_generation = Some(generation);
        }
        break result;
    };
    let out = &mut frame.registers[dest];
    match result {
        ColumnRead::NullRow => out.set_null(),
        ColumnRead::Missing => {
            if let P4::Value(value) = &op.p4 {
                set_column_default(out, value)?;
            } else {
                out.set_null();
            }
        }
        ColumnRead::Value(value) => {
            let text = matches!(value, Value::Text { .. });
            let blob = matches!(value, Value::Blob(_) | Value::ZeroBlob(_));
            out.set_value(value);
            if text {
                out.nul_terminate()?;
            } else if blob {
                out.change_encoding(encoding)?;
            }
        }
        ColumnRead::Loaded => {}
        ColumnRead::Overflow(_) => return Err(invalid("non-B-tree column spilled to overflow")),
        ColumnRead::MalformedRecord => {
            if let Some(init) = frame
                .program
                .instruction(Pc(0))
                .filter(|init| init.opcode == Opcode::Init)
            {
                if init.p3.as_i32()? > 0 {
                    return Ok(Flow::Jump(init.p3.as_address()?));
                }
            }
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "database disk image is malformed",
            ));
        }
    }
    Ok(Flow::Next)
}

fn set_column_default(out: &mut Mem<'_>, value: &Value) -> DbResult<()> {
    out.set_value(match value {
        Value::Text { bytes, encoding } => Value::Text {
            bytes: bytes_copy(bytes)?,
            encoding: *encoding,
        },
        Value::Blob(bytes) => Value::Blob(bytes_copy(bytes)?),
        Value::BlobWithZeros { prefix, tail } => Value::BlobWithZeros {
            prefix: bytes_copy(prefix)?,
            tail: *tail,
        },
        Value::Null => Value::Null,
        Value::NoChange => Value::NoChange,
        Value::Integer(n) => Value::Integer(*n),
        Value::IntReal(n) => Value::IntReal(*n),
        Value::Real(n) => Value::Real(*n),
        Value::ZeroBlob(n) => Value::ZeroBlob(*n),
    });
    Ok(())
}

fn with_source<T>(
    host: &mut dyn VmHost,
    source: BtreeSource,
    read: impl FnOnce(&mut dyn VmHost) -> DbResult<T>,
) -> DbResult<T> {
    if matches!(source, BtreeSource::Database(_)) {
        return read(host);
    }
    let mut read = Some(read);
    let mut result = None;
    host.with_btree_source(source, &mut |host| {
        result = Some(match read.take() {
            Some(read) => read(host),
            None => Err(invalid("B-tree source admitted twice")),
        });
    })?;
    result.ok_or_else(|| invalid("B-tree source not admitted"))?
}

struct ColumnRequest {
    index: usize,
    flags: u16,
    limit: usize,
    encoding: Encoding,
}

fn read_column(
    cache: &mut ColumnCache,
    valid: bool,
    payload_size: u32,
    local_size: u32,
    request: &ColumnRequest,
    mut read: impl FnMut(u32, &mut [u8]) -> DbResult<()>,
) -> DbResult<ColumnRead> {
    let ColumnRequest {
        index: column,
        flags,
        limit,
        encoding,
    } = *request;
    if !valid {
        cache.columns.clear();
        cache.payload_size = payload_size;
        let mut initial = [0; 9];
        if payload_size == 0 {
            return Ok(ColumnRead::MalformedRecord);
        }
        let mut width = 0;
        for offset in 0..payload_size.min(9) as usize {
            read(offset as u32, &mut initial[offset..=offset])?;
            width += 1;
            if initial[offset] < 0x80 {
                break;
            }
        }
        let Ok((size, width)) = get_varint32(&initial[..width]) else {
            return Ok(ColumnRead::MalformedRecord);
        };
        if size == 0 {
            // SQLite historically accepts a zero header as an empty record.
            cache.header_size = 0;
            cache.header_offset = 0;
            cache.data_offset = 0;
            return Ok(ColumnRead::Missing);
        }
        if size <= u32::from(width)
            || (size > local_size && size > MAX_RECORD_HEADER)
            || size > payload_size
        {
            return Ok(ColumnRead::MalformedRecord);
        }
        cache.header_size = size;
        cache.header_offset = u32::from(width);
        cache.data_offset = size;
    }
    if cache.columns.len() <= column && cache.header_offset < cache.header_size {
        let remaining = (cache.header_size - cache.header_offset) as usize;
        let needed = (column + 1 - cache.columns.len()).saturating_mul(9);
        let (start, len) = if cache.header_size > local_size {
            // A spilled header is read in full even when only its first column is used.
            (0, cache.header_size as usize)
        } else {
            (cache.header_offset, remaining.min(needed))
        };
        let mut inline_header = [0; 32];
        let mut allocated_header;
        let header = if let Some(header) = inline_header.get_mut(..len) {
            header
        } else {
            allocated_header = zero_bytes(len)?;
            &mut allocated_header[..]
        };
        read(start, header)?;
        let bytes = &header[(cache.header_offset - start) as usize..];
        let mut offset = 0;
        let parsed = cache.columns.len();
        let mut data = cache.data_offset;
        while cache.columns.len() <= column && offset < bytes.len() {
            let Ok((serial, width)) = get_varint32(&bytes[offset..]) else {
                cache.columns.truncate(parsed);
                return Ok(ColumnRead::MalformedRecord);
            };
            offset += usize::from(width);
            let Some(end) = data.checked_add(serial_type_len(serial)) else {
                cache.columns.truncate(parsed);
                return Ok(ColumnRead::MalformedRecord);
            };
            if end > payload_size || (offset == remaining && end != payload_size) {
                cache.columns.truncate(parsed);
                return Ok(ColumnRead::MalformedRecord);
            }
            cache.columns.try_reserve(1)?;
            cache.columns.push(CachedColumn {
                serial_type: serial,
                offset: data,
            });
            data = end;
        }
        cache.header_offset += offset as u32;
        cache.data_offset = data;
    }
    let Some(cached) = cache.columns.get(column) else {
        return Ok(ColumnRead::Missing);
    };
    let serial = cached.serial_type;
    let len = serial_type_len(serial);
    let mode = (flags as u8) & OPFLAG_BYTELENARG;
    let omit_content = cached.offset + len > local_size
        && (mode == OPFLAG_TYPEOFARG
            || (mode != 0 && serial >= 12 && (serial & 1 == 0 || mode == OPFLAG_BYTELENARG)));
    let value = if omit_content {
        match serial {
            // The octet-length-only consumer counts both storage classes in
            // bytes; an implicit-zero BLOB supplies that count without payload.
            12.. if serial & 1 == 0 || mode == OPFLAG_BYTELENARG => Value::ZeroBlob(u64::from(len)),
            13.. => Value::Text {
                bytes: Vec::new(),
                encoding,
            },
            _ => serial_get(serial, &[0; 8], encoding)?,
        }
    } else {
        if (serial >= 12 || cached.offset + len > local_size) && len as usize > limit {
            return Err(too_big());
        }
        if len != 0 && cached.offset + len > local_size {
            return Ok(ColumnRead::Overflow(OverflowColumn {
                index: column as u32,
                serial,
                offset: cached.offset,
            }));
        }
        if serial < 12 {
            let mut bytes = [0; 8];
            let bytes = &mut bytes[..len as usize];
            if len > 0 {
                read(cached.offset, bytes)?;
            }
            serial_get(serial, bytes, encoding)?
        } else {
            let mut bytes = zero_bytes(len as usize)?;
            if len > 0 {
                read(cached.offset, &mut bytes)?;
            }
            if serial & 1 != 0 {
                Value::Text { bytes, encoding }
            } else {
                Value::Blob(bytes)
            }
        }
    };
    Ok(ColumnRead::Value(value))
}

fn zero_bytes(len: usize) -> DbResult<Vec<u8>> {
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(len)?;
    bytes.resize(len, 0);
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use core::sqliteint::{
        Column as SchemaColumn, ConflictAction, CursorId, DbId, InterruptFlag, KeyField, SchemaId,
        SchemaRoot, Table, TableId, TableKind, OPFLAG_LENGTHARG,
    };
    use core::vdbemem::{ValueLengthLimit, ValueSettings};
    use storage::btmutex::{BtreeGuard, BtreeLocks};
    use storage::btree::{
        cursor::{close_cursor, open_cursor_locked},
        mutation::{create_table, delete, insert, InsertHint},
        page::IndexRecordOps,
        transaction::{begin_transaction, close, open, BeginOptions},
        BtCursor, Btree, BtreePayload, TransactionRequest, BTREE_BLOBKEY, BTREE_INTKEY,
        BTREE_MEMORY, BTREE_WRCSR,
    };
    use storage::pager::ClosePolicy;
    use vfs::os::OpenFlags;
    use vfs::os_unix::part_02::UnixVfs;

    use crate::program::{ProgramBuilder, ProgramLayout};
    use crate::vdbe::{DeferredSeek, HaltContext, HaltOutcome, Step, TriggerCounters};
    use crate::vdbeaux::part_02::{record_compare, record_unpack};

    use super::*;

    #[derive(Default)]
    struct Host {
        interrupt: InterruptFlag,
        encoding: Encoding,
        length_limit: Option<ValueLengthLimit>,
        table: Option<Table>,
        expired: bool,
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }
        fn register_encoding(&self) -> Encoding {
            self.encoding
        }
        fn make_cell(&self) -> Mem<'static> {
            match &self.length_limit {
                Some(limit) => Mem::with_connection_length_limit(
                    ValueSettings::default(),
                    self.encoding,
                    limit.clone(),
                ),
                None => Mem::with_connection_encoding(ValueSettings::default(), self.encoding),
            }
        }
        fn strict_table(&self, _: TableId) -> DbResult<&Table> {
            self.table
                .as_ref()
                .ok_or_else(|| invalid("missing test table"))
        }
        fn typecheck_expired(&self) -> bool {
            self.expired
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

    fn with_p4(mut op: Instruction, p4: P4) -> Instruction {
        op.p4 = p4;
        op
    }

    fn with_p5(mut op: Instruction, p5: u8) -> Instruction {
        op.p5 = u16::from(p5);
        op
    }

    fn vm(
        host: &dyn VmHost,
        program: impl IntoIterator<Item = Instruction>,
        width: u32,
    ) -> VmState {
        let mut builder = ProgramBuilder::new(ProgramLayout {
            registers: 12,
            cursors: 2,
            parameters: 4,
            result_columns: width,
        });
        for op in program {
            builder.emit(op).unwrap();
        }
        builder
            .emit(Instruction::new(Opcode::Halt, 0, 0, 0))
            .unwrap();
        VmState::new(Arc::new(builder.finish().unwrap()), host).unwrap()
    }

    fn bind(vm: &mut VmState, arguments: impl IntoIterator<Item = Value>) {
        for (i, value) in arguments.into_iter().enumerate() {
            vm.bind(
                i as u32 + 1,
                Mem::from_value(value, ValueSettings::default()),
            )
            .unwrap();
        }
    }

    fn row<'a>(vm: &'a mut VmState, host: &mut Host) -> &'a mut [Mem<'static>] {
        match vm.step(host).unwrap() {
            Step::Row(row) => row,
            _ => panic!("expected result row"),
        }
    }

    fn utf8(text: &[u8]) -> Value {
        Value::Text {
            bytes: text.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    #[test]
    fn affinity_preserves_cached_text_only_for_six_byte_int_real() {
        let mut host = Host {
            encoding: Encoding::Utf16Be,
            ..Host::default()
        };
        for (integer, store, expected) in [
            (-(1 << 47), 1, ValueRef::IntReal(-(1 << 47))),
            ((1 << 47) - 1, 1, ValueRef::IntReal((1 << 47) - 1)),
            (1 << 47, 1, ValueRef::Real((1_i64 << 47) as f64)),
            (42, 0, ValueRef::Real(42.0)),
        ] {
            let mut statement = vm(
                &host,
                [
                    with_p5(
                        with_p4(
                            Instruction::new(Opcode::Affinity, 1, 1, 0),
                            P4::Affinities(Arc::from([Affinity::Real])),
                        ),
                        store,
                    ),
                    Instruction::new(Opcode::ResultRow, 1, 1, 0),
                ],
                1,
            );
            let cell = statement.register_mut(Register(1)).unwrap();
            cell.set_int64(integer);
            let cached = cell.value_text(host.encoding).unwrap().unwrap().to_vec();
            cell.set_subtype(Some(b'x'));
            cell.mark_from_bind();

            let cell = &row(&mut statement, &mut host)[0];
            assert_eq!(cell.value_ref().unwrap(), expected);
            assert_eq!(
                cell.cached_text(),
                matches!(expected, ValueRef::IntReal(_))
                    .then_some((cached.as_slice(), host.encoding)),
            );
            assert_eq!(cell.subtype(), Some(b'x'));
            assert!(cell.is_from_bind());
        }
    }

    #[test]
    fn make_record_retags_real_affinity_inputs_without_cached_text() {
        let mut host = Host::default();
        let boundary = 1_i64 << 47;
        for (integer, expected, serial, body) in [
            (42, ValueRef::IntReal(42), 1, &[42][..]),
            (
                boundary,
                ValueRef::Real(boundary as f64),
                7,
                &(boundary as f64).to_be_bytes()[..],
            ),
        ] {
            let mut statement = vm(
                &host,
                [
                    with_p4(
                        Instruction::new(Opcode::MakeRecord, 1, 1, 2),
                        P4::Affinities(Arc::from([Affinity::Real])),
                    ),
                    Instruction::new(Opcode::ResultRow, 1, 2, 0),
                ],
                2,
            );
            let cell = statement.register_mut(Register(1)).unwrap();
            cell.set_int64(integer);
            assert!(cell.value_text(host.encoding).unwrap().is_some());
            cell.set_subtype(Some(b'x'));

            let values = row(&mut statement, &mut host);
            assert_eq!(values[0].value_ref().unwrap(), expected);
            assert_eq!(values[0].cached_text(), None);
            assert_eq!(values[0].subtype(), Some(b'x'));
            assert!(matches!(
                values[1].value_ref().unwrap(),
                ValueRef::Blob { prefix, zero_tail: 0, .. }
                    if prefix.starts_with(&[2, serial]) && &prefix[2..] == body
            ));
        }
    }

    #[test]
    fn blob_literal_observes_the_length_limit_at_step_time() {
        use Opcode::*;
        let live_limit = ValueLengthLimit::new(8);
        let mut host = Host {
            length_limit: Some(live_limit.clone()),
            ..Host::default()
        };
        let mut statement = vm(
            &host,
            [
                Instruction::new(Integer, 1, 1, 0),
                with_p4(
                    Instruction::new(Blob, 4, 1, 0),
                    P4::Bytes(Arc::from(&b"abcd"[..])),
                ),
                Instruction::new(ResultRow, 1, 1, 0),
            ],
            1,
        );
        live_limit.set(3);
        assert!(row(&mut statement, &mut host)[0].is_null());

        statement.reset(&mut host).unwrap();
        live_limit.set(4);
        assert_eq!(
            row(&mut statement, &mut host)[0].value_blob().unwrap(),
            Some(&b"abcd"[..])
        );
    }

    #[test]
    fn concat_and_text_affinity_comparison_use_cached_numeric_text() {
        use Opcode::{Concat, Eq, Halt, Ne, ResultRow};
        let mut host = Host::default();
        let mut statement = vm(
            &host,
            [
                Instruction::new(Concat, 1, 1, 4),
                with_p5(Instruction::new(Ne, 2, 3, 1), Affinity::Text as u8),
                Instruction::new(Halt, ResultCode::MISMATCH.0, 0, 0),
                with_p5(Instruction::new(Eq, 3, 5, 1), Affinity::Text as u8),
                Instruction::new(Halt, ResultCode::MISMATCH.0, 0, 0),
                Instruction::new(ResultRow, 4, 1, 0),
            ],
            1,
        );
        let cached = statement.register_mut(Register(1)).unwrap();
        cached.set_int64(42);
        assert_eq!(cached.value_text(Encoding::Utf8).unwrap(), Some(&b"42"[..]));
        assert!(cached.retag_int_as_int_real());
        statement
            .register_mut(Register(2))
            .unwrap()
            .set_double(42.0);
        statement
            .register_mut(Register(3))
            .unwrap()
            .set_value(utf8(b"42"));

        assert_eq!(
            row(&mut statement, &mut host)[0].value_ref().unwrap(),
            ValueRef::Text(b"4242", Encoding::Utf8)
        );
        let cached = statement.register(Register(1)).unwrap();
        assert_eq!(cached.value_ref().unwrap(), ValueRef::IntReal(42));
        assert_eq!(cached.cached_text(), Some((&b"42"[..], Encoding::Utf8)));
    }

    #[test]
    fn arithmetic_preserves_integer_precision_and_handles_numeric_boundaries() {
        use Opcode::*;
        let mut host = Host::default();
        for (opcode, left, right, expected) in [
            (
                Add,
                utf8(b"9007199254740993"),
                Value::Integer(1),
                Value::Integer(9007199254740994),
            ),
            (Add, utf8(b"2.0"), Value::Integer(1), Value::Real(3.0)),
            (Add, utf8(b"2junk"), Value::Integer(1), Value::Integer(3)),
            (
                Add,
                Value::Integer(i64::MAX),
                Value::Integer(1),
                Value::Real(0x8000_0000_0000_0000_u64 as f64),
            ),
            (
                Divide,
                Value::Integer(i64::MIN),
                Value::Integer(-1),
                Value::Real(-(i64::MIN as f64)),
            ),
            (
                Remainder,
                Value::Integer(i64::MIN),
                Value::Integer(-1),
                Value::Integer(0),
            ),
            (
                Remainder,
                Value::Real(7.5),
                Value::Integer(3),
                Value::Real(1.0),
            ),
            (Divide, Value::Integer(1), Value::Real(-0.0), Value::Null),
            (
                Multiply,
                Value::Real(f64::INFINITY),
                Value::Integer(0),
                Value::Null,
            ),
            (
                ShiftLeft,
                Value::Integer(-3),
                Value::Integer(i64::MIN),
                Value::Integer(-1),
            ),
        ] {
            let mut vm = vm(
                &host,
                [
                    Instruction::new(Variable, 1, 1, 0),
                    Instruction::new(Variable, 2, 2, 0),
                    Instruction::new(opcode, 2, 1, 1),
                    Instruction::new(ResultRow, 1, 1, 0),
                ],
                1,
            );
            bind(&mut vm, [left, right]);
            let mut value = host.make_cell();
            value.copy_from(&row(&mut vm, &mut host)[0]).unwrap();
            assert_eq!(value.into_value().unwrap(), expected, "{opcode:?}");
        }
    }

    #[test]
    fn must_be_int_branches_or_errors_for_out_of_range_real() {
        use Opcode::{MustBeInt, ResultRow, Variable};
        let mut host = Host::default();
        let ops = |failure| {
            [
                Instruction::new(Variable, 1, 1, 0),
                Instruction::new(MustBeInt, 1, failure, 0),
                Instruction::new(ResultRow, 1, 1, 0),
            ]
        };
        let mut statement = vm(&host, ops(0), 1);
        bind(&mut statement, [Value::Real(i64::MIN as f64)]);
        assert_eq!(
            row(&mut statement, &mut host)[0].as_integer(),
            Some(i64::MIN)
        );

        let mut statement = vm(&host, ops(0), 1);
        bind(&mut statement, [Value::Real(-(i64::MIN as f64))]);
        assert_eq!(
            statement.step(&mut host).err().unwrap().code,
            ResultCode::MISMATCH
        );

        let mut statement = vm(&host, ops(3), 1);
        bind(&mut statement, [Value::Real(0.5)]);
        assert!(matches!(statement.step(&mut host), Ok(Step::Done)));
    }

    #[test]
    fn cleared_nulls_do_not_compare_equal_and_boolean_results_use_three_valued_logic() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(
            &host,
            [
                Instruction::new(Null, 0, 1, 0),
                Instruction::new(Null, 1, 2, 0),
                Instruction::new(Integer, 1, 3, 0),
                Instruction::new(Integer, 0, 4, 0),
                with_p5(Instruction::new(Eq, 1, 9, 2), SQLITE_NULLEQ),
                Instruction::new(And, 1, 4, 5),
                Instruction::new(Or, 1, 3, 6),
                Instruction::new(And, 1, 3, 7),
                Instruction::new(ResultRow, 5, 3, 0),
                Instruction::new(Halt, ResultCode::ERROR.0, 0, 0),
            ],
            3,
        );
        let values = row(&mut vm, &mut host);
        assert_eq!(values[0].as_integer(), Some(0));
        assert_eq!(values[1].as_integer(), Some(1));
        assert!(values[2].is_null());
    }

    #[test]
    fn text_rewrite_is_vm_local_and_shallow_copy_survives_soft_null() {
        use Opcode::*;
        let mut host = Host {
            encoding: Encoding::Utf16Le,
            ..Host::default()
        };
        let mut vm = vm(
            &host,
            [
                Instruction::new(Integer, 1, 1, 0),
                with_p4(
                    Instruction::new(String8, 0, 2, 0),
                    P4::Bytes(Arc::from(&b"\xc3\xa9\0ignored"[..])),
                ),
                Instruction::new(SCopy, 2, 3, 0),
                Instruction::new(SoftNull, 2, 0, 0),
                with_p5(
                    with_p4(
                        Instruction::new(String8, 0, 4, 1),
                        P4::Bytes(Arc::from(&b"X"[..])),
                    ),
                    1,
                ),
                Instruction::new(ResultRow, 2, 3, 0),
            ],
            3,
        );
        let values = row(&mut vm, &mut host);
        assert!(values[0].is_null());
        assert!(matches!(
            values[1].value_ref().unwrap(),
            ValueRef::Text([0xe9, 0], Encoding::Utf16Le)
        ));
        assert!(matches!(
            values[2].value_ref().unwrap(),
            ValueRef::Blob {
                prefix: [b'X', 0],
                ..
            }
        ));
        assert_eq!(
            vm.active_program().instruction(Pc(1)).unwrap().opcode,
            String8
        );
        assert_eq!(vm.active_instruction(Pc(1)).unwrap().opcode, String);
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
        vm.reset(&mut host).unwrap();
        assert!(matches!(
            row(&mut vm, &mut host)[1].value_ref().unwrap(),
            ValueRef::Text([0xe9, 0], _)
        ));
    }

    #[test]
    fn comparison_coercion_is_temporary_and_else_eq_distinguishes_null() {
        use Opcode::{ElseEq, Goto, Int64, Integer, Lt, ResultRow, Variable};
        let mut host = Host::default();
        for (input, expected) in [(utf8(b"9007199254740993"), 1), (Value::Null, 0)] {
            let mut vm = vm(
                &host,
                [
                    Instruction::new(Variable, 1, 1, 0),
                    Instruction::with_packed_bits(Int64, Register(2), 9007199254740993),
                    Instruction::new(Integer, 0, 3, 0),
                    with_p5(Instruction::new(Lt, 2, 6, 1), Affinity::Numeric as u8),
                    Instruction::new(ElseEq, 0, 7, 0),
                    Instruction::new(Goto, 0, 8, 0),
                    Instruction::new(ResultRow, 2, 1, 0),
                    Instruction::new(Integer, 1, 3, 0),
                    Instruction::new(ResultRow, 3, 1, 0),
                ],
                1,
            );
            bind(&mut vm, [input]);
            assert_eq!(row(&mut vm, &mut host)[0].as_integer(), Some(expected));
            if expected == 1 {
                assert!(matches!(
                    vm.register(Register(1)).unwrap().value_ref().unwrap(),
                    ValueRef::Text(b"9007199254740993", _)
                ));
            }
        }
    }

    #[test]
    fn utf16_string8_retries_the_retained_converted_literal_after_toobig() {
        let mut host = Host {
            encoding: Encoding::Utf16Le,
            length_limit: Some(ValueLengthLimit::new(4)),
            ..Host::default()
        };
        let mut vm = vm(
            &host,
            [
                with_p4(
                    Instruction::new(Opcode::String8, 0, 1, 0),
                    P4::Bytes(Arc::from(&b"abc"[..])),
                ),
                Instruction::new(Opcode::ResultRow, 1, 1, 0),
            ],
            1,
        );
        assert_eq!(vm.step(&mut host).err().unwrap().code, ResultCode::TOOBIG);
        let op = vm.active_instruction(Pc(0)).unwrap();
        assert_eq!((op.opcode, op.p1), (Opcode::String8, Operand::Int(6)));
        assert!(matches!(&op.p4, P4::Bytes(bytes) if bytes.as_ref() == b"a\0b\0c\0"));
        assert_eq!(vm.reset(&mut host).unwrap_err().code, ResultCode::TOOBIG);
        host.length_limit.as_ref().unwrap().set(100);
        assert_eq!(
            row(&mut vm, &mut host)[0].cached_text(),
            Some((&b"a\0"[..], Encoding::Utf16Le))
        );
    }

    #[test]
    fn utf16_numeric_stringification_clears_bind_origin_on_live_operands() {
        use Opcode::*;
        for encoding in [Encoding::Utf8, Encoding::Utf16Le] {
            for operation in [
                Instruction::new(Concat, 2, 1, 1),
                with_p5(
                    Instruction::new(Eq, 2, 3, 1),
                    core::sqliteint::Affinity::Text as u8,
                ),
            ] {
                let mut host = Host {
                    encoding,
                    ..Host::default()
                };
                let mut vm = vm(
                    &host,
                    [
                        Instruction::new(Variable, 1, 1, 0),
                        Instruction::new(Variable, 2, 2, 0),
                        operation.clone(),
                        Instruction::new(ResultRow, 1, 1, 0),
                    ],
                    1,
                );
                let bytes = if encoding == Encoding::Utf8 {
                    b"7".to_vec()
                } else {
                    b"7\0".to_vec()
                };
                bind(
                    &mut vm,
                    [Value::Integer(7), Value::Text { bytes, encoding }],
                );
                let first = &row(&mut vm, &mut host)[0];
                assert_eq!(
                    crate::vdbeapi::value_frombind(first),
                    encoding == Encoding::Utf8
                );
                if operation.opcode == Eq {
                    assert_eq!(first.as_integer(), Some(7));
                } else {
                    assert_eq!(
                        first.cached_text().unwrap().0.len(),
                        if encoding == Encoding::Utf8 { 2 } else { 4 }
                    );
                }
            }
        }
    }

    #[test]
    fn permuted_comparison_uses_key_order_and_independent_sort_flags() {
        use Opcode::*;
        let mut host = Host::default();
        for (sort, decisive_left) in [
            (SortFlags::BIG_NULL, Instruction::new(Null, 0, 2, 0)),
            (SortFlags::DESC, Instruction::new(Integer, 1, 2, 0)),
        ] {
            let key = KeyInfo::Index {
                encoding: Encoding::Utf8,
                key_fields: 2,
                fields: vec![
                    KeyField {
                        collation: KeyCollation::IntrinsicBinary,
                        sort,
                    },
                    KeyField {
                        collation: KeyCollation::IntrinsicBinary,
                        sort: SortFlags::default(),
                    },
                ],
            };
            let mut vm = vm(
                &host,
                [
                    Instruction::new(Integer, 9, 1, 0),
                    decisive_left,
                    Instruction::new(Integer, 1, 3, 0),
                    Instruction::new(Integer, 2, 4, 0),
                    with_p4(
                        Instruction::new(Permutation, 0, 0, 0),
                        P4::IntArray(Arc::from([2, 1, 0])),
                    ),
                    with_p5(
                        with_p4(
                            Instruction::new(Compare, 1, 3, 2),
                            P4::KeyInfo(Arc::new(key)),
                        ),
                        OPFLAG_PERMUTE,
                    ),
                    Instruction::new(Jump, 7, 8, 9),
                    Instruction::new(ResultRow, 1, 1, 0),
                    Instruction::new(ResultRow, 2, 1, 0),
                    Instruction::new(ResultRow, 3, 1, 0),
                ],
                1,
            );
            assert_eq!(row(&mut vm, &mut host)[0].as_integer(), Some(1));
        }
    }

    #[test]
    fn record_round_trip_preserves_zero_tail_and_no_change_and_uses_column_default() {
        use Opcode::*;
        let mut host = Host::default();
        let mut vm = vm(
            &host,
            [
                Instruction::new(Integer, 0, 1, 0),
                Instruction::new(Integer, -32_769, 2, 0),
                Instruction::new(Variable, 1, 3, 0),
                Instruction::new(SCopy, 3, 4, 0),
                Instruction::new(SoftNull, 3, 0, 0),
                Instruction::new(MakeRecord, 1, 4, 5),
                Instruction::new(OpenPseudo, 0, 5, 5),
                Instruction::new(Column, 0, 0, 6),
                Instruction::new(Column, 0, 1, 7),
                Instruction::new(Column, 0, 2, 8),
                Instruction::new(Column, 0, 3, 9),
                with_p4(
                    Instruction::new(Column, 0, 4, 10),
                    P4::Value(Arc::new(Value::Integer(88))),
                ),
                Instruction::new(ResultRow, 5, 6, 0),
            ],
            6,
        );
        bind(
            &mut vm,
            [Value::BlobWithZeros {
                prefix: vec![0xab],
                tail: 5,
            }],
        );
        let values = row(&mut vm, &mut host);
        assert!(matches!(
            values[0].value_ref().unwrap(),
            ValueRef::Blob {
                prefix: [5, 8, 3, 10, 24, 0xff, 0x7f, 0xff, 0xab],
                zero_tail: 5,
                ..
            }
        ));
        assert_eq!(values[1].as_integer(), Some(0));
        assert_eq!(values[2].as_integer(), Some(-32_769));
        assert!(values[3].is_no_change());
        assert!(matches!(
            values[4].value_ref().unwrap(),
            ValueRef::Blob {
                prefix: [0xab, 0, 0, 0, 0, 0],
                ..
            }
        ));
        assert_eq!(values[5].as_integer(), Some(88));
    }

    #[test]
    fn soft_null_distinguishes_empty_zero_blob_from_materialized_empty_blob() {
        let mut host = Host::default();
        let mut statement = vm(
            &host,
            [
                Instruction::new(Opcode::Variable, 1, 1, 0),
                Instruction::new(Opcode::Variable, 2, 2, 0),
                Instruction::new(Opcode::SoftNull, 1, 0, 0),
                Instruction::new(Opcode::SoftNull, 2, 0, 0),
                Instruction::new(Opcode::ResultRow, 1, 2, 0),
            ],
            2,
        );
        bind(
            &mut statement,
            [Value::ZeroBlob(0), Value::Blob(Vec::new())],
        );
        let values = row(&mut statement, &mut host);
        assert!(values[0].is_no_change());
        assert_eq!(values[1].value_ref().unwrap(), ValueRef::Null);
    }

    #[test]
    fn leading_null_does_not_hide_a_spilled_header_read_error() {
        let mut header = [0; 36];
        header[0] = header.len() as u8;
        let mut cache = ColumnCache::default();
        let request = ColumnRequest {
            index: 0,
            flags: 0,
            limit: 32,
            encoding: Encoding::Utf8,
        };
        let error = DbError::new(ResultCode::IOERR, "header overflow page unavailable");
        let actual = read_column(&mut cache, false, 36, 16, &request, |offset, dest| {
            let offset = offset as usize;
            let end = offset + dest.len();
            if end > 16 {
                return Err(error.clone());
            }
            dest.copy_from_slice(&header[offset..end]);
            Ok(())
        });
        assert_eq!(actual.err(), Some(error));
        assert!(cache.columns.is_empty());

        // Reading the entire header still need not decode unrequested serial types.
        header[35] = 1;
        let result = read_column(&mut cache, false, 36, 16, &request, |offset, dest| {
            let offset = offset as usize;
            dest.copy_from_slice(&header[offset..offset + dest.len()]);
            Ok(())
        });
        assert!(matches!(result.unwrap(), ColumnRead::Value(Value::Null)));
        assert_eq!(cache.columns.len(), 1);
    }

    #[test]
    fn overflow_text_octet_length_uses_an_implicit_byte_count() {
        const LEN: u32 = 32 * 1024 * 1024 + 1;
        let mut header = [0; 10];
        let width = put_varint(&mut header[1..], u64::from(LEN) * 2 + 13).unwrap();
        header[0] = 1 + width;
        let header = &header[..usize::from(header[0])];
        let mut cache = ColumnCache::default();
        let mut request = ColumnRequest {
            index: 0,
            flags: u16::from(OPFLAG_BYTELENARG),
            limit: 32,
            encoding: Encoding::Utf16Le,
        };
        let read = |offset: u32, dest: &mut [u8]| {
            let offset = offset as usize;
            dest.copy_from_slice(
                header
                    .get(offset..offset + dest.len())
                    .expect("read TEXT payload"),
            );
            Ok(())
        };
        let size = LEN + header.len() as u32;
        let ColumnRead::Value(value @ Value::ZeroBlob(_)) =
            read_column(&mut cache, false, size, 20, &request, read).unwrap()
        else {
            panic!("expected an allocation-free byte count");
        };
        let cell = Mem::from_value(value, ValueSettings::default());
        let mut arg = cell.callback_value().copy_cell().unwrap();
        assert_eq!(arg.value_bytes(Encoding::Utf8).unwrap(), LEN as usize);

        request.flags = u16::from(OPFLAG_TYPEOFARG);
        assert!(matches!(
            read_column(&mut cache, true, size, 20, &request, read).unwrap(),
            ColumnRead::Value(Value::Text { bytes, encoding: Encoding::Utf16Le }) if bytes.is_empty()
        ));
    }

    #[test]
    fn column_on_live_btrees_redirects_seeks_and_discards_stale_offsets() {
        use crate::exec::sorter_index_schema::{IndexAccess, IndexRecords};
        struct Records(Option<DbError>);
        impl IndexRecords for Records {
            fn unpack(
                &self,
                key: &KeyInfo,
                bytes: &[u8],
                limit: usize,
                out: &mut Vec<Value>,
            ) -> DbResult<()> {
                record_unpack(key, bytes, out)?;
                out.truncate(limit);
                Ok(())
            }

            fn compare(
                &self,
                bytes: &[u8],
                key: &mut core::sqliteint::UnpackedRecord<'_>,
            ) -> DbResult<Ordering> {
                if let Some(error) = &self.0 {
                    return Err(error.clone());
                }
                record_compare(bytes, key, &mut |_, _, _, _| {
                    panic!("unexpected named collation")
                })
            }

            fn equal_field(&self, _: &KeyInfo, _: usize, _: &Value, _: &Value) -> DbResult<bool> {
                panic!("unexpected index recovery")
            }
        }

        struct Admitted<'a, 'locks> {
            host: Host,
            tree: &'a mut Btree,
            guard: &'a BtreeGuard<'locks>,
            records: Records,
        }

        impl VmHost for Admitted<'_, '_> {
            fn interrupt_flag(&self) -> &InterruptFlag {
                &self.host.interrupt
            }

            fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
                assert!(matches!(source, BtreeSource::Database(DbId::MAIN)));
                Ok((self.tree, self.guard))
            }

            fn column_index_access(&mut self, source: BtreeSource) -> DbResult<IndexAccess<'_>> {
                assert_eq!(source, BtreeSource::Database(DbId::MAIN));
                Ok(IndexAccess {
                    tree: self.tree,
                    guard: self.guard,
                    records: &self.records,
                })
            }

            fn trigger_counters(&self) -> TriggerCounters {
                self.host.trigger_counters()
            }

            fn publish_trigger_changes(&mut self, changes: i64) {
                self.host.publish_trigger_changes(changes);
            }

            fn restore_trigger_counters(&mut self, counters: TriggerCounters) {
                self.host.restore_trigger_counters(counters);
            }

            fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome {
                self.host.finish_statement(halt)
            }
        }

        fn put_row(
            tree: &mut Btree,
            guard: &BtreeGuard<'_>,
            writer: &mut BtCursor,
            rowid: i64,
            data: &[u8],
        ) {
            insert(
                tree,
                guard,
                writer,
                &BtreePayload::Table {
                    rowid,
                    data,
                    zero_tail: 0,
                },
                InsertHint {
                    flags: 0,
                    seek: Ordering::Equal,
                },
                None,
            )
            .unwrap();
        }

        let mut locks = BtreeLocks::default();
        let mut tree = open(
            &mut locks,
            Arc::new(UnixVfs::default()),
            None,
            BTREE_MEMORY,
            OpenFlags::READ_WRITE | OpenFlags::CREATE,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        begin_transaction(
            &mut tree,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();

        let table_root = create_table(&tree, &guard, BTREE_INTKEY).unwrap();
        let mut writer = open_cursor_locked(&tree, &guard, table_root, BTREE_WRCSR, None).unwrap();
        put_row(&mut tree, &guard, &mut writer, 1, &[3, 8, 15, b'x']);
        put_row(&mut tree, &guard, &mut writer, 2, &[3, 8, 15, b'y']);
        let mut table = open_cursor_locked(&tree, &guard, table_root, 0, None).unwrap();
        assert_eq!(
            table.seek_table(&tree, &guard, 1, false).unwrap(),
            Ordering::Equal
        );

        let index_root = create_table(&tree, &guard, BTREE_BLOBKEY).unwrap();
        let key = Arc::new(KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 1,
            fields: (0..2)
                .map(|_| KeyField {
                    collation: KeyCollation::IntrinsicBinary,
                    sort: SortFlags::default(),
                })
                .collect(),
        });
        let mut index =
            open_cursor_locked(&tree, &guard, index_root, BTREE_WRCSR, Some(key.clone())).unwrap();
        let mut compare = |bytes: &[u8], key: &mut core::sqliteint::UnpackedRecord<'_>| {
            record_compare(bytes, key, &mut |_, _, _, _| {
                panic!("unexpected named collation")
            })
        };
        insert(
            &mut tree,
            &guard,
            &mut index,
            &BtreePayload::Index {
                encoded_key: &[3, 1, 1, 77, 2],
                unpacked_key: &[Value::Integer(77), Value::Integer(2)],
            },
            InsertHint {
                flags: 0,
                seek: Ordering::Equal,
            },
            Some(IndexRecordOps {
                unpack: &mut record_unpack,
                compare: &mut compare,
            }),
        )
        .unwrap();
        index.first(&tree, &guard).unwrap();
        let mut index_writer =
            open_cursor_locked(&tree, &guard, index_root, BTREE_WRCSR, Some(key.clone())).unwrap();

        let mut host = Admitted {
            host: Host::default(),
            tree: &mut tree,
            guard: &guard,
            records: Records(None),
        };
        let mut statement = vm(&host, [], 0);
        let source = BtreeSource::Database(DbId::MAIN);
        let (frame, _) = statement.register_frame_mut();
        for (i, cursor, key) in [(0, table, None), (1, index, Some(key))] {
            frame.cursors[i] = Some(CursorSlot {
                cursor: VmCursor::Btree { source, cursor },
                null_row: false,
                sequence: 0,
                execution: crate::vdbe::CursorExecution {
                    key,
                    ..Default::default()
                },
            });
        }
        let slot = open_cursor(&mut frame.cursors[0]).unwrap();
        slot.execution.record_deferred_seek(DeferredSeek {
            rowid: 2,
            index: CursorId(1),
            map: Some(Arc::from([2, 1, 0])),
        });
        let covered = Instruction::new(Opcode::Column, 0, 0, 1);
        let uncovered = with_p4(
            Instruction::new(Opcode::Column, 0, 1, 2),
            P4::Value(Arc::new(Value::Integer(-1))),
        );

        assert!(matches!(
            run(&mut statement, &covered, &mut host).unwrap(),
            Flow::Next
        ));
        assert_eq!(
            statement.register(Register(1)).unwrap().as_integer(),
            Some(77)
        );
        for (rowid, value) in [(1, 55), (3, 99)] {
            insert(
                host.tree,
                &guard,
                &mut index_writer,
                &BtreePayload::Index {
                    encoded_key: &[3, 1, 1, value, rowid],
                    unpacked_key: &[
                        Value::Integer(i64::from(value)),
                        Value::Integer(i64::from(rowid)),
                    ],
                },
                InsertHint {
                    flags: 0,
                    seek: Ordering::Equal,
                },
                Some(IndexRecordOps {
                    unpack: &mut record_unpack,
                    compare: &mut compare,
                }),
            )
            .unwrap();
            let (frame, _) = statement.register_frame_mut();
            let VmCursor::Btree { cursor, .. } = &frame.cursors[1].as_ref().unwrap().cursor else {
                unreachable!()
            };
            assert!(sqlite3_btree_cursor_has_moved(Some(cursor)));
            if rowid == 3 {
                let error = DbError::new(ResultCode::IOERR, "restore index comparison failed");
                host.records.0 = Some(error.clone());
                assert!(
                    matches!(run(&mut statement, &covered, &mut host), Err(actual) if actual == error)
                );
                host.records.0 = None;
            } else {
                assert!(matches!(
                    run(&mut statement, &covered, &mut host).unwrap(),
                    Flow::Next
                ));
                assert_eq!(
                    statement.register(Register(1)).unwrap().as_integer(),
                    Some(77)
                );
            }
        }
        let (frame, _) = statement.register_frame_mut();
        let slot = open_cursor(&mut frame.cursors[0]).unwrap();
        assert!(slot.execution.deferred.is_some());
        let VmCursor::Btree { cursor, .. } = &mut slot.cursor else {
            unreachable!()
        };
        assert_eq!(cursor.integer_key(host.tree, &guard).unwrap(), 1);

        assert!(matches!(
            run(&mut statement, &uncovered, &mut host).unwrap(),
            Flow::Next
        ));
        assert_eq!(
            statement
                .register(Register(2))
                .unwrap()
                .value_ref()
                .unwrap(),
            ValueRef::Text(b"y", Encoding::Utf8)
        );
        let (frame, _) = statement.register_frame_mut();
        let slot = open_cursor(&mut frame.cursors[0]).unwrap();
        assert!(slot.execution.deferred.is_none());
        assert_eq!(slot.execution.column_cache.columns[1].offset, 3);

        let mut overflow = [0; 5004];
        overflow[0] = 4;
        overflow[1] = 8; // Integer zero, stored without a payload.
        assert_eq!(put_varint(&mut overflow[2..], 13 + 2 * 5000).unwrap(), 2);
        overflow[4..].fill(b'x');
        put_row(host.tree, &guard, &mut writer, 2, &overflow);
        for _ in 0..2 {
            run(&mut statement, &uncovered, &mut host).unwrap();
            assert_eq!(
                statement.register(Register(2)).unwrap().cached_text(),
                Some((&overflow[4..], Encoding::Utf8))
            );
        }

        // A different writer saves the table cursor's position. Re-reading
        // must restore the cursor and use the replacement row's new layout.
        put_row(
            host.tree,
            &guard,
            &mut writer,
            2,
            &[3, 18, 15, 1, 2, 3, b'z'],
        );
        for _ in 0..2 {
            assert!(matches!(
                run(&mut statement, &uncovered, &mut host).unwrap(),
                Flow::Next
            ));
            assert_eq!(
                statement
                    .register(Register(2))
                    .unwrap()
                    .value_ref()
                    .unwrap(),
                ValueRef::Text(b"z", Encoding::Utf8)
            );
        }
        let earlier_field = Instruction::new(Opcode::Column, 0, 0, 1);
        run(&mut statement, &earlier_field, &mut host).unwrap();
        assert!(matches!(
            statement
                .register(Register(1))
                .unwrap()
                .value_ref()
                .unwrap(),
            ValueRef::Blob {
                prefix: &[1, 2, 3],
                zero_tail: 0,
                ..
            }
        ));

        assert_eq!(
            writer.seek_table(host.tree, &guard, 2, false).unwrap(),
            Ordering::Equal
        );
        delete(host.tree, &guard, &mut writer, 0, None).unwrap();
        assert!(matches!(
            run(&mut statement, &uncovered, &mut host).unwrap(),
            Flow::Next
        ));
        assert_eq!(
            statement
                .register(Register(2))
                .unwrap()
                .value_ref()
                .unwrap(),
            ValueRef::Null
        );

        let (frame, _) = statement.register_frame_mut();
        for slot in frame.cursors {
            let VmCursor::Btree { cursor, .. } = slot.take().unwrap().cursor else {
                unreachable!()
            };
            close_cursor(host.tree, &guard, cursor).unwrap();
        }
        close_cursor(host.tree, &guard, writer).unwrap();
        close_cursor(host.tree, &guard, index_writer).unwrap();
        drop(guard);
        close(
            &mut locks,
            tree,
            ClosePolicy::NoCheckpoint,
            &InterruptFlag::default(),
        )
        .unwrap();
    }

    #[test]
    fn overflow_length_skips_payload_and_bad_headers_do_not_publish_fields() {
        let mut cache = ColumnCache::default();
        let mut request = ColumnRequest {
            index: 0,
            flags: u16::from(OPFLAG_LENGTHARG),
            limit: 32,
            encoding: Encoding::Utf8,
        };
        let header = [3, 0x88, 0x0c]; // 512-byte BLOB
        let read = |offset: u32, dest: &mut [u8]| {
            let offset = offset as usize;
            let bytes = header
                .get(offset..offset + dest.len())
                .expect("overflow was read");
            dest.copy_from_slice(bytes);
            Ok(())
        };
        assert!(matches!(
            read_column(&mut cache, false, 515, 20, &request, read).unwrap(),
            ColumnRead::Value(Value::ZeroBlob(512))
        ));
        request.flags = 0;
        assert_eq!(
            read_column(&mut cache, true, 515, 20, &request, read)
                .err()
                .unwrap()
                .code,
            ResultCode::TOOBIG
        );
        let malformed = [3, 8, 1];
        request.index = 1;
        assert!(matches!(
            read_column(&mut cache, false, 3, 3, &request, |offset, dest| {
                let offset = offset as usize;
                dest.copy_from_slice(&malformed[offset..offset + dest.len()]);
                Ok(())
            })
            .unwrap(),
            ColumnRead::MalformedRecord
        ));
        assert!(cache.columns.is_empty());
    }

    #[test]
    fn strict_type_check_preserves_schema_error_and_reports_storage_class() {
        use Opcode::{ResultRow, TypeCheck, Variable};
        let mut host = Host {
            table: Some(Table {
                name: Box::from(&b"strict_tab"[..]),
                columns: vec![SchemaColumn {
                    name: Box::from(&b"n"[..]),
                    declared_type: None,
                    standard_type: ColumnType::Int,
                    collation: None,
                    affinity: Affinity::Integer,
                    not_null: ConflictAction::None,
                    size_estimate: 0,
                    name_hash: 0,
                    default_index: None,
                    flags: ColumnFlags::default(),
                }],
                indexes: Vec::new(),
                affinities: Vec::new(),
                checks_or_view_column_names: Default::default(),
                root: SchemaRoot::Unassigned,
                flags: TableFlags::STRICT,
                integer_primary_key_column: None,
                non_virtual_columns: 1,
                row_estimate: 0,
                row_size_estimate: 0,
                key_conflict: ConflictAction::None,
                kind: TableKind::Ordinary {
                    add_column_offset: 0,
                    foreign_keys: Vec::new(),
                    defaults: Default::default(),
                },
                triggers: Vec::new(),
                schema: SchemaId(0),
                column_hashes: [0; 16],
            }),
            ..Host::default()
        };
        let ops = || {
            [
                Instruction::new(Variable, 1, 1, 0),
                with_p4(Instruction::new(TypeCheck, 1, 1, 0), P4::Table(TableId(0))),
                Instruction::new(ResultRow, 1, 1, 0),
            ]
        };
        let mut statement = vm(&host, ops(), 1);
        bind(&mut statement, [utf8(b"012")]);
        assert_eq!(row(&mut statement, &mut host)[0].as_integer(), Some(12));
        let mut statement = vm(&host, ops(), 1);
        bind(&mut statement, [utf8(b"12a")]);
        let error = statement.step(&mut host).err().unwrap();
        assert_eq!(error.code, CONSTRAINT_DATATYPE);
        assert_eq!(
            error.message_bytes(),
            b"cannot store TEXT value in INT column strict_tab.n"
        );
        host.expired = true;
        let mut statement = vm(&host, ops(), 1);
        assert!(
            matches!(statement.step(&mut host), Ok(Step::Reprepare(error)) if error.code == ResultCode::SCHEMA)
        );
    }
}
