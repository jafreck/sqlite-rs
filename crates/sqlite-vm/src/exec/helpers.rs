//! Shared register, cursor and diagnostic operations for VDBE execution.

use core::printf::{sqlite3_log, sqlite3_snprintf, PrintfArg, PrintfContext};
use core::sqliteint::{
    Affinity, CursorId, DbError, DbResult, Encoding, IntegerParse, Pc, Register, ResultCode,
};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use core::util::atoi64;
use core::vdbemem::{ByteLength, ByteSource, Mem, PayloadReader, ValueRef, ValueSettings};

use crate::opcodes::Opcode;
use crate::program::{invalid, Instruction, P4};
use crate::vdbe::{
    register_index, CursorExecution, CursorSlot, FrameView, TransactionCursorServices, VmCursor,
    VmHost, VmSite, VmState,
};
use crate::vdbeapi::{value_type, ValueType};
use crate::vdbeaux::part_02::{serial_get, serial_type_len};

pub(crate) fn update_hook_flags(host: &dyn TransactionCursorServices) -> Option<(bool, bool)> {
    let pre = host.has_pre_update_hook();
    let post = host.has_update_hook();
    (pre || post).then_some((pre, post))
}

pub(crate) fn is_sorter(cursor: &VmCursor) -> bool {
    matches!(cursor, VmCursor::Sorter(_))
}

/// Close the previous cursor before allocating/opening its replacement, reusing
/// the slot's column storage. A failed open leaves the slot empty.
pub(crate) fn allocate_cursor<'a>(
    frame: &'a mut FrameView<'_>,
    id: CursorId,
    fields: u32,
    host: &mut dyn VmHost,
    open: impl FnOnce(&mut dyn VmHost) -> DbResult<VmCursor>,
) -> DbResult<&'a mut CursorSlot> {
    let slot = frame.cursor_slot(id)?;
    let mut columns = CursorSlot::close(slot, host)?;
    columns.clear();
    if let Err(error) = columns.try_reserve_exact(fields as usize) {
        if let Some(memory) = host.connection_memory() {
            memory.oom_fault();
        }
        return Err(error.into());
    }

    let cursor = open(host)?;
    let mut execution = CursorExecution::default();
    execution.column_cache.columns = columns;
    Ok(slot.insert(CursorSlot {
        cursor,
        null_row: false,
        sequence: 0,
        execution,
    }))
}

/// Register moves need no post-move deep copy: a frame cell either owns/shares
/// its bytes or borrows static storage. No page-scoped borrow can enter it.
pub(crate) fn move_deephemeralized(dest: &mut Mem<'static>, source: &mut Mem<'static>) {
    dest.move_from(source);
}

/// Taking the exclusive borrow is the safe equivalent of memAboutToChange:
/// slice borrows cannot survive a write, and SCopy shares ownership instead.
fn mem_about_to_change(vm: &mut VmState, register: Register) -> DbResult<&mut Mem<'static>> {
    vm.register_mut(register)
}

pub(crate) fn out2_prerelease<'a>(
    vm: &'a mut VmState,
    op: &Instruction,
) -> DbResult<&'a mut Mem<'static>> {
    let out = mem_about_to_change(vm, op.p2.as_register()?)?;
    out2_prerelease_with_clear(out);
    Ok(out)
}

fn out2_prerelease_with_clear(out: &mut Mem<'_>) {
    // The setter releases owned resources and retains reusable register capacity.
    out.set_int64(0);
}

pub(crate) fn apply_numeric_affinity(value: &mut Mem<'_>, try_for_int: bool) -> DbResult<()> {
    // Mem owns the representation flags and the exact-integer fallback (alsoAnInt).
    value.apply_numeric_affinity(try_for_int)
}

pub(crate) fn apply_affinity(
    value: &mut Mem<'_>,
    affinity: Affinity,
    encoding: Encoding,
) -> DbResult<()> {
    value.apply_affinity(affinity, encoding)
}

pub fn value_apply_affinity(
    value: &mut Mem<'_>,
    affinity: Affinity,
    encoding: Encoding,
) -> DbResult<()> {
    apply_affinity(value, affinity, encoding)
}

/// The caller lends exclusive access under its connection admission, if any.
pub fn value_numeric_type(value: &mut Mem<'_>) -> DbResult<ValueType> {
    match value_type(value)? {
        ValueType::Text => {
            apply_numeric_affinity(value, false)?;
            value_type(value)
        }
        class => Ok(class),
    }
}

/// Arithmetic inspects a number without replacing the input's SQL storage class.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Numeric {
    Null,
    Integer(i64),
    IntReal(i64),
    Real(f64),
}

pub(crate) fn numeric_type(value: &mut Mem<'_>) -> DbResult<Numeric> {
    Ok(match value.value_ref()? {
        ValueRef::Null | ValueRef::NoChange => Numeric::Null,
        ValueRef::Integer(i) => Numeric::Integer(i),
        ValueRef::IntReal(i) => Numeric::IntReal(i),
        ValueRef::Real(r) => Numeric::Real(r),
        _ => return compute_numeric_type(value),
    })
}

fn compute_numeric_type(value: &mut Mem<'_>) -> DbResult<Numeric> {
    value.expand_blob()?;
    let (real, status) = value.real_value_rc()?;
    if status & 2 == 0 {
        let (bytes, enc) = match value.value_ref()? {
            ValueRef::Text(bytes, enc)
            | ValueRef::Blob {
                prefix: bytes,
                encoding: enc,
                ..
            } => (bytes, enc),
            _ => return Err(invalid("numeric parsing requires TEXT or BLOB")),
        };
        match atoi64(bytes, enc) {
            IntegerParse::Exact(i) => return Ok(Numeric::Integer(i)),
            IntegerParse::NotInteger(i) | IntegerParse::TrailingText(i) if status <= 0 => {
                return Ok(Numeric::Integer(i));
            }
            _ => {}
        }
    }
    Ok(Numeric::Real(real))
}

fn native_word(bytes: &[u8]) -> u64 {
    let mut word = [0; 8];
    word[..bytes.len()].copy_from_slice(bytes);
    u64::from_ne_bytes(word)
}

/// Bloom hash for keys whose TEXT fields use BINARY collation.
pub(crate) fn filter_hash(registers: &[Mem<'_>], op: &Instruction) -> DbResult<u64> {
    let P4::Int32(fields) = op.p4 else {
        return Err(invalid("bloom filter P4 must be a field count"));
    };
    let count =
        usize::try_from(fields).map_err(|_| invalid("negative bloom filter field count"))?;
    if count == 0 {
        return Ok(0);
    }
    let first = register_index(op.p3.as_register()?, registers.len())?;
    let end = first
        .checked_add(count)
        .filter(|&end| end <= registers.len())
        .ok_or_else(|| invalid("bloom filter key exceeds the register frame"))?;
    registers[first..end].iter().try_fold(0_u64, |hash, cell| {
        let contribution = match cell.value_ref()? {
            ValueRef::Integer(i) | ValueRef::IntReal(i) => i as u64,
            ValueRef::Real(_) => cell.int_value() as u64,
            ValueRef::Text(bytes, _) if bytes.len() >= 8 => (bytes.len() as u64)
                .wrapping_add(native_word(&bytes[..8]))
                .wrapping_add(native_word(&bytes[bytes.len() - 8..])),
            ValueRef::Text(bytes, _) => (bytes.len() as u64).wrapping_add(native_word(bytes)),
            ValueRef::Blob {
                prefix, zero_tail, ..
            } => (prefix.len() as u64)
                .wrapping_add(zero_tail)
                .wrapping_add(native_word(&prefix[..prefix.len().min(8)])),
            ValueRef::Null | ValueRef::NoChange => 0,
        };
        Ok(hash.wrapping_add(contribution))
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct OverflowColumn {
    pub index: u32,
    pub serial: u32,
    pub offset: u32,
}

#[derive(Default)]
pub(crate) struct OverflowColumnCache(Option<OverflowEntry>);

#[derive(Default)]
pub(crate) struct FrameOverflowCaches(Vec<(CursorId, OverflowColumnCache)>);

impl FrameOverflowCaches {
    pub(crate) fn invalidate(&mut self, cursor: CursorId) {
        if let Some(index) = self.0.iter().position(|(id, _)| *id == cursor) {
            self.0.swap_remove(index);
        }
    }

    pub(crate) fn get_mut(&mut self, cursor: CursorId) -> DbResult<&mut OverflowColumnCache> {
        let index = if let Some(index) = self.0.iter().position(|(id, _)| *id == cursor) {
            index
        } else {
            self.0.try_reserve(1)?;
            self.0.push((cursor, OverflowColumnCache::default()));
            self.0.len() - 1
        };
        Ok(&mut self.0[index].1)
    }

    pub(crate) fn clear(&mut self) {
        self.0.clear();
    }

    pub(crate) fn buffer_bytes(&self) -> usize {
        self.0.capacity() * std::mem::size_of::<(CursorId, OverflowColumnCache)>()
    }
}

struct OverflowEntry {
    column: OverflowColumn,
    payload_offset: u64,
    value: Mem<'static>,
}

/// Read a column whose contents extend beyond the local page. Index cursors
/// and pseudo-cursors do not supply a table overflow cache.
pub(crate) fn vdbe_column_from_overflow(
    column: OverflowColumn,
    table_cache: Option<(&mut OverflowColumnCache, u64)>,
    max_record_size: u64,
    read: impl FnOnce(u32, &mut [u8]) -> DbResult<()>,
    dest: &mut Mem<'static>,
) -> DbResult<()> {
    let amount = serial_type_len(column.serial);
    let len = amount as usize;
    let encoding = dest.encoding();
    let limit = dest.length_limit();
    if len > limit {
        return Err(DbError::new(ResultCode::TOOBIG, "string or blob too big"));
    }
    if let Some((cache, payload_offset)) = table_cache.filter(|_| len > 4000) {
        if !cache.0.as_ref().is_some_and(|entry| {
            entry.column == column
                && entry.payload_offset == payload_offset
                && entry.value.encoding() == encoding
        }) {
            cache.0 = None;
            let mut value = Mem::new(ValueSettings {
                length_limit: limit,
                ..ValueSettings::default()
            });
            read_overflow_value(column, len, encoding, true, read, &mut value)?;
            cache.0 = Some(OverflowEntry {
                column,
                payload_offset,
                value,
            });
        }
        let entry = cache.0.as_mut().expect("overflow cache populated");
        dest.copy_shared_from(&mut entry.value)
    } else {
        if len >= SQLITE_MAX_ALLOCATION_SIZE {
            return Err(DbError::new(
                ResultCode::NOMEM,
                "overflow field is too large to allocate",
            ));
        }
        if u64::from(column.offset) + u64::from(amount) > max_record_size {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "record payload exceeds maximum size",
            ));
        }
        read_overflow_value(column, len, encoding, false, read, dest)
    }
}

fn read_overflow_value(
    column: OverflowColumn,
    len: usize,
    encoding: Encoding,
    cached: bool,
    read: impl FnOnce(u32, &mut [u8]) -> DbResult<()>,
    dest: &mut Mem<'_>,
) -> DbResult<()> {
    if column.serial < 12 {
        let mut bytes = [0; 8];
        if len != 0 {
            read(column.offset, &mut bytes[..len])?;
        }
        dest.set_value(serial_get(column.serial, &bytes[..len], encoding)?);
        return dest.change_encoding(encoding);
    }
    let capacity = len
        .checked_add(3)
        .filter(|&size| size <= SQLITE_MAX_ALLOCATION_SIZE)
        .ok_or_else(|| {
            DbError::new(ResultCode::NOMEM, "overflow field is too large to allocate")
        })?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(capacity)?;
    bytes.resize(capacity, 0);
    if len != 0 {
        read(column.offset, &mut bytes[..len])?;
    }
    let text = column.serial & 1 != 0;
    dest.set_str(
        Some(ByteSource::Owned(bytes)),
        ByteLength::Exact(len),
        text.then_some(encoding),
        true,
    )?;
    if !text {
        dest.change_encoding(encoding)?;
    } else if cached || encoding == Encoding::Utf8 {
        dest.nul_terminate()?;
    }
    Ok(())
}

/// Compare the packed index entry, not its decoded SQL values. On equality
/// consume the candidate (the successful skip-delete path of OP_IdxDelete).
pub(crate) fn vdbe_index_key_compare(
    reader: &dyn PayloadReader,
    payload_size: u32,
    candidate: &mut Mem<'_>,
) -> DbResult<bool> {
    let prefix = match candidate.value_ref()? {
        ValueRef::Blob { prefix, .. } if prefix.len() == payload_size as usize => prefix,
        ValueRef::Blob { .. } | ValueRef::Null | ValueRef::NoChange => return Ok(false),
        _ => return Err(invalid("index key comparison requires a BLOB or NULL")),
    };
    let mut actual = Mem::default();
    actual.from_btree_zero_offset(reader, payload_size)?;
    let ValueRef::Blob { prefix: key, .. } = actual.value_ref()? else {
        return Err(invalid("index payload did not produce a BLOB"));
    };
    if prefix != key {
        return Ok(false);
    }
    candidate.set_null();
    Ok(true)
}

fn abort_prefix<'a>(init: Option<&Instruction>, buffer: &'a mut [u8; 100]) -> DbResult<&'a [u8]> {
    let name = match init {
        Some(Instruction {
            opcode: Opcode::Init,
            p4: P4::Bytes(comment),
            ..
        }) => comment.strip_prefix(b"-- "),
        _ => None,
    };
    let Some(name) = name else {
        return Ok(b"/* unknown trigger */ ");
    };
    let len = sqlite3_snprintf(
        buffer,
        b"/* %s */ ",
        &[PrintfArg::Text(Some(name))],
        &mut PrintfContext::default(),
    )?;
    Ok(&buffer[..len])
}

pub(crate) fn vdbe_log_abort(vm: &VmState, site: VmSite, error: &DbError) -> DbResult<()> {
    let mut buffer = [0; 100];
    let prefix = if site.frame_depth == 0 {
        b"".as_slice()
    } else {
        abort_prefix(vm.active_program().instruction(Pc(0)), &mut buffer)?
    };
    sqlite3_log(
        error.code,
        b"statement aborts at %d: %s; [%s%s]",
        &[
            PrintfArg::Integer(i64::from(site.pc.0)),
            PrintfArg::Text(Some(error.message_bytes())),
            PrintfArg::Text(Some(prefix)),
            PrintfArg::Text(vm.saved_sql()),
        ],
        &mut PrintfContext::default(),
    )
}

pub(crate) fn vdbe_mem_type_name(value: &Mem<'_>) -> DbResult<&'static str> {
    Ok(match value_type(value)? {
        ValueType::Integer => "INT",
        ValueType::Float => "REAL",
        ValueType::Text => "TEXT",
        ValueType::Blob => "BLOB",
        ValueType::Null => "NULL",
    })
}

// SQLite's maximum-blob and branch instrumentation is a test-build facility.
#[cfg(test)]
fn update_max_blobsize(maximum: &mut usize, value: &Mem<'_>) -> DbResult<()> {
    let len = match value.cached_text() {
        Some((bytes, _)) => bytes.len(),
        None => match value.value_ref()? {
            ValueRef::Blob { prefix, .. } => prefix.len(),
            _ => return Ok(()),
        },
    };
    *maximum = (*maximum).max(len);
    Ok(())
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum BranchKind {
    TwoWay = 2,
    Nullable = 3,
    Jump = 4,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BranchDirection {
    First,
    Second,
    Third,
}

#[cfg(test)]
fn vdbe_branch_taken(
    source: u32,
    direction: BranchDirection,
    kind: BranchKind,
    emit: impl FnOnce(u32, u8, BranchKind),
) {
    debug_assert!(kind != BranchKind::TwoWay || direction != BranchDirection::Third);
    let direction = 1 << direction as u8;
    let flags = (source >> 24) as u8;
    debug_assert_eq!(flags & direction, 0);
    let mut covered = flags | direction;
    match kind {
        BranchKind::TwoWay => covered |= 0x04,
        BranchKind::Jump => {
            covered |= 0x08;
            if flags & 0x08 != 0 && covered & 0x05 != 0 {
                covered |= 0x05;
            }
        }
        BranchKind::Nullable => {}
    }
    emit(source & 0x00ff_ffff, covered, kind);
}

#[cfg(test)]
mod tests {
    use std::{
        cell::Cell,
        sync::{
            atomic::{AtomicUsize, Ordering},
            Arc, Mutex,
        },
    };

    use core::global::SQLITE3_CONFIG;
    use core::sqliteint::{FuncDestructor, InterruptFlag, LogSink, Value, VirtualTableId};

    use crate::program::{ProgramBuilder, ProgramLayout};
    use crate::vdbe::{CachedColumn, HaltContext, HaltOutcome, TriggerCounters, VirtualCursorId};

    use super::*;

    const IOERR_READ: ResultCode = ResultCode(ResultCode::IOERR.0 | (1 << 8));

    fn cell(value: Value) -> Mem<'static> {
        Mem::from_value(value, ValueSettings::default())
    }

    fn text(bytes: &[u8], encoding: Encoding) -> Mem<'static> {
        cell(Value::Text {
            bytes: bytes.to_vec(),
            encoding,
        })
    }

    #[test]
    fn numeric_affinity_and_arithmetic_do_not_share_coercion_rules() {
        let utf8 = Encoding::Utf8;
        let mut decimal = text(b"48.00", utf8);
        assert_eq!(numeric_type(&mut decimal).unwrap(), Numeric::Real(48.0));
        assert_eq!(decimal.cached_text(), Some((b"48.00".as_slice(), utf8)));
        assert_eq!(value_numeric_type(&mut decimal).unwrap(), ValueType::Float);
        assert_eq!(decimal.cached_text(), None);
        assert_eq!(vdbe_mem_type_name(&decimal).unwrap(), "REAL");

        let mut exponent = text(b"4.8e1", utf8);
        value_apply_affinity(&mut exponent, Affinity::Real, utf8).unwrap();
        assert_eq!(exponent.as_integer(), Some(48));

        for (encoded, expected) in [
            (b"9007199254740993".as_slice(), i64::pow(2, 53) + 1),
            (b"-9223372036854775808", i64::MIN),
        ] {
            let mut value = text(encoded, utf8);
            assert_eq!(value_numeric_type(&mut value).unwrap(), ValueType::Integer);
            assert_eq!(value.as_integer(), Some(expected));
        }
        let mut oversized = text(b"9223372036854775808", utf8);
        assert_eq!(
            value_numeric_type(&mut oversized).unwrap(),
            ValueType::Float
        );

        let mut infinity = text(b"Inf", utf8);
        assert_eq!(
            numeric_type(&mut infinity).unwrap(),
            Numeric::Real(f64::INFINITY)
        );
        assert_eq!(value_numeric_type(&mut infinity).unwrap(), ValueType::Text);

        let mut malformed = text(b"\x00-\x001\x002\x00x", Encoding::Utf16Be);
        assert_eq!(numeric_type(&mut malformed).unwrap(), Numeric::Integer(-12));
        assert_eq!(value_numeric_type(&mut malformed).unwrap(), ValueType::Text);
        let mut blob = cell(Value::BlobWithZeros {
            prefix: b"42".to_vec(),
            tail: 2,
        });
        // AtoF stops at the first zero byte; Atoi64 checks the full BLOB.
        assert_eq!(numeric_type(&mut blob).unwrap(), Numeric::Real(42.0));
        assert_eq!(value_numeric_type(&mut blob).unwrap(), ValueType::Blob);
        assert_eq!(
            blob.value_ref().unwrap(),
            ValueRef::Blob {
                prefix: b"42\0\0",
                zero_tail: 0,
                encoding: utf8,
            }
        );
    }

    #[test]
    fn bloom_hash_uses_only_the_register_span_and_keeps_implicit_zeros() {
        let cells = [
            cell(Value::Integer(99)),
            cell(Value::IntReal(-2)),
            cell(Value::Real(5.75)),
            text(b"0123456789", Encoding::Utf8),
            cell(Value::BlobWithZeros {
                prefix: b"abc".to_vec(),
                tail: 10,
            }),
            cell(Value::Null),
        ];
        let mut op = Instruction::new(Opcode::Filter, 0, 0, 2);
        op.p4 = P4::Int32(5);
        let expected = 26_u64
            .wrapping_add(u64::from_ne_bytes(*b"01234567"))
            .wrapping_add(u64::from_ne_bytes(*b"23456789"))
            .wrapping_add(u64::from_ne_bytes(*b"abc\0\0\0\0\0"));
        assert_eq!(filter_hash(&cells, &op).unwrap(), expected);
        op.p4 = P4::Int32(6);
        assert!(filter_hash(&cells, &op).is_err());
    }

    #[test]
    fn overflow_cache_reuses_bytes_only_for_the_same_table_position() {
        let mut cache = OverflowColumnCache::default();
        let mut first = Mem::default();
        let mut out = Mem::default();
        let column = OverflowColumn {
            index: 3,
            serial: 13 + 2 * 4001,
            offset: 29,
        };
        let position = 100;
        vdbe_column_from_overflow(
            column,
            Some((&mut cache, position)),
            4096,
            |offset, bytes| {
                assert_eq!((offset, bytes.len()), (29, 4001));
                bytes.fill(b'a');
                bytes[2] = 0;
                Ok(())
            },
            &mut first,
        )
        .unwrap();
        vdbe_column_from_overflow(
            column,
            Some((&mut cache, position)),
            4096,
            |_, _| panic!("the same field should hit the cache"),
            &mut out,
        )
        .unwrap();
        assert_eq!(first.value_ref().unwrap(), out.value_ref().unwrap());
        let bytes = out.terminated_text(Encoding::Utf8).unwrap().unwrap();
        assert_eq!(bytes.len(), 4002);
        assert_eq!((bytes[2], bytes[4001]), (0, 0));

        let new_position = 200;
        let fault = DbError::new(IOERR_READ, "overflow unavailable");
        let error = vdbe_column_from_overflow(
            column,
            Some((&mut cache, new_position)),
            4096,
            |_, _| Err(fault.clone()),
            &mut out,
        )
        .unwrap_err();
        assert_eq!(error.code, fault.code);
        vdbe_column_from_overflow(
            column,
            Some((&mut cache, new_position)),
            4096,
            |_, bytes| {
                bytes.fill(b'b');
                Ok(())
            },
            &mut out,
        )
        .unwrap();
        assert_eq!(first.cached_text().unwrap().0[0], b'a');
        assert_eq!(out.cached_text().unwrap().0[0], b'b');
    }

    #[test]
    fn overflow_read_checks_limit_and_preserves_record_encoding() {
        let mut out = Mem::new(ValueSettings {
            length_limit: 4,
            ..ValueSettings::default()
        });
        out.change_encoding(Encoding::Utf16Le).unwrap();
        let column = OverflowColumn {
            index: 0,
            serial: 13 + 2 * 5,
            offset: 0,
        };
        let error =
            vdbe_column_from_overflow(column, None, 4, |_, _| panic!("over limit"), &mut out)
                .unwrap_err();
        assert_eq!(error.code, ResultCode::TOOBIG);
        let data = b"\xff\xfea\0";
        vdbe_column_from_overflow(
            OverflowColumn {
                serial: 13 + 2 * data.len() as u32,
                ..column
            },
            None,
            data.len() as u64,
            |_, bytes| {
                bytes.copy_from_slice(data);
                Ok(())
            },
            &mut out,
        )
        .unwrap();
        assert_eq!(
            out.cached_text(),
            Some((data.as_slice(), Encoding::Utf16Le))
        );
    }

    #[test]
    fn uncached_overflow_rejects_out_of_bounds_extent_before_reading() {
        let mut out = Mem::default();
        let column = OverflowColumn {
            index: 0,
            serial: 12 + 2 * 4,
            offset: u32::MAX - 1,
        };
        let error = vdbe_column_from_overflow(
            column,
            None,
            u64::from(u32::MAX),
            |_, _| panic!("out-of-bounds payload must not be read"),
            &mut out,
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode::CORRUPT);
    }

    struct Reader {
        local: &'static [u8],
        bytes: &'static [u8],
        reads: Cell<u32>,
        fail: bool,
    }

    impl PayloadReader for Reader {
        fn max_record_size(&self) -> u64 {
            self.bytes.len() as u64
        }

        fn local_payload(&self) -> &[u8] {
            self.local
        }

        fn read_payload(&self, offset: u32, output: &mut [u8]) -> DbResult<()> {
            self.reads.set(self.reads.get() + 1);
            assert_eq!(offset, 0);
            if self.fail {
                return Err(DbError::new(IOERR_READ, "broken overflow"));
            }
            output.copy_from_slice(self.bytes);
            Ok(())
        }
    }

    #[test]
    fn index_key_comparison_short_circuits_and_preserves_read_failures() {
        let local = Reader {
            local: b"key",
            bytes: b"key",
            reads: Cell::new(0),
            fail: true,
        };
        let mut candidate = cell(Value::Blob(b"kex".to_vec()));
        assert!(!vdbe_index_key_compare(&local, 3, &mut candidate).unwrap());
        candidate.set_value(Value::Blob(b"key".to_vec()));
        assert!(vdbe_index_key_compare(&local, 3, &mut candidate).unwrap());
        assert!(candidate.is_null());
        assert_eq!(local.reads.get(), 0);

        let mut overflow = Reader {
            local: b"k",
            ..local
        };
        candidate.set_value(Value::Blob(b"key".to_vec()));
        assert!(!vdbe_index_key_compare(&overflow, 2, &mut candidate).unwrap());
        assert_eq!(overflow.reads.get(), 0);
        let error = vdbe_index_key_compare(&overflow, 3, &mut candidate).unwrap_err();
        assert_eq!(error.code, IOERR_READ);
        assert!(!candidate.is_null());
        overflow.fail = false;
        assert!(vdbe_index_key_compare(&overflow, 3, &mut candidate).unwrap());
        assert!(candidate.is_null());
    }

    #[derive(Default)]
    struct Host {
        interrupt: InterruptFlag,
        closed: Vec<u64>,
        close_outcome: Option<DbResult<ResultCode>>,
        counters: TriggerCounters,
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn close_virtual_cursor_with_status(
            &mut self,
            id: VirtualCursorId,
        ) -> DbResult<ResultCode> {
            let status = self.close_outcome.take().unwrap_or(Ok(ResultCode::OK))?;
            self.closed.push(id.0);
            Ok(status)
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

        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }
    }

    #[derive(Default)]
    struct LegacyHost {
        interrupt: InterruptFlag,
        closed: Vec<u64>,
    }

    impl VmHost for LegacyHost {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn close_virtual_cursor(&mut self, id: VirtualCursorId) -> DbResult<()> {
            self.closed.push(id.0);
            Ok(())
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

    fn vm(host: &dyn VmHost) -> VmState {
        let mut program = ProgramBuilder::new(ProgramLayout {
            registers: 1,
            cursors: 1,
            ..ProgramLayout::default()
        });
        program
            .emit(Instruction::new(Opcode::Halt, 0, 0, 0))
            .unwrap();
        VmState::new(Arc::new(program.finish().unwrap()), host).unwrap()
    }

    fn virtual_cursor(id: u64) -> VmCursor {
        VmCursor::Virtual {
            table: VirtualTableId(1),
            cursor: VirtualCursorId(id),
        }
    }

    #[test]
    fn failed_cursor_replacement_ignores_xclose_status_and_leaves_the_slot_empty() {
        let mut host = Host {
            close_outcome: Some(Ok(ResultCode::ERROR)),
            ..Host::default()
        };
        let mut vm = vm(&host);
        let (mut frame, _) = vm.register_frame_mut();
        let id = CursorId(0);
        allocate_cursor(&mut frame, id, 4, &mut host, |_| Ok(virtual_cursor(7))).unwrap();

        let attempted_open = Cell::new(false);
        let error = allocate_cursor(&mut frame, id, 8, &mut host, |_| {
            attempted_open.set(true);
            Err(DbError::new(ResultCode::NOMEM, "virtual open failed"))
        })
        .err()
        .unwrap();
        assert!(attempted_open.get());
        assert_eq!(error.code, ResultCode::NOMEM);
        assert_eq!(host.closed, [7]);
        assert!(frame.cursor_slot(id).unwrap().is_none());
    }

    #[test]
    fn failed_virtual_cleanup_preserves_the_old_slot_for_a_retry() {
        let mut host = Host {
            close_outcome: Some(Err(DbError::new(IOERR_READ, "cursor close unavailable"))),
            ..Host::default()
        };
        let mut vm = vm(&host);
        let (mut frame, _) = vm.register_frame_mut();
        let id = CursorId(0);
        let slot =
            allocate_cursor(&mut frame, id, 4, &mut host, |_| Ok(virtual_cursor(7))).unwrap();
        slot.sequence = 12;
        slot.execution.column_cache.columns.push(CachedColumn {
            offset: 2,
            serial_type: 1,
        });

        let error = allocate_cursor(&mut frame, id, 4, &mut host, |_| {
            panic!("must not open a replacement before cleanup runs")
        })
        .err()
        .unwrap();
        assert_eq!(error.code, IOERR_READ);
        assert!(host.closed.is_empty());
        let old = frame.cursor_slot(id).unwrap().as_ref().unwrap();
        assert!(matches!(
            old.cursor,
            VmCursor::Virtual {
                cursor: VirtualCursorId(7),
                ..
            }
        ));
        assert_eq!(old.sequence, 12);
        assert_eq!(old.execution.column_cache.columns[0].offset, 2);

        let new = allocate_cursor(&mut frame, id, 4, &mut host, |_| Ok(virtual_cursor(8))).unwrap();
        assert_eq!(host.closed, [7]);
        assert_eq!(new.sequence, 0);
        assert!(new.execution.column_cache.columns.is_empty());
    }

    #[test]
    fn cursor_replacement_does_not_call_an_ambiguous_legacy_close() {
        let mut host = LegacyHost::default();
        let mut vm = vm(&host);
        let (mut frame, _) = vm.register_frame_mut();
        let id = CursorId(0);
        allocate_cursor(&mut frame, id, 0, &mut host, |_| Ok(virtual_cursor(7))).unwrap();
        let error = allocate_cursor(&mut frame, id, 0, &mut host, |_| {
            panic!("must not replace an unconsumed cursor")
        })
        .err()
        .unwrap();
        assert_eq!(error.code, ResultCode::MISUSE);
        assert!(frame.cursor_slot(id).unwrap().is_some());
        assert!(host.closed.is_empty());
    }

    #[test]
    fn integer_output_releases_moved_ownership_without_invalidating_a_shared_copy() {
        let mut vm = vm(&Host::default());
        let mut source = Mem::default();
        let mut alias = Mem::default();
        let drops = Arc::new(AtomicUsize::new(0));
        let observe = Arc::clone(&drops);
        source
            .set_owned_bytes_with_destructor(
                b"shared".to_vec(),
                ByteLength::Exact(6),
                None,
                true,
                FuncDestructor::new(move || {
                    observe.fetch_add(1, Ordering::Relaxed);
                }),
            )
            .unwrap();
        alias.copy_shared_from(&mut source).unwrap();
        move_deephemeralized(vm.register_mut(Register(1)).unwrap(), &mut source);
        assert!(source.is_null());
        assert_eq!(drops.load(Ordering::Relaxed), 0);

        let op = Instruction::new(Opcode::Integer, 47, 1, 0);
        let integer = out2_prerelease(&mut vm, &op).unwrap();
        assert_eq!(integer.as_integer(), Some(0));
        integer.set_int64(47);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        assert_eq!(alias.value_blob().unwrap(), Some(b"shared".as_slice()));
    }

    #[test]
    fn nested_abort_logs_original_error_without_a_recognized_trigger_comment() {
        struct RestoreLog(Option<LogSink>);
        impl Drop for RestoreLog {
            fn drop(&mut self) {
                SQLITE3_CONFIG.write().unwrap().log = self.0.take();
            }
        }

        let owner = std::thread::current().id();
        let messages = Arc::new(Mutex::new(Vec::new()));
        let received = Arc::clone(&messages);
        let sink: LogSink = Arc::new(move |code, message| {
            if std::thread::current().id() == owner {
                received.lock().unwrap().push((code, message.to_vec()));
            }
        });
        let _restore = RestoreLog(SQLITE3_CONFIG.write().unwrap().log.replace(sink));
        let error = DbError::new(ResultCode::CONSTRAINT_TRIGGER, "trigger constraint");
        for (opcode, p4) in [
            (Opcode::Noop, P4::None),
            (
                Opcode::Init,
                P4::Bytes(Arc::from(b"not a trigger comment".as_slice())),
            ),
        ] {
            let mut program = ProgramBuilder::new(ProgramLayout::default());
            let mut first = Instruction::new(opcode, 0, 1, 0);
            first.p4 = p4;
            program.emit(first).unwrap();
            program
                .emit(Instruction::new(Opcode::Halt, error.code.0, 2, 0))
                .unwrap();
            let vm = VmState::new(Arc::new(program.finish().unwrap()), &Host::default()).unwrap();
            let site = VmSite {
                pc: Pc(1),
                opcode: Opcode::Halt,
                frame_depth: 1,
            };
            vdbe_log_abort(&vm, site, &error).unwrap();
        }
        let expected = (
            error.code,
            b"statement aborts at 1: trigger constraint; [/* unknown trigger */ ]".to_vec(),
        );
        assert_eq!(*messages.lock().unwrap(), [expected.clone(), expected]);
    }

    #[test]
    fn coverage_masks_and_trigger_prefix_preserve_diagnostic_metadata() {
        let mut trigger = Instruction::new(Opcode::Init, 0, 0, 0);
        let mut buffer = [0; 100];
        assert_eq!(
            abort_prefix(Some(&trigger), &mut buffer).unwrap(),
            b"/* unknown trigger */ "
        );
        trigger.p4 = P4::Bytes(Arc::from(b"-- TRIGGER t\xff".as_slice()));
        assert_eq!(
            abort_prefix(Some(&trigger), &mut buffer).unwrap(),
            b"/* TRIGGER t\xff */ "
        );

        vdbe_branch_taken(
            0x0800_0042,
            BranchDirection::Third,
            BranchKind::Jump,
            |line, mask, kind| {
                assert_eq!((line, mask, kind), (0x42, 0x0d, BranchKind::Jump));
            },
        );
        vdbe_branch_taken(
            0x0100_0042,
            BranchDirection::Second,
            BranchKind::TwoWay,
            |line, mask, kind| {
                assert_eq!((line, mask, kind), (0x42, 0x07, BranchKind::TwoWay));
            },
        );
        vdbe_branch_taken(
            0x0200_0042,
            BranchDirection::First,
            BranchKind::Nullable,
            |line, mask, kind| {
                assert_eq!((line, mask, kind), (0x42, 0x03, BranchKind::Nullable));
            },
        );

        let mut largest = 0;
        let mut value = Mem::default();
        value.set_value(core::sqliteint::Value::Blob(b"abcd".to_vec()));
        update_max_blobsize(&mut largest, &value).unwrap();
        value.set_zero_blob(100);
        update_max_blobsize(&mut largest, &value).unwrap();
        assert_eq!(largest, 4);
    }
}
