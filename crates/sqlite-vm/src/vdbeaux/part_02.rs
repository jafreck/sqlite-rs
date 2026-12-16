//! Packed record operations and index-key recovery from `vdbeaux.c`.

use std::cmp::Ordering;

use core::sqliteint::{
    Affinity, ChangeOp, ColumnFlags, DbError, DbId, DbMask, DbResult, Encoding, FuncDef, Index,
    IndexedColumn, KeyCollation, KeyField, KeyInfo, NameFlags, PreUpdate, PreUpdateHook,
    PreUpdateValues, PrepareFlags, RecordPrefix, ResolvedCollation, ResultCode, SortFlags,
    StatementId, Table, UnpackedRecord, Value, OPFLAG_P2ISREG,
};
use core::util::get_varint32;
use core::vdbemem::{Mem, ValueSettings};
use storage::btmutex::BtreeGuard;
use storage::btree::page::{sqlite3_btree_cursor_has_moved, IndexRecordOps};
use storage::btree::{BtCursor, Btree, CursorPosition};
use storage::pager::Pgno;

use crate::opcodes::Opcode;
use crate::program::{Instruction, Program, P4};
use crate::vdbe::{HaltContext, VmHost, VmState};
use crate::vdbeint::{
    four_byte_int, one_byte_int, six_byte_int, three_byte_int, two_byte_int, CACHE_STALE,
    PREPARE_SAVESQL,
};

const BTREE_FDK_RANGE: usize = 10;
const BTREE_ULPDISTORTION: u64 = 2;
const MAX_INDEX_HEADER: usize = 98_307;
const INT64_MAX_PLUS_ONE: f64 = 9_223_372_036_854_775_808.0;

pub const SMALL_TYPE_SIZES: [u8; 128] = {
    let mut sizes = [0; 128];
    sizes[1] = 1;
    sizes[2] = 2;
    sizes[3] = 3;
    sizes[4] = 4;
    sizes[5] = 6;
    sizes[6] = 8;
    sizes[7] = 8;
    let mut i = 12;
    while i < sizes.len() {
        sizes[i] = ((i - 12) / 2) as u8;
        i += 1;
    }
    sizes
};

pub const fn one_byte_serial_type_len(serial: u8) -> Option<u8> {
    if serial < 128 {
        Some(SMALL_TYPE_SIZES[serial as usize])
    } else {
        None
    }
}

pub const fn serial_type_len(serial: u32) -> u32 {
    if serial < 128 {
        SMALL_TYPE_SIZES[serial as usize] as u32
    } else {
        (serial - 12) / 2
    }
}

fn corrupt(message: &'static str) -> DbError {
    DbError::new(ResultCode::CORRUPT, message)
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn owned_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut owned = Vec::new();
    owned.try_reserve_exact(bytes.len())?;
    owned.extend_from_slice(bytes);
    Ok(owned)
}

#[derive(Clone, Copy)]
pub struct EncodedText<'a> {
    pub bytes: &'a [u8],
    pub encoding: Encoding,
}

#[derive(Clone, Copy)]
pub struct BlobBytes<'a> {
    pub prefix: &'a [u8],
    pub zero_tail: u64,
}

#[derive(Clone, Copy)]
pub(crate) enum Field<'a> {
    Null,
    NoChange,
    Integer(i64),
    Real(f64),
    Text(EncodedText<'a>),
    Blob(BlobBytes<'a>),
}

impl<'a> From<&'a Value> for Field<'a> {
    fn from(value: &'a Value) -> Self {
        match value {
            Value::Null => Self::Null,
            Value::NoChange => Self::NoChange,
            Value::Integer(integer) | Value::IntReal(integer) => Self::Integer(*integer),
            Value::Real(real) if real.is_nan() => Self::Null,
            Value::Real(real) => Self::Real(*real),
            Value::Text { bytes, encoding } => Self::Text(EncodedText {
                bytes,
                encoding: *encoding,
            }),
            Value::Blob(bytes) => Self::Blob(BlobBytes {
                prefix: bytes,
                zero_tail: 0,
            }),
            Value::ZeroBlob(tail) => Self::Blob(BlobBytes {
                prefix: &[],
                zero_tail: *tail,
            }),
            Value::BlobWithZeros { prefix, tail } => Self::Blob(BlobBytes {
                prefix,
                zero_tail: *tail,
            }),
        }
    }
}

impl Field<'_> {
    fn is_null(self) -> bool {
        matches!(self, Self::Null | Self::NoChange)
    }

    fn rank(self) -> u8 {
        match self {
            Self::Null | Self::NoChange => 0,
            Self::Integer(_) | Self::Real(_) => 1,
            Self::Text(_) => 2,
            Self::Blob(_) => 3,
        }
    }

    pub(crate) fn to_value(self) -> DbResult<Value> {
        Ok(match self {
            Self::Null => Value::Null,
            Self::NoChange => Value::NoChange,
            Self::Integer(integer) => Value::Integer(integer),
            Self::Real(real) => Value::Real(real),
            Self::Text(text) => Value::Text {
                bytes: owned_bytes(text.bytes)?,
                encoding: text.encoding,
            },
            Self::Blob(blob) => Value::Blob(owned_bytes(blob.prefix)?),
        })
    }
}

fn exact<const N: usize>(bytes: &[u8]) -> DbResult<[u8; N]> {
    bytes
        .first_chunk()
        .copied()
        .ok_or_else(|| corrupt("truncated record field"))
}

fn serial_int(serial: u32, bytes: &[u8]) -> DbResult<i64> {
    match serial {
        1 => Ok(one_byte_int(exact(bytes)?)),
        2 => Ok(two_byte_int(exact(bytes)?)),
        3 => Ok(three_byte_int(exact(bytes)?)),
        4 => Ok(four_byte_int(exact(bytes)?)),
        5 => Ok(six_byte_int(exact(bytes)?)),
        6 => Ok(i64::from_be_bytes(exact(bytes)?)),
        8 | 9 => Ok(i64::from(serial - 8)),
        _ => Err(corrupt("invalid integer serial type")),
    }
}

fn decode_field(serial: u32, bytes: &[u8], encoding: Encoding) -> DbResult<Field<'_>> {
    let bytes = bytes
        .get(..serial_type_len(serial) as usize)
        .ok_or_else(|| corrupt("truncated record field"))?;
    Ok(match serial {
        0 | 11 => Field::Null,
        1..=6 | 8..=9 => Field::Integer(serial_int(serial, bytes)?),
        7 => {
            let real = f64::from_bits(u64::from_be_bytes(exact(bytes)?));
            if real.is_nan() {
                Field::Null
            } else {
                Field::Real(real)
            }
        }
        10 => Field::NoChange,
        serial if serial & 1 != 0 => Field::Text(EncodedText { bytes, encoding }),
        _ => Field::Blob(BlobBytes {
            prefix: bytes,
            zero_tail: 0,
        }),
    })
}

/// Decode a field selected by the supplied SQLite serial type.
pub fn serial_get(serial: u32, bytes: &[u8], encoding: Encoding) -> DbResult<Value> {
    decode_field(serial, bytes, encoding)?.to_value()
}

struct PackedFields<'a> {
    serials: &'a [u8],
    data: &'a [u8],
}

impl<'a> PackedFields<'a> {
    fn new(bytes: &'a [u8]) -> DbResult<Self> {
        let (header, first_serial) = get_varint32(bytes)?;
        let (header, first_serial) = (header as usize, usize::from(first_serial));
        if header < first_serial || header > bytes.len() {
            return Err(corrupt("invalid record header size"));
        }
        Ok(Self {
            serials: &bytes[first_serial..header],
            data: &bytes[header..],
        })
    }

    fn next(&mut self) -> DbResult<Option<(u32, &'a [u8])>> {
        if self.serials.is_empty() {
            return Ok(None);
        }
        let (serial, width) = get_varint32(self.serials)?;
        let width = usize::from(width);
        let (field, remaining) = self
            .data
            .split_at_checked(serial_type_len(serial) as usize)
            .ok_or_else(|| corrupt("truncated record data"))?;
        self.serials = &self.serials[width..];
        self.data = remaining;
        Ok(Some((serial, field)))
    }
}

fn key_layout(info: &KeyInfo) -> (Encoding, u16) {
    match info {
        KeyInfo::Index {
            encoding,
            key_fields,
            ..
        }
        | KeyInfo::PreUpdate {
            encoding,
            key_fields,
        } => (*encoding, *key_fields),
    }
}

pub fn alloc_unpacked_record(info: &KeyInfo) -> DbResult<Vec<Value>> {
    let mut fields = Vec::new();
    fields.try_reserve_exact(usize::from(key_layout(info).1) + 1)?;
    Ok(fields)
}

/// Decode no more than `nKeyField+1` fields; table records may omit trailing columns.
pub fn record_unpack(info: &KeyInfo, bytes: &[u8], output: &mut Vec<Value>) -> DbResult<()> {
    let (encoding, key_fields) = key_layout(info);
    let mut input = PackedFields::new(bytes)?;
    output.clear();
    output.try_reserve_exact(usize::from(key_fields) + 1)?;
    for _ in 0..=key_fields {
        let Some((serial, raw)) = input.next()? else {
            break;
        };
        output.push(serial_get(serial, raw, encoding)?);
    }
    Ok(())
}

/// Compare without first rounding the integer to a double.
pub fn int_float_compare(integer: i64, real: f64) -> Ordering {
    if real.is_nan() || real < -INT64_MAX_PLUS_ONE {
        Ordering::Greater
    } else if real >= INT64_MAX_PLUS_ONE {
        Ordering::Less
    } else {
        integer
            .cmp(&(real as i64))
            .then_with(|| (integer as f64).partial_cmp(&real).expect("not NaN"))
    }
}

pub fn blob_compare(left: BlobBytes<'_>, right: BlobBytes<'_>) -> Ordering {
    let shared = left.prefix.len().min(right.prefix.len());
    left.prefix[..shared]
        .cmp(&right.prefix[..shared])
        .then_with(|| {
            // Only the bounded, explicit part of either BLOB needs to be inspected.
            let left_len = left.prefix.len() as u128 + u128::from(left.zero_tail);
            let right_len = right.prefix.len() as u128 + u128::from(right.zero_tail);
            let common_len = left_len.min(right_len);
            let left_end = common_len.min(left.prefix.len() as u128) as usize;
            let right_end = common_len.min(right.prefix.len() as u128) as usize;
            if left.prefix[shared..left_end].iter().any(|&byte| byte != 0) {
                Ordering::Greater
            } else if right.prefix[shared..right_end]
                .iter()
                .any(|&byte| byte != 0)
            {
                Ordering::Less
            } else {
                left_len.cmp(&right_len)
            }
        })
}

fn collation_bytes(text: EncodedText<'_>, encoding: Encoding) -> DbResult<Option<Vec<u8>>> {
    if text.encoding == encoding {
        return Ok(None);
    }
    let mut cell = Mem::from_value(
        Value::Text {
            bytes: owned_bytes(text.bytes)?,
            encoding: text.encoding,
        },
        ValueSettings::default(),
    );
    cell.change_encoding(encoding)?;
    match cell.into_value()? {
        Value::Text { bytes, .. } => Ok(Some(bytes)),
        _ => Err(misuse("collation encoding conversion lost its text value")),
    }
}

pub fn compare_collated_text(
    left: EncodedText<'_>,
    right: EncodedText<'_>,
    collation: ResolvedCollation<'_>,
) -> DbResult<Ordering> {
    let left_bytes = collation_bytes(left, collation.encoding)?;
    let right_bytes = collation_bytes(right, collation.encoding)?;
    Ok((collation.compare)(
        left_bytes.as_deref().unwrap_or(left.bytes),
        right_bytes.as_deref().unwrap_or(right.bytes),
    ))
}

fn compare_fields(
    left: Field<'_>,
    right: Field<'_>,
    text: impl FnOnce(EncodedText<'_>, EncodedText<'_>) -> DbResult<Ordering>,
) -> DbResult<Ordering> {
    Ok(match (left, right) {
        (Field::Integer(l), Field::Integer(r)) => l.cmp(&r),
        (Field::Integer(l), Field::Real(r)) => int_float_compare(l, r),
        (Field::Real(l), Field::Integer(r)) => int_float_compare(r, l).reverse(),
        (Field::Real(l), Field::Real(r)) => l.partial_cmp(&r).expect("not NaN"),
        (Field::Text(l), Field::Text(r)) => return text(l, r),
        (Field::Blob(l), Field::Blob(r)) => blob_compare(l, r),
        _ => left.rank().cmp(&right.rank()),
    })
}

pub fn value_compare(
    left: &Value,
    right: &Value,
    collation: Option<ResolvedCollation<'_>>,
) -> DbResult<Ordering> {
    compare_fields(left.into(), right.into(), |left, right| match collation {
        Some(collation) => compare_collated_text(left, right, collation),
        None => Ok(left.bytes.cmp(right.bytes)),
    })
}

/// The host resolves named collations at the index's encoding before comparing.
pub type NamedCollation<'a> =
    dyn FnMut(&[u8], Encoding, EncodedText<'_>, EncodedText<'_>) -> DbResult<Ordering> + 'a;

fn compare_key_field(
    lhs: Field<'_>,
    rhs: Field<'_>,
    field: &KeyField,
    encoding: Encoding,
    named: &mut NamedCollation<'_>,
) -> DbResult<Ordering> {
    compare_fields(lhs, rhs, |left, right| match &field.collation {
        KeyCollation::IntrinsicBinary => Ok(left.bytes.cmp(right.bytes)),
        KeyCollation::Named(name) => named(name, encoding, left, right),
    })
}

fn index_layout(info: &KeyInfo) -> DbResult<(Encoding, &[KeyField])> {
    match info {
        KeyInfo::Index {
            encoding, fields, ..
        } => Ok((*encoding, fields)),
        KeyInfo::PreUpdate { .. } => Err(misuse("index comparison requires an index key")),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RecordCompare {
    General,
    IntegerPrefix,
    BinaryTextPrefix,
}

/// Cache a prefix only under the same key-shape restrictions as SQLite.
pub fn find_compare(key: &mut UnpackedRecord<'_>) -> DbResult<RecordCompare> {
    let (_, columns) = index_layout(key.info)?;
    key.cached_prefix = None;
    let Some(column) = columns.first() else {
        return Ok(RecordCompare::General);
    };
    if columns.len() > 13 || column.sort.contains(SortFlags::BIG_NULL) {
        return Ok(RecordCompare::General);
    }
    (key.less, key.greater) = if column.sort.contains(SortFlags::DESC) {
        (Ordering::Greater, Ordering::Less)
    } else {
        (Ordering::Less, Ordering::Greater)
    };
    Ok(match key.fields.first() {
        Some(Value::Integer(integer)) => {
            key.cached_prefix = Some(RecordPrefix::Integer(*integer));
            RecordCompare::IntegerPrefix
        }
        Some(Value::Text { bytes, .. }) if column.collation == KeyCollation::IntrinsicBinary => {
            key.cached_prefix = Some(RecordPrefix::Text(bytes));
            RecordCompare::BinaryTextPrefix
        }
        _ => RecordCompare::General,
    })
}

fn compare_prefix(
    serial: u32,
    bytes: &[u8],
    key: &UnpackedRecord<'_>,
    strategy: RecordCompare,
) -> DbResult<Option<Ordering>> {
    let order = match (strategy, &key.cached_prefix) {
        (RecordCompare::IntegerPrefix, Some(RecordPrefix::Integer(rhs)))
            if matches!(serial, 1..=6 | 8 | 9) =>
        {
            serial_int(serial, bytes)?.cmp(rhs)
        }
        (RecordCompare::BinaryTextPrefix, Some(RecordPrefix::Text(rhs))) => {
            if serial < 12 {
                Ordering::Less
            } else if serial & 1 == 0 {
                Ordering::Greater
            } else {
                bytes.cmp(rhs)
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(match order {
        Ordering::Less => key.less,
        Ordering::Greater => key.greater,
        Ordering::Equal => Ordering::Equal,
    }))
}

impl RecordCompare {
    pub fn compare(
        self,
        bytes: &[u8],
        key: &mut UnpackedRecord<'_>,
        named: &mut NamedCollation<'_>,
    ) -> DbResult<Ordering> {
        compare_record_impl(bytes, key, false, self, named)
    }
}

pub fn record_compare(
    bytes: &[u8],
    key: &mut UnpackedRecord<'_>,
    named: &mut NamedCollation<'_>,
) -> DbResult<Ordering> {
    record_compare_with_skip(bytes, key, false, named)
}

pub fn record_compare_with_skip(
    bytes: &[u8],
    key: &mut UnpackedRecord<'_>,
    skip_first: bool,
    named: &mut NamedCollation<'_>,
) -> DbResult<Ordering> {
    compare_record_impl(bytes, key, skip_first, RecordCompare::General, named)
}

fn compare_record_impl(
    bytes: &[u8],
    key: &mut UnpackedRecord<'_>,
    skip_first: bool,
    strategy: RecordCompare,
    named: &mut NamedCollation<'_>,
) -> DbResult<Ordering> {
    let result = (|| {
        let (encoding, columns) = index_layout(key.info)?;
        if key.fields.len() > columns.len() {
            return Err(corrupt("unpacked record exceeds its column count"));
        }
        let mut packed = PackedFields::new(bytes)?;
        for (index, (right, column)) in key.fields.iter().zip(columns).enumerate() {
            let (serial, raw) = packed
                .next()?
                .ok_or_else(|| corrupt("missing index record field"))?;
            if index == 0 {
                if skip_first {
                    continue;
                }
                if let Some(order) = compare_prefix(serial, raw, key, strategy)? {
                    if order != Ordering::Equal {
                        return Ok(order);
                    }
                    continue;
                }
            }
            let right = Field::from(right);
            let order = if serial == 11 {
                // The reserved type decodes to NULL for unpacking, but SQLite
                // sorts it above NULL and numbers in packed record comparison.
                match right {
                    Field::Text(_) | Field::Blob(_) => Ordering::Less,
                    _ => Ordering::Greater,
                }
            } else {
                let left = decode_field(serial, raw, encoding)?;
                compare_key_field(left, right, column, encoding, named)?
            };
            if order != Ordering::Equal {
                let reverse = column.sort.contains(SortFlags::DESC)
                    ^ (column.sort.contains(SortFlags::BIG_NULL)
                        && (serial == 0 || right.is_null()));
                return Ok(if reverse { order.reverse() } else { order });
            }
        }
        key.equality_seen = true;
        Ok(key.default_order)
    })();
    if let Err(error) = &result {
        key.error = Some(error.code);
    }
    result
}

pub fn index_rowid(bytes: &[u8]) -> DbResult<i64> {
    let mut fields = PackedFields::new(bytes)?;
    let (header, _) = get_varint32(bytes)?;
    if header < 3 {
        return Err(corrupt("invalid index record header size"));
    }
    let mut last_serial = 0;
    while !fields.serials.is_empty() {
        let (serial, width) = get_varint32(fields.serials)?;
        fields.serials = &fields.serials[usize::from(width)..];
        last_serial = serial;
    }
    let len = serial_type_len(last_serial) as usize;
    let start = fields
        .data
        .len()
        .checked_sub(len)
        .ok_or_else(|| corrupt("truncated index rowid"))?;
    serial_int(last_serial, &fields.data[start..])
}

fn index_payload(tree: &Btree, guard: &BtreeGuard<'_>, cursor: &mut BtCursor) -> DbResult<Vec<u8>> {
    let size = cursor.payload_size(tree, guard)?;
    if size == 0 || size > i32::MAX as u32 {
        return Err(corrupt("invalid index record size"));
    }
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(size as usize)?;
    bytes.resize(size as usize, 0);
    cursor.read_payload(tree, guard, 0, &mut bytes)?;
    Ok(bytes)
}

pub fn cursor_index_rowid(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
) -> DbResult<i64> {
    index_rowid(&index_payload(tree, guard, cursor)?)
}

pub fn index_key_compare(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    key: &mut UnpackedRecord<'_>,
    named: &mut NamedCollation<'_>,
) -> DbResult<Ordering> {
    record_compare(&index_payload(tree, guard, cursor)?, key, named)
}

pub fn finish_moveto(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    deferred_rowid: &mut Option<i64>,
    cache_status: &mut u32,
) -> DbResult<()> {
    let rowid = deferred_rowid.ok_or_else(|| misuse("no pending table seek"))?;
    if cursor.seek_table(tree, guard, rowid, false)? != Ordering::Equal {
        return Err(corrupt("deferred table seek did not find its row"));
    }
    *deferred_rowid = None;
    *cache_status = CACHE_STALE;
    Ok(())
}

pub struct CursorCache<'a> {
    pub record_status: &'a mut u32,
    pub column_status: Option<&'a mut u32>,
    pub null_row: &'a mut bool,
}

pub fn cursor_restore(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    cursor: &mut BtCursor,
    index: Option<IndexRecordOps<'_>>,
    cache: CursorCache<'_>,
) -> DbResult<()> {
    if sqlite3_btree_cursor_has_moved(Some(cursor)) {
        let restored = cursor.restore(tree, guard, index);
        *cache.record_status = CACHE_STALE;
        if let Some(column_status) = cache.column_status {
            *column_status = CACHE_STALE;
        }
        if !matches!(restored, Ok(false)) {
            *cache.null_row = true;
        }
        restored?;
    }
    Ok(())
}

pub fn index_expression_mask(index: &Index, table: &Table) -> DbResult<u64> {
    let mut mask = 0;
    for (position, column) in index.columns.iter().take(u64::BITS as usize).enumerate() {
        let indexed_expression = match *column {
            IndexedColumn::Expression => true,
            IndexedColumn::Rowid => false,
            IndexedColumn::Column(column) => table
                .columns
                .get(usize::from(column))
                .ok_or_else(|| corrupt("invalid index column number"))?
                .flags
                .contains(ColumnFlags::VIRTUAL),
        };
        if indexed_expression {
            mask |= 1 << position;
        }
    }
    Ok(mask)
}

fn skip_index_field(
    mask: u64,
    column: usize,
    left: Field<'_>,
    right: Field<'_>,
    integrity: bool,
) -> bool {
    if column >= u64::BITS as usize || mask & (1 << column) == 0 {
        return false;
    }
    !integrity
        || matches!((left, right), (Field::Real(l), Field::Real(r))
            if l.to_bits().abs_diff(r.to_bits()) <= BTREE_ULPDISTORTION)
}

fn matching_index_key(
    bytes: &[u8],
    mask: u64,
    key: &UnpackedRecord<'_>,
    integrity: bool,
    named: &mut NamedCollation<'_>,
) -> DbResult<bool> {
    let (encoding, columns) = index_layout(key.info)?;
    if key.fields.len() != columns.len() {
        return Err(misuse("index recovery requires a complete key"));
    }
    matching_index_fields(bytes, mask, key, integrity, |i, left, right| {
        Ok(compare_key_field(left, Field::from(right), &columns[i], encoding, named)?.is_eq())
    })
}

pub(crate) fn matching_index_fields(
    bytes: &[u8],
    mask: u64,
    key: &UnpackedRecord<'_>,
    integrity: bool,
    mut equal: impl FnMut(usize, Field<'_>, &Value) -> DbResult<bool>,
) -> DbResult<bool> {
    let (encoding, columns) = index_layout(key.info)?;
    if key.fields.len() > columns.len() {
        return Err(misuse("index recovery key exceeds its layout"));
    }
    let (header, _) = get_varint32(bytes)?;
    if header as usize > MAX_INDEX_HEADER {
        return Err(corrupt("index record header exceeds the SQLite maximum"));
    }
    let mut packed = PackedFields::new(bytes)?;
    for (i, right) in key.fields.iter().enumerate() {
        let (serial, bytes) = packed
            .next()?
            .ok_or_else(|| corrupt("missing index record field during recovery"))?;
        let left = decode_field(serial, bytes, encoding)?;
        if !skip_index_field(mask, i, left, Field::from(right), integrity)
            && !equal(i, left, right)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

trait IndexKeyCursor {
    fn eof(&self) -> DbResult<bool>;
    fn first(&mut self) -> DbResult<()>;
    fn previous(&mut self) -> DbResult<CursorPosition>;
    fn next(&mut self, named: &mut NamedCollation<'_>) -> DbResult<CursorPosition>;
    fn payload(&mut self) -> DbResult<Vec<u8>>;
}

struct BtreeIndexKeyCursor<'a, 'lock> {
    tree: &'a Btree,
    guard: &'a BtreeGuard<'lock>,
    cursor: &'a mut BtCursor,
}

impl IndexKeyCursor for BtreeIndexKeyCursor<'_, '_> {
    fn eof(&self) -> DbResult<bool> {
        self.cursor.eof(self.tree, self.guard)
    }

    fn first(&mut self) -> DbResult<()> {
        self.cursor.first(self.tree, self.guard)?;
        Ok(())
    }

    fn previous(&mut self) -> DbResult<CursorPosition> {
        self.cursor.previous(self.tree, self.guard, 0, None)
    }

    fn next(&mut self, named: &mut NamedCollation<'_>) -> DbResult<CursorPosition> {
        self.cursor.next(
            self.tree,
            self.guard,
            0,
            Some(IndexRecordOps {
                unpack: &mut record_unpack,
                compare: &mut |bytes, key| record_compare(bytes, key, named),
            }),
        )
    }

    fn payload(&mut self) -> DbResult<Vec<u8>> {
        index_payload(self.tree, self.guard, self.cursor)
    }
}

/// Try the neighboring index entries first. Deletion can fall back to a full
/// scan ignoring expression columns; integrity checking tolerates small
/// floating-point discrepancies but does not retry a missed window.
pub fn find_index_key(
    (tree, guard): (&Btree, &BtreeGuard<'_>),
    cursor: &mut BtCursor,
    index: &Index,
    table: &Table,
    key: &UnpackedRecord<'_>,
    integrity: bool,
    named: &mut NamedCollation<'_>,
) -> DbResult<bool> {
    scan_index_key(
        &mut BtreeIndexKeyCursor {
            tree,
            guard,
            cursor,
        },
        index,
        table,
        key,
        integrity,
        named,
    )
}

fn scan_index_key(
    cursor: &mut impl IndexKeyCursor,
    index: &Index,
    table: &Table,
    key: &UnpackedRecord<'_>,
    integrity: bool,
    named: &mut NamedCollation<'_>,
) -> DbResult<bool> {
    let mask = index_expression_mask(index, table)?;
    if mask == 0 {
        return Ok(false);
    }
    let mut limit = Some(BTREE_FDK_RANGE * 2);
    for _ in 0..BTREE_FDK_RANGE {
        if cursor.eof()? {
            break;
        }
        if cursor.previous()? == CursorPosition::End {
            // Backing past the first key makes the initial scan exhaustive.
            cursor.first()?;
            limit = None;
            break;
        }
    }
    while !cursor.eof()? {
        let mut visits = 0;
        while limit.is_none_or(|limit| visits < limit) {
            if matching_index_key(&cursor.payload()?, mask, key, integrity, named)? {
                return Ok(true);
            }
            if cursor.next(named)? == CursorPosition::End {
                break;
            }
            visits += 1;
        }
        if limit.is_none() || integrity {
            break;
        }
        limit = None;
        cursor.first()?;
    }
    Ok(false)
}

fn program_opens_writer(program: &Program, db: DbId, root: Pgno) -> bool {
    program.instructions().iter().any(|op| {
        op.opcode == Opcode::OpenWrite
            && op.p5 & u16::from(OPFLAG_P2ISREG) == 0
            && op.p3.as_database() == Ok(db)
            && op.p2.as_i32().is_ok_and(|page| page as Pgno == root)
    })
}

pub fn other_writer<'a>(
    statements: impl IntoIterator<Item = (StatementId, &'a VmState)>,
    except: Option<StatementId>,
    db: DbId,
    root: Pgno,
) -> bool {
    statements.into_iter().any(|(id, vm)| {
        let program = vm.program();
        Some(id) != except
            && vm.is_active()
            && !program.read_only()
            && (program_opens_writer(program, db, root)
                || program
                    .metadata()
                    .subprograms
                    .iter()
                    .any(|sub| program_opens_writer(&sub.program, db, root)))
    })
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum StatementExpiration {
    #[default]
    Current,
    Immediate,
    BeforeRestart,
}

impl StatementExpiration {
    pub fn expire_all<'a>(statements: impl IntoIterator<Item = &'a mut Self>, deferred: bool) {
        let expiration = if deferred {
            Self::BeforeRestart
        } else {
            Self::Immediate
        };
        for state in statements {
            *state = expiration;
        }
    }

    pub fn expire_using_schema<'a>(
        statements: impl IntoIterator<Item = (StatementId, DbMask, &'a mut Self)>,
        db: DbId,
        excluding: Option<StatementId>,
    ) {
        for (id, databases, state) in statements {
            if Some(id) != excluding && databases.test(db) {
                *state = Self::Immediate;
            }
        }
    }
}

pub fn function_name(function: &FuncDef) -> &[u8] {
    &function.name
}

/// Reject a nondeterministic invocation from a deterministic-only call site.
pub fn not_pure_func(call: &Instruction) -> DbResult<()> {
    if call.opcode != Opcode::PureFunc {
        return Ok(());
    }
    let function = match &call.p4 {
        P4::Function(function) | P4::FunctionCall { function, .. } => function,
        _ => return Err(misuse("PureFunc is missing its function descriptor")),
    };
    let flags = NameFlags(u32::from(call.p5));
    let context: &[u8] = if flags.contains(NameFlags::IS_CHECK) {
        b"() in a CHECK constraint"
    } else if flags.contains(NameFlags::GEN_COL) {
        b"() in a generated column"
    } else {
        b"() in an index"
    };
    let prefix = b"non-deterministic use of ";
    let name = function_name(function);
    let size = name
        .len()
        .checked_add(prefix.len() + context.len())
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "function diagnostic is too large"))?;
    let mut message = Vec::new();
    message.try_reserve_exact(size)?;
    message.extend_from_slice(prefix);
    message.extend_from_slice(name);
    message.extend_from_slice(context);
    Err(DbError::from_bytes(ResultCode::ERROR, message))
}

/// Transfer a virtual table's diagnostic without discarding the opcode result code.
pub fn import_vtab_errmsg(error: &mut DbError, message: &mut Option<Vec<u8>>) {
    if let Some(message) = message.take() {
        *error = DbError::from_bytes(error.code, message);
    }
}

/// Metadata owned by the prepared statement in the composition layer.
/// Lowering marks change-counting statements; the host keeps this metadata
/// beside the VM so a program replacement does not discard preparation flags.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct StatementMetadata {
    prepare_flags: PrepareFlags,
    count_changes: bool,
}

pub struct ReprepareInput<'a> {
    pub sql: &'a [u8],
    pub flags: PrepareFlags,
}

impl StatementMetadata {
    pub const fn new(prepare_flags: PrepareFlags) -> Self {
        Self {
            prepare_flags,
            count_changes: false,
        }
    }

    pub const fn prepare_flags(self) -> PrepareFlags {
        self.prepare_flags
    }

    /// Legacy prepares do not retry a schema error, even if SQL text exists
    /// for diagnostics. Recompile using these exact flags, without remasking.
    pub fn reprepare_input(self, vm: &VmState) -> Option<ReprepareInput<'_>> {
        if !self
            .prepare_flags
            .contains(PrepareFlags(u32::from(PREPARE_SAVESQL)))
        {
            return None;
        }
        Some(ReprepareInput {
            sql: vm.saved_sql()?,
            flags: self.prepare_flags(),
        })
    }

    pub fn count_changes(&mut self) {
        self.count_changes = true;
    }

    pub fn clear_count_changes(&mut self) {
        self.count_changes = false;
    }

    /// Call at completed finalization, after the outcome of commit/rollback
    /// is known. `None` preserves both counters; `Some(0)` publishes a zero
    /// last-statement count, including when counted changes were rolled back.
    pub fn changes_to_publish(self, halt: &HaltContext<'_>, rolled_back: bool) -> Option<i64> {
        (self.count_changes && halt.program.is_reader()).then_some(if rolled_back {
            0
        } else {
            halt.changes
        })
    }
}

pub fn get_bound_value(
    vm: Option<&VmState>,
    host: &dyn VmHost,
    index: u32,
    affinity: Affinity,
) -> DbResult<Option<Mem<'static>>> {
    let slot = index
        .checked_sub(1)
        .ok_or_else(|| DbError::new(ResultCode::RANGE, "parameter index must be positive"))?;
    let Some(vm) = vm else {
        return Ok(None);
    };
    let value = vm
        .bindings()
        .get(slot as usize)
        .ok_or_else(|| DbError::new(ResultCode::RANGE, "parameter index out of range"))?;
    if value.is_null() {
        return Ok(None);
    }
    let mut copy = host.make_cell();
    copy.copy_from(value)?;
    copy.apply_affinity(affinity, Encoding::Utf8)?;
    Ok(Some(copy))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BindReprepare {
    None,
    SmallInteger,
    Any,
}

/// An unconditional request takes precedence. Binding 32 and above shares
/// one bit with all higher-numbered parameters.
#[derive(Debug, Default)]
pub struct ReprepareOnBind {
    affected: u32,
    small_integers_only: u32,
}

impl ReprepareOnBind {
    fn mask(index: u32) -> DbResult<u32> {
        let bit = index
            .checked_sub(1)
            .ok_or_else(|| DbError::new(ResultCode::RANGE, "parameter index must be positive"))?;
        Ok(1 << bit.min(31))
    }

    pub fn register(&mut self, index: u32, small_integer: bool) -> DbResult<()> {
        let mask = Self::mask(index)?;
        if !small_integer {
            self.small_integers_only &= !mask;
        } else if self.affected & mask == 0 {
            self.small_integers_only |= mask;
        }
        self.affected |= mask;
        Ok(())
    }

    pub fn policy(&self, index: u32) -> DbResult<BindReprepare> {
        let mask = Self::mask(index)?;
        Ok(if self.affected & mask == 0 {
            BindReprepare::None
        } else if self.small_integers_only & mask != 0 {
            BindReprepare::SmallInteger
        } else {
            BindReprepare::Any
        })
    }
}

pub enum PreUpdateKey {
    Insert(i64),
    Delete(i64),
    Update { old: i64, new: i64 },
}

pub struct PreUpdateChange<'a> {
    pub key: PreUpdateKey,
    pub trigger_depth: u32,
    pub blob_write_column: Option<u16>,
    pub values: &'a dyn PreUpdateValues,
}

/// Invoke the hook while the caller still holds any required table admission,
/// with a row-value provider scoped to this change.
pub fn preupdate_hook(
    hook: &PreUpdateHook,
    database: &[u8],
    table: &Table,
    change: PreUpdateChange<'_>,
) -> DbResult<()> {
    hook(preupdate_event(database, table, change)?);
    Ok(())
}

pub fn preupdate_event<'a>(
    database: &'a [u8],
    table: &'a Table,
    change: PreUpdateChange<'a>,
) -> DbResult<PreUpdate<'a>> {
    let (op, old_rowid, new_rowid) = match change.key {
        PreUpdateKey::Insert(rowid) => (ChangeOp::Insert, rowid, rowid),
        PreUpdateKey::Delete(rowid) => (ChangeOp::Delete, rowid, rowid),
        PreUpdateKey::Update { old, new } => (ChangeOp::Update, old, new),
    };
    let column_count = u16::try_from(table.columns.len())
        .map_err(|_| misuse("preupdate column count exceeds u16"))?;
    let has_rowid = table.has_rowid();
    Ok(PreUpdate {
        op,
        database,
        table: &table.name,
        old_rowid: has_rowid.then_some(old_rowid),
        new_rowid: has_rowid.then_some(new_rowid),
        column_count,
        trigger_depth: change.trigger_depth,
        blob_write_column: change.blob_write_column,
        values: change.values,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{Instruction, ProgramBuilder, ProgramLayout};
    use crate::vdbe::{HaltOutcome, Step, TriggerCounters};
    use core::sqliteint::{
        Column, ColumnType, ConflictAction, IndexKind, InterruptFlag, SchemaId, SchemaRoot,
        TableFlags, TableId, TableKind,
    };
    use core::util::put_varint;
    use std::sync::{Arc, Mutex};

    fn index_info(fields: impl IntoIterator<Item = KeyField>) -> KeyInfo {
        let fields: Vec<_> = fields.into_iter().collect();
        KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: (fields.len() - 1).try_into().unwrap(),
            fields,
        }
    }

    fn binary(sort: SortFlags) -> KeyField {
        KeyField {
            collation: KeyCollation::IntrinsicBinary,
            sort,
        }
    }

    fn unpacked<'a>(info: &'a KeyInfo, fields: &'a [Value]) -> UnpackedRecord<'a> {
        UnpackedRecord {
            info,
            fields,
            cached_prefix: None,
            default_order: Ordering::Equal,
            less: Ordering::Less,
            greater: Ordering::Greater,
            error: None,
            equality_seen: false,
        }
    }

    fn unexpected_collation(
        _: &[u8],
        _: Encoding,
        _: EncodedText<'_>,
        _: EncodedText<'_>,
    ) -> DbResult<Ordering> {
        panic!("intrinsic binary ordering should not resolve a named collation");
    }

    #[test]
    fn packed_record_preserves_nochange_sign_extension_and_nan() {
        let types = [3, 5, 7, 10, 8, 17, 14];
        let mut bytes = vec![8];
        bytes.extend(types);
        bytes.extend([0x80, 0, 0]);
        bytes.extend([0xff, 0xff, 0xff, 0xff, 0xff, 0xfe]);
        bytes.extend(f64::NAN.to_bits().to_be_bytes());
        bytes.extend([0xff, 0, 0x96]);
        let info = KeyInfo::PreUpdate {
            encoding: Encoding::Utf16Be,
            key_fields: 6,
        };
        let mut values = alloc_unpacked_record(&info).unwrap();
        record_unpack(&info, &bytes, &mut values).unwrap();
        assert_eq!(
            values,
            [
                Value::Integer(-8_388_608),
                Value::Integer(-2),
                Value::Null,
                Value::NoChange,
                Value::Integer(0),
                Value::Text {
                    bytes: vec![0xff, 0],
                    encoding: Encoding::Utf16Be,
                },
                Value::Blob(vec![0x96]),
            ]
        );
        assert_eq!(one_byte_serial_type_len(127), Some(57));
        assert_eq!(one_byte_serial_type_len(128), None);
        assert_eq!(serial_type_len(128), 58);
        assert_eq!(serial_type_len(u32::MAX), 2_147_483_641);
    }

    #[test]
    fn large_serial_varint_and_truncated_fields_do_not_read_past_their_slices() {
        let mut bytes = vec![3, 0, 0];
        assert_eq!(put_varint(&mut bytes[1..], 129).unwrap(), 2);
        bytes.extend([b'a'; 58]);
        let info = KeyInfo::PreUpdate {
            encoding: Encoding::Utf8,
            key_fields: 2,
        };
        let mut output = Vec::new();
        record_unpack(&info, &bytes, &mut output).unwrap();
        assert_eq!(
            output,
            [Value::Text {
                bytes: vec![b'a'; 58],
                encoding: Encoding::Utf8,
            }]
        );
        for corrupt_bytes in [
            &[2, 0xff, 0x00][..],
            &bytes[..bytes.len() - 1],
            &[4, 0],
            &[],
        ] {
            assert_eq!(
                record_unpack(&info, corrupt_bytes, &mut output)
                    .unwrap_err()
                    .code,
                ResultCode::CORRUPT
            );
        }
    }

    #[test]
    fn mixed_numeric_and_zero_blob_ordering_keeps_full_precision() {
        let rounded = 9_007_199_254_740_992.0;
        assert_eq!(
            int_float_compare(9_007_199_254_740_993, rounded),
            Ordering::Greater
        );
        assert_eq!(
            int_float_compare(i64::MAX, INT64_MAX_PLUS_ONE),
            Ordering::Less
        );
        assert_eq!(
            int_float_compare(i64::MIN, -INT64_MAX_PLUS_ONE),
            Ordering::Equal
        );
        assert_eq!(int_float_compare(0, -0.5), Ordering::Greater);
        assert_eq!(int_float_compare(0, f64::NAN), Ordering::Greater);
        assert_eq!(
            value_compare(&Value::Real(f64::NAN), &Value::Null, None).unwrap(),
            Ordering::Equal
        );

        let sparse = Value::BlobWithZeros {
            prefix: vec![1],
            tail: u64::MAX,
        };
        assert_eq!(
            value_compare(&sparse, &Value::Blob(vec![1, 0, 0]), None).unwrap(),
            Ordering::Greater
        );
        assert_eq!(
            value_compare(&sparse, &Value::Blob(vec![1, 0, 1]), None).unwrap(),
            Ordering::Less
        );
    }

    #[test]
    fn specialized_comparisons_preserve_skip_sort_and_prefix_defaults() {
        let info = index_info([binary(SortFlags::DESC), binary(SortFlags::default())]);
        let values = [Value::Integer(1), Value::Integer(0)];
        let mut key = unpacked(&info, &values);
        let compare = find_compare(&mut key).unwrap();
        assert_eq!(compare, RecordCompare::IntegerPrefix);
        assert_eq!(
            compare
                .compare(&[3, 8, 8], &mut key, &mut unexpected_collation)
                .unwrap(),
            Ordering::Greater
        );
        assert_eq!(
            record_compare_with_skip(&[3, 8, 9], &mut key, true, &mut unexpected_collation)
                .unwrap(),
            Ordering::Greater
        );
        key.default_order = Ordering::Less;
        assert_eq!(
            compare
                .compare(&[3, 9, 8], &mut key, &mut unexpected_collation)
                .unwrap(),
            Ordering::Less
        );
        assert!(key.equality_seen);

        let mut key = unpacked(&info, &values);
        assert_eq!(
            record_compare(&[2, 9], &mut key, &mut unexpected_collation)
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
        assert_eq!(key.error, Some(ResultCode::CORRUPT));
        assert!(!key.equality_seen);

        let big_null = index_info([binary(SortFlags(SortFlags::BIG_NULL.0 | SortFlags::DESC.0))]);
        let mut key = unpacked(&big_null, &values[..1]);
        assert_eq!(find_compare(&mut key).unwrap(), RecordCompare::General);
        assert_eq!(
            record_compare(&[2, 0], &mut key, &mut unexpected_collation).unwrap(),
            Ordering::Less
        );
    }

    #[test]
    fn reserved_serial_eleven_does_not_match_a_null_probe() {
        assert_eq!(serial_get(11, &[], Encoding::Utf8).unwrap(), Value::Null);
        for (sort, order) in [
            (SortFlags::default(), Ordering::Greater),
            (SortFlags::DESC, Ordering::Less),
            (SortFlags::BIG_NULL, Ordering::Less),
            (
                SortFlags::DESC.union(SortFlags::BIG_NULL),
                Ordering::Greater,
            ),
        ] {
            let info = index_info([binary(SortFlags::default()), binary(sort)]);
            let values = [Value::Integer(1), Value::Null];
            let mut key = unpacked(&info, &values);
            assert_eq!(
                record_compare_with_skip(&[3, 9, 11], &mut key, true, &mut unexpected_collation)
                    .unwrap(),
                order
            );
            assert!(!key.equality_seen);
            assert_eq!(
                record_compare(&[3, 9, 0], &mut key, &mut unexpected_collation).unwrap(),
                Ordering::Equal
            );
            assert!(key.equality_seen);
        }
    }

    #[test]
    fn text_comparison_dispatches_named_collation_with_its_encoding() {
        let info = index_info([KeyField {
            collation: KeyCollation::Named(b"TEST".to_vec().into_boxed_slice()),
            sort: SortFlags::default(),
        }]);
        let right = [Value::Text {
            bytes: vec![b'A'],
            encoding: Encoding::Utf8,
        }];
        let mut key = unpacked(&info, &right);
        assert_eq!(find_compare(&mut key).unwrap(), RecordCompare::General);
        let order = record_compare(&[2, 15, b'a'], &mut key, &mut |name, encoding, a, b| {
            assert_eq!(name, b"TEST");
            assert_eq!(encoding, Encoding::Utf8);
            compare_collated_text(
                a,
                b,
                ResolvedCollation {
                    name,
                    encoding: Encoding::Utf16Be,
                    aligned: false,
                    compare: &|left, right| {
                        assert_eq!(left, [0, b'a']);
                        assert_eq!(right, [0, b'A']);
                        Ordering::Equal
                    },
                },
            )
        })
        .unwrap();
        assert_eq!(order, Ordering::Equal);
        assert!(key.equality_seen);

        let binary_info = index_info([binary(SortFlags::default())]);
        let mut key = unpacked(&binary_info, &right);
        let strategy = find_compare(&mut key).unwrap();
        assert_eq!(strategy, RecordCompare::BinaryTextPrefix);
        assert_eq!(
            strategy
                .compare(&[2, 14, 0], &mut key, &mut unexpected_collation)
                .unwrap(),
            Ordering::Greater
        );
        assert_eq!(
            strategy
                .compare(&[2, 15, b'A'], &mut key, &mut unexpected_collation)
                .unwrap(),
            Ordering::Equal
        );
    }

    #[test]
    fn rowid_and_expression_key_recovery_reject_invalid_or_distinct_fields() {
        assert_eq!(index_rowid(&[3, 15, 1, b'x', 0xff]).unwrap(), -1);
        for bytes in [&[3, 15, 1][..], &[3, 15, 7, 0], &[3, 0x81, 8]] {
            assert_eq!(index_rowid(bytes).unwrap_err().code, ResultCode::CORRUPT);
        }

        let info = index_info([binary(SortFlags::default()), binary(SortFlags::default())]);
        let bits = 1.0_f64.to_bits();
        let values = [Value::Real(1.0), Value::Integer(1)];
        let key = unpacked(&info, &values);
        let mut bytes = vec![3, 7, 9];
        bytes.extend((bits + 2).to_be_bytes());
        assert!(matching_index_key(&bytes, 1, &key, true, &mut unexpected_collation).unwrap());
        bytes[3..].copy_from_slice(&(bits + 3).to_be_bytes());
        assert!(!matching_index_key(&bytes, 1, &key, true, &mut unexpected_collation).unwrap());
        assert!(matching_index_key(&bytes, 1, &key, false, &mut unexpected_collation).unwrap());
        bytes[2] = 8;
        assert!(!matching_index_key(&bytes, 1, &key, false, &mut unexpected_collation).unwrap());
    }

    struct PackedIndexCursor {
        keys: Vec<Vec<u8>>,
        position: Option<usize>,
    }

    impl PackedIndexCursor {
        fn position_at(&mut self, position: Option<usize>) -> CursorPosition {
            self.position = position.filter(|&i| i < self.keys.len());
            if self.position.is_some() {
                CursorPosition::Row
            } else {
                CursorPosition::End
            }
        }
    }

    impl IndexKeyCursor for PackedIndexCursor {
        fn eof(&self) -> DbResult<bool> {
            Ok(self.position.is_none())
        }

        fn first(&mut self) -> DbResult<()> {
            self.position_at(Some(0));
            Ok(())
        }

        fn previous(&mut self) -> DbResult<CursorPosition> {
            Ok(self.position_at(self.position.and_then(|i| i.checked_sub(1))))
        }

        fn next(&mut self, _: &mut NamedCollation<'_>) -> DbResult<CursorPosition> {
            Ok(self.position_at(self.position.map(|i| i + 1)))
        }

        fn payload(&mut self) -> DbResult<Vec<u8>> {
            Ok(self.keys[self.position.expect("cursor must be positioned")].clone())
        }
    }

    #[test]
    fn index_recovery_positions_the_cursor_and_propagates_corruption() {
        let index = Index {
            name: b"expr_idx".as_slice().into(),
            columns: vec![IndexedColumn::Expression, IndexedColumn::Rowid],
            row_estimates: Vec::new(),
            table: TableId(0),
            affinities: Vec::new(),
            schema: SchemaId(0),
            sort_orders: vec![SortFlags::default(); 2],
            collations: vec![KeyCollation::IntrinsicBinary, KeyCollation::IntrinsicBinary],
            predicate: None,
            expressions: Default::default(),
            root: SchemaRoot::Page(3),
            row_size_estimate: 0,
            key_columns: 1,
            on_error: ConflictAction::None,
            kind: IndexKind::Application,
            unordered: false,
            unique_not_null: false,
            resized: false,
            covering: false,
            no_skip_scan: false,
            has_stat1: false,
            no_query: false,
            ascending_key_bug: false,
            has_virtual_column: false,
            has_expression: true,
            not_indexed_columns: 0,
        };
        let info = index_info([binary(SortFlags::default()), binary(SortFlags::default())]);
        let mut cursor = PackedIndexCursor {
            keys: (1..=60)
                .map(|rowid| {
                    let mut bytes = vec![3, 7, 1];
                    bytes.extend(f64::from(rowid).to_be_bytes());
                    bytes.push(rowid);
                    bytes
                })
                .collect(),
            position: Some(29),
        };
        let table = test_table();
        let recover = |cursor: &mut PackedIndexCursor, expr, rowid, integrity| {
            scan_index_key(
                cursor,
                &index,
                &table,
                &unpacked(&info, &[Value::Real(expr), Value::Integer(rowid)]),
                integrity,
                &mut unexpected_collation,
            )
        };

        let rounding_delta = f64::from_bits(28.0_f64.to_bits() + 2);
        assert!(recover(&mut cursor, rounding_delta, 28, true).unwrap());
        assert_eq!(index_rowid(&cursor.payload().unwrap()).unwrap(), 28);

        cursor.position = Some(29);
        assert!(!recover(&mut cursor, 60.0, 60, true).unwrap());
        cursor.position = Some(29);
        assert!(recover(&mut cursor, 30.0, 60, false).unwrap());
        assert_eq!(index_rowid(&cursor.payload().unwrap()).unwrap(), 60);

        cursor.position = Some(0);
        assert!(recover(&mut cursor, 60.0, 60, true).unwrap());
        assert_eq!(index_rowid(&cursor.payload().unwrap()).unwrap(), 60);

        cursor.keys.push(vec![3, 7, 1, 0]);
        cursor.position = Some(60);
        assert_eq!(
            recover(&mut cursor, 61.0, 61, false).unwrap_err().code,
            ResultCode::CORRUPT
        );

        use storage::btmutex::BtreeLocks;
        use storage::btree::{
            cursor::{close_cursor, open_cursor_locked},
            mutation::{create_table, insert, InsertHint},
            transaction::{begin_transaction, open, BeginOptions},
            BtreePayload, TransactionRequest, BTREE_BLOBKEY, BTREE_MEMORY, BTREE_WRCSR,
        };
        use vfs::{os::OpenFlags, os_unix::part_02::UnixVfs};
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
        let key_info = Arc::new(index_info([
            binary(SortFlags::default()),
            binary(SortFlags::default()),
        ]));
        for data in [&cursor.keys[..60], &cursor.keys[60..]] {
            let root = create_table(&tree, &guard, BTREE_BLOBKEY).unwrap();
            let mut handle =
                open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, Some(key_info.clone()))
                    .unwrap();
            for (i, encoded_key) in data.iter().enumerate() {
                let rowid = i as i64 + 1;
                insert(
                    &mut tree,
                    &guard,
                    &mut handle,
                    &BtreePayload::Index {
                        encoded_key,
                        unpacked_key: &[Value::Real(rowid as f64), Value::Integer(rowid)],
                    },
                    InsertHint {
                        flags: 0,
                        seek: Ordering::Equal,
                    },
                    Some(IndexRecordOps {
                        unpack: &mut record_unpack,
                        compare: &mut |bytes, key| {
                            record_compare(bytes, key, &mut unexpected_collation)
                        },
                    }),
                )
                .unwrap();
            }
            if data.len() > 1 {
                handle.first(&tree, &guard).unwrap();
                let values = [Value::Real(rounding_delta), Value::Integer(28)];
                let key = unpacked(&key_info, &values);
                assert!(find_index_key(
                    (&tree, &guard),
                    &mut handle,
                    &index,
                    &table,
                    &key,
                    true,
                    &mut unexpected_collation
                )
                .unwrap());
                assert_eq!(cursor_index_rowid(&tree, &guard, &mut handle).unwrap(), 28);
            } else {
                handle.first(&tree, &guard).unwrap();
                let key = unpacked(&key_info, &[Value::Real(61.0), Value::Integer(61)]);
                let expected =
                    matching_index_key(&data[0], 1, &key, false, &mut unexpected_collation)
                        .unwrap_err();
                assert_eq!(
                    find_index_key(
                        (&tree, &guard),
                        &mut handle,
                        &index,
                        &table,
                        &key,
                        false,
                        &mut unexpected_collation
                    ),
                    Err(expected)
                );
            }
            close_cursor(&tree, &guard, handle).unwrap();
        }
        let mut index = index;
        index.columns.swap(0, 1);
        let named_info = Arc::new(index_info([
            KeyField {
                collation: KeyCollation::Named(b"test".as_slice().into()),
                sort: SortFlags::default(),
            },
            binary(SortFlags::default()),
        ]));
        let root = create_table(&tree, &guard, BTREE_BLOBKEY).unwrap();
        let mut handle =
            open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, Some(named_info.clone())).unwrap();
        let values = [
            Value::Text {
                bytes: b"a".to_vec(),
                encoding: Encoding::Utf8,
            },
            Value::Integer(1),
        ];
        insert(
            &mut tree,
            &guard,
            &mut handle,
            &BtreePayload::Index {
                encoded_key: &[3, 15, 9, b'a'],
                unpacked_key: &values,
            },
            InsertHint {
                flags: 0,
                seek: Ordering::Equal,
            },
            Some(IndexRecordOps {
                unpack: &mut record_unpack,
                compare: &mut |_, _| unreachable!("empty index"),
            }),
        )
        .unwrap();
        handle.first(&tree, &guard).unwrap();
        let probe = [
            Value::Text {
                bytes: b"b".to_vec(),
                encoding: Encoding::Utf8,
            },
            Value::Integer(1),
        ];
        let key = unpacked(&named_info, &probe);
        let fault_code = ResultCode(ResultCode::IOERR.0 | 1 << 8);
        let result = find_index_key(
            (&tree, &guard),
            &mut handle,
            &index,
            &table,
            &key,
            false,
            &mut |_, _, left, right| {
                storage::btree::transaction::trip_all_cursors(&tree, &guard, fault_code, false)?;
                Ok(left.bytes.cmp(right.bytes))
            },
        );
        assert_eq!(
            result,
            Err(DbError::new(fault_code, "B-tree cursor invalidated"))
        );
        close_cursor(&tree, &guard, handle).unwrap();
    }

    #[derive(Default)]
    struct TestHost {
        interrupt: InterruptFlag,
    }

    impl VmHost for TestHost {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }

        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }

        fn publish_trigger_changes(&mut self, _: i64) {
            unreachable!("statement listing tests do not return from trigger frames");
        }

        fn restore_trigger_counters(&mut self, _: TriggerCounters) {}

        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }
    }

    #[test]
    fn explain_rows_keep_detail_bytes_and_interrupt_before_rendering() {
        use crate::vdbeint::{
            display_p4, ExplainListing, ExplainMode, ExplainRow, P4Display, ProgramListing,
        };

        struct Display(usize);
        impl P4Display for Display {
            fn display_p4(&mut self, op: &Instruction) -> DbResult<Option<Vec<u8>>> {
                self.0 += 1;
                display_p4(op, |_| panic!("literal operand needs no host"))
            }
        }

        let mut builder = ProgramBuilder::new(ProgramLayout::default());
        let mut op = Instruction::new(Opcode::Explain, 2, 1, 17);
        op.p4 = P4::Bytes(Arc::from(&b"SCAN \xFF"[..]));
        builder.emit(op.clone()).unwrap();
        builder.emit(op).unwrap();
        let program = builder.finish().unwrap();
        let host = TestHost::default();
        let mut display = Display(0);
        let mut listing = ExplainListing::new(
            &program,
            ExplainMode::QueryPlan {
                include_triggers: false,
            },
        )
        .unwrap();
        assert_eq!(
            listing.next_row(&host, &mut display).unwrap(),
            Some(ExplainRow::QueryPlan {
                id: 2,
                parent: 1,
                auxiliary: 17,
                detail: Some(b"SCAN \xFF".to_vec()),
            })
        );
        host.interrupt.store(true);
        assert_eq!(
            listing.next_row(&host, &mut display).unwrap_err().code,
            ResultCode::INTERRUPT
        );
        assert_eq!(display.0, 1);
        assert!(listing.next_row(&host, &mut display).unwrap().is_none());
    }

    #[test]
    fn schema_expiration_uses_all_referenced_databases_and_excludes_the_current_statement() {
        let mut used = ProgramBuilder::new(ProgramLayout::default());
        used.metadata.databases.set(DbId::TEMP);
        used.emit(Instruction::new(Opcode::Halt, 0, 0, 0)).unwrap();
        let used = used.finish().unwrap();
        let mut unused = ProgramBuilder::new(ProgramLayout::default());
        unused
            .emit(Instruction::new(Opcode::Halt, 0, 0, 0))
            .unwrap();
        let unused = unused.finish().unwrap();
        let mut states = [StatementExpiration::Immediate; 3];
        StatementExpiration::expire_all(&mut states, true);
        StatementExpiration::expire_using_schema(
            states
                .iter_mut()
                .enumerate()
                .zip([&used, &used, &unused])
                .map(|((index, state), program)| {
                    (StatementId(index as u32), program.metadata().databases, state)
                }),
            DbId::TEMP,
            Some(StatementId(1)),
        );
        assert_eq!(
            states,
            [
                StatementExpiration::Immediate,
                StatementExpiration::BeforeRestart,
                StatementExpiration::BeforeRestart,
            ]
        );
    }

    #[test]
    fn nondeterministic_use_reports_the_call_context_without_reencoding_the_name() {
        let function = Arc::new(FuncDef::disabled(
            Arc::from(&b"now\xFF"[..]),
            0,
            Encoding::Utf8,
        ));
        let mut op = Instruction::new(Opcode::Function, 0, 0, 1);
        op.p4 = P4::Function(function);
        not_pure_func(&op).unwrap();
        op.opcode = Opcode::PureFunc;
        for (flags, expected) in [
            (
                NameFlags::IS_CHECK.union(NameFlags::GEN_COL),
                &b"non-deterministic use of now\xFF() in a CHECK constraint"[..],
            ),
            (
                NameFlags::GEN_COL,
                &b"non-deterministic use of now\xFF() in a generated column"[..],
            ),
            (
                NameFlags::PART_IDX,
                &b"non-deterministic use of now\xFF() in an index"[..],
            ),
        ] {
            op.p5 = flags.0 as u16;
            let error = not_pure_func(&op).unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert_eq!(error.message_bytes(), expected);
        }
    }

    #[test]
    fn virtual_table_error_moves_the_message_once_and_preserves_the_extended_code() {
        let mut error = DbError::new(ResultCode::CONSTRAINT_TRIGGER, "old");
        let mut message = Some(b"virtual table error \xFF".to_vec());
        import_vtab_errmsg(&mut error, &mut message);
        import_vtab_errmsg(&mut error, &mut message);
        assert_eq!(error.code, ResultCode::CONSTRAINT_TRIGGER);
        assert_eq!(error.message_bytes(), b"virtual table error \xFF");
        assert!(message.is_none());
    }

    #[test]
    fn schema_retry_uses_original_prepare_flags_and_bindings() {
        let flags = PrepareFlags(u32::from(PREPARE_SAVESQL))
            .union(PrepareFlags::NO_VTAB)
            .union(PrepareFlags::FROM_DDL);
        let metadata = StatementMetadata::new(flags);
        let layout = ProgramLayout {
            parameters: 1,
            ..ProgramLayout::default()
        };
        let sql = b"SELECT ?1";
        let mut old = ProgramBuilder::new(layout);
        old.metadata.sql = Some(sql.as_slice().into());
        old.emit(Instruction::new(Opcode::Halt, ResultCode::SCHEMA.0, 0, 0))
            .unwrap();
        let mut host = TestHost::default();
        let mut vm = VmState::new(Arc::new(old.finish().unwrap()), &host).unwrap();
        let mut value = Mem::default();
        value.set_int64(42);
        vm.bind(1, value).unwrap();

        assert!(
            matches!(vm.step(&mut host), Ok(Step::Reprepare(err)) if err.code == ResultCode::SCHEMA)
        );
        let request = metadata.reprepare_input(&vm).unwrap();
        assert_eq!(request.flags, flags);
        assert_eq!(request.sql, sql);
        assert!(StatementMetadata::new(PrepareFlags::NO_VTAB)
            .reprepare_input(&vm)
            .is_none());

        let mut replacement = ProgramBuilder::new(layout);
        replacement
            .emit(Instruction::new(Opcode::Halt, 0, 0, 0))
            .unwrap();
        vm.replace_program(Arc::new(replacement.finish().unwrap()), &host)
            .unwrap();
        assert_eq!(vm.bindings()[0].int_value(), 42);
        assert_eq!(metadata.reprepare_input(&vm).unwrap().flags, flags);
        assert_eq!(vm.saved_sql(), Some(sql.as_slice()));
        assert!(matches!(vm.step(&mut host), Ok(Step::Done)));
    }

    #[test]
    fn finalization_distinguishes_zero_counted_changes_from_no_publication() {
        let mut builder = ProgramBuilder::new(ProgramLayout::default());
        builder
            .emit(Instruction::new(Opcode::Transaction, 0, 1, 0))
            .unwrap();
        let program = builder.finish().unwrap();
        let mut halt = HaltContext {
            program: &program,
            error: None,
            action: ConflictAction::None,
            statement_journal: None,
            changes: 0,
        };
        let mut metadata = StatementMetadata::default();
        assert_eq!(metadata.changes_to_publish(&halt, false), None);
        metadata.count_changes();
        assert_eq!(metadata.changes_to_publish(&halt, false), Some(0));
        halt.changes = 5;
        assert_eq!(metadata.changes_to_publish(&halt, false), Some(5));
        assert_eq!(metadata.changes_to_publish(&halt, true), Some(0));
    }

    #[test]
    fn reprepare_shares_the_high_bit_without_downgrading_unconditional_requests() {
        let mut mask = ReprepareOnBind::default();
        mask.register(32, true).unwrap();
        assert_eq!(mask.policy(31).unwrap(), BindReprepare::None);
        assert_eq!(mask.policy(35).unwrap(), BindReprepare::SmallInteger);
        mask.register(35, false).unwrap();
        mask.register(32, true).unwrap();
        assert_eq!(mask.policy(32).unwrap(), BindReprepare::Any);
        assert_eq!(mask.register(0, false).unwrap_err().code, ResultCode::RANGE);
    }

    fn test_table() -> Table {
        Table {
            name: b"t".as_slice().into(),
            columns: vec![Column {
                name: b"c".as_slice().into(),
                declared_type: None,
                standard_type: ColumnType::Integer,
                collation: None,
                affinity: Affinity::Integer,
                not_null: Default::default(),
                size_estimate: 0,
                name_hash: 0,
                default_index: None,
                flags: ColumnFlags::default(),
            }],
            indexes: Vec::new(),
            affinities: Vec::new(),
            checks_or_view_column_names: Default::default(),
            root: SchemaRoot::Page(2),
            flags: TableFlags::default(),
            integer_primary_key_column: None,
            non_virtual_columns: 1,
            row_estimate: 0,
            row_size_estimate: 0,
            key_conflict: Default::default(),
            kind: TableKind::Ordinary {
                add_column_offset: 0,
                foreign_keys: Vec::new(),
                defaults: Default::default(),
            },
            triggers: Vec::new(),
            schema: SchemaId(0),
            column_hashes: [0; 16],
        }
    }

    #[test]
    fn preupdate_passes_borrowed_values_and_suppresses_without_rowid_keys() {
        struct Values(Value, Value);
        impl PreUpdateValues for Values {
            fn old(&self, _: u16) -> DbResult<&Value> {
                Ok(&self.0)
            }
            fn new_value(&self, _: u16) -> DbResult<&Value> {
                Ok(&self.1)
            }
        }

        let mut table = test_table();
        let seen = Arc::new(Mutex::new(Vec::new()));
        let observed = seen.clone();
        let hook: PreUpdateHook = Arc::new(move |event| {
            assert_eq!(event.op, ChangeOp::Update);
            assert_eq!(
                (event.database, event.table),
                (b"main".as_slice(), b"t".as_slice())
            );
            assert_eq!(event.values.old(0).unwrap(), &Value::Integer(3));
            assert_eq!(event.values.new_value(0).unwrap(), &Value::Integer(4));
            assert_eq!(event.column_count, 1);
            assert_eq!(event.trigger_depth, 2);
            observed
                .lock()
                .unwrap()
                .push((event.old_rowid, event.new_rowid));
        });
        let values = Values(Value::Integer(3), Value::Integer(4));
        let update = || PreUpdateChange {
            key: PreUpdateKey::Update { old: 10, new: 11 },
            trigger_depth: 2,
            blob_write_column: None,
            values: &values,
        };
        preupdate_hook(&hook, b"main", &table, update()).unwrap();
        table.flags = TableFlags::WITHOUT_ROWID;
        preupdate_hook(&hook, b"main", &table, update()).unwrap();
        assert_eq!(*seen.lock().unwrap(), [(Some(10), Some(11)), (None, None)]);
    }
}
