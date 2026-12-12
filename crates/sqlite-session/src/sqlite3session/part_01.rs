//! Session capture and shared changeset wire primitives.

#![forbid(unsafe_code)]

use crate::sqlite3session::{
    ChangesetIndirect, ChangesetInput, ChangesetOp, ChangesetOutput, ChangesetStartFlags,
    SessionTableFilter, SQLITE_SESSION_OBJCONFIG_ROWID, SQLITE_SESSION_OBJCONFIG_SIZE,
};
use core::sqliteint::{
    ChangeOp, DbError, DbResult, Encoding, PreUpdate, PreUpdateHook, ResultCode, Value,
};
use core::sqlitelimit::{SQLITE_MAX_ALLOCATION_SIZE, SQLITE_MAX_LENGTH};
use core::util;
use core::vdbemem::{Mem, ValueSettings};
use std::borrow::Cow;
use std::fmt;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, Weak};

const SESSIONS_ROWID: &[u8] = b"_rowid_";
const SESSIONS_STRM_CHUNK_SIZE: usize = 1024;
const SESSION_MAX_BUFFER_SZ: usize = 0x7fff_feff;
pub(super) const STAT1_METADATA_SQL: &[u8] = b"SELECT 0, 'tbl',  '', 0, '', 1, 0     UNION ALL \
      SELECT 1, 'idx',  '', 0, '', 2, 0     UNION ALL \
      SELECT 2, 'stat', '', 0, '', 0, 0";

pub const DELETE: u8 = 9;
pub const INSERT: u8 = 18;
pub const UPDATE: u8 = 23;
const UNDEFINED: u8 = 0;
const INTEGER: u8 = 1;
const REAL: u8 = 2;
const TEXT: u8 = 3;
const BLOB: u8 = 4;
const NULL: u8 = 5;

static STREAM_CHUNK_SIZE: AtomicUsize = AtomicUsize::new(SESSIONS_STRM_CHUNK_SIZE);

/// Shared backing for the global stream-size configuration in the session API.
pub fn stream_chunk_size(setting: i32) -> usize {
    if setting > 0 {
        STREAM_CHUNK_SIZE.store(setting as usize, Ordering::Relaxed);
        setting as usize
    } else {
        STREAM_CHUNK_SIZE.load(Ordering::Relaxed)
    }
}

fn nomem() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

fn corrupt() -> DbError {
    DbError::new(ResultCode::CORRUPT, "malformed changeset")
}

fn schema() -> DbError {
    DbError::new(ResultCode::SCHEMA, "database schema has changed")
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

pub(super) fn session_text_utf8(bytes: &[u8], encoding: Encoding) -> DbResult<Cow<'_, [u8]>> {
    if encoding == Encoding::Utf8 {
        return Ok(Cow::Borrowed(bytes));
    }
    let mut mem = Mem::from_value(
        Value::Text {
            bytes: copy_bytes(bytes)?,
            encoding,
        },
        ValueSettings::default(),
    );
    mem.change_encoding(Encoding::Utf8)?;
    let Value::Text { bytes, .. } = mem.into_value()? else {
        unreachable!("translating a text cell preserves its type");
    };
    Ok(Cow::Owned(bytes))
}

fn session_varint_len(n: usize) -> usize {
    usize::from(util::varint_len(n as u64))
}

fn session_varint_put(n: usize, bytes: &mut [u8; 9]) -> DbResult<usize> {
    let n = u32::try_from(n).map_err(|_| nomem())?;
    Ok(usize::from(util::put_varint(bytes, u64::from(n))?))
}

pub fn session_varint_get(bytes: &[u8]) -> DbResult<(usize, usize)> {
    let (value, len) = util::get_varint32(bytes)?;
    Ok(((value & 0x7fff_ffff) as usize, usize::from(len)))
}

fn session_varint_get_safe(bytes: &[u8]) -> DbResult<(usize, usize)> {
    let mut padded = [0; 9];
    if bytes.len() < padded.len() {
        padded[..bytes.len()].copy_from_slice(bytes);
        session_varint_get(&padded)
    } else {
        session_varint_get(bytes)
    }
}

#[derive(Default)]
pub struct SessionBuffer(pub Vec<u8>);

impl SessionBuffer {
    pub fn grow(&mut self, additional: usize) -> DbResult<()> {
        let required = self
            .0
            .len()
            .checked_add(additional)
            .filter(|&size| size <= SESSION_MAX_BUFFER_SZ)
            .ok_or_else(nomem)?;
        if required > self.0.capacity() {
            let mut capacity = self.0.capacity().max(128);
            loop {
                capacity = (capacity * 2).min(SESSION_MAX_BUFFER_SZ);
                if capacity >= required {
                    break;
                }
            }
            self.0.try_reserve_exact(capacity - self.0.len())?;
        }
        Ok(())
    }

    pub fn append_byte(&mut self, value: u8) -> DbResult<()> {
        self.grow(1)?;
        self.0.push(value);
        Ok(())
    }

    pub fn append_blob(&mut self, bytes: &[u8]) -> DbResult<()> {
        self.grow(bytes.len())?;
        self.0.extend_from_slice(bytes);
        Ok(())
    }

    pub fn append_varint(&mut self, value: usize) -> DbResult<()> {
        self.grow(9)?;
        let mut bytes = [0; 9];
        let len = session_varint_put(value, &mut bytes)?;
        self.0.extend_from_slice(&bytes[..len]);
        Ok(())
    }

    pub fn append_str(&mut self, bytes: &[u8]) -> DbResult<()> {
        self.grow(bytes.len().checked_add(1).ok_or_else(nomem)?)?;
        self.0.extend_from_slice(bytes);
        Ok(())
    }

    pub fn append_printf(&mut self, args: fmt::Arguments<'_>) -> DbResult<()> {
        fmt::write(self, args).map_err(|_| nomem())
    }

    pub fn append_ident(&mut self, identifier: &[u8], quote: u8) -> DbResult<()> {
        let limit = identifier
            .len()
            .checked_mul(2)
            .and_then(|n| n.checked_add(4))
            .ok_or_else(nomem)?;
        self.grow(limit)?;
        self.0.push(quote);
        for &byte in identifier {
            if byte == quote {
                self.0.push(byte);
            }
            self.0.push(byte);
        }
        self.0.push(quote);
        Ok(())
    }

    pub fn append_value(&mut self, value: Option<&Value>) -> DbResult<()> {
        WireValue::from_sql(value)?.serialize(self)
    }

    pub fn append_table_header(&mut self, patchset: bool, name: &[u8], pk: &[u8]) -> DbResult<()> {
        self.append_byte(if patchset { b'P' } else { b'T' })?;
        self.append_varint(pk.len())?;
        self.append_blob(pk)?;
        self.append_blob(name)?;
        self.append_byte(0)
    }
}

impl fmt::Write for SessionBuffer {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.append_str(text.as_bytes()).map_err(|_| fmt::Error)
    }
}

enum WireValue<'a> {
    Undefined,
    Null,
    Integer(i64),
    Real(f64),
    Text(Cow<'a, [u8]>),
    Blob(&'a [u8], usize),
}

impl<'a> WireValue<'a> {
    fn from_sql(value: Option<&'a Value>) -> DbResult<Self> {
        Ok(match value {
            None => Self::Undefined,
            Some(Value::Null | Value::NoChange) => Self::Null,
            Some(Value::Integer(value)) => Self::Integer(*value),
            Some(Value::IntReal(value)) => Self::Real(*value as f64),
            Some(Value::Real(value)) if value.is_nan() => Self::Null,
            Some(Value::Real(value)) => Self::Real(*value),
            Some(Value::Text { bytes, encoding }) => {
                Self::Text(session_text_utf8(bytes, *encoding)?)
            }
            Some(Value::Blob(bytes)) => Self::Blob(bytes, 0),
            Some(Value::ZeroBlob(tail)) => {
                Self::Blob(&[], usize::try_from(*tail).map_err(|_| nomem())?)
            }
            Some(Value::BlobWithZeros { prefix, tail }) => {
                Self::Blob(prefix, usize::try_from(*tail).map_err(|_| nomem())?)
            }
        })
    }

    fn tag(&self) -> u8 {
        match self {
            Self::Undefined => UNDEFINED,
            Self::Null => NULL,
            Self::Integer(_) => INTEGER,
            Self::Real(_) => REAL,
            Self::Text(_) => TEXT,
            Self::Blob(..) => BLOB,
        }
    }

    fn payload_len(prefix: &[u8], tail: usize) -> DbResult<usize> {
        prefix
            .len()
            .checked_add(tail)
            .filter(|&n| n <= SESSION_MAX_BUFFER_SZ)
            .ok_or_else(nomem)
    }

    fn serialized_len(&self) -> DbResult<usize> {
        let len = match self {
            Self::Text(bytes) => Self::payload_len(bytes, 0)?,
            Self::Blob(prefix, tail) => Self::payload_len(prefix, *tail)?,
            Self::Integer(_) | Self::Real(_) => return Ok(9),
            Self::Undefined | Self::Null => return Ok(1),
        };
        Ok(1 + session_varint_len(len) + len)
    }

    fn serialize(&self, buffer: &mut SessionBuffer) -> DbResult<()> {
        buffer.grow(self.serialized_len()?)?;
        buffer.0.push(self.tag());
        let (prefix, tail) = match self {
            Self::Undefined | Self::Null => return Ok(()),
            Self::Integer(value) => return buffer.append_blob(&value.to_be_bytes()),
            Self::Real(value) => return buffer.append_blob(&value.to_bits().to_be_bytes()),
            Self::Text(bytes) => (bytes.as_ref(), 0),
            Self::Blob(prefix, tail) => (*prefix, *tail),
        };
        let mut varint = [0; 9];
        let len = session_varint_put(prefix.len() + tail, &mut varint)?;
        buffer.0.extend_from_slice(&varint[..len]);
        buffer.0.extend_from_slice(prefix);
        buffer.0.resize(buffer.0.len() + tail, 0);
        Ok(())
    }

    fn hash(&self, hash: u32) -> DbResult<u32> {
        let hash = hash_append(hash, u32::from(self.tag()));
        Ok(match self {
            Self::Integer(value) => hash_i64(hash, *value),
            Self::Real(value) => hash_i64(hash, value.to_bits() as i64),
            Self::Text(bytes) => hash_blob(hash, bytes),
            Self::Blob(prefix, tail) => {
                Self::payload_len(prefix, *tail)?;
                // The zero-byte transform has period 16 on a 32-bit word.
                (0..tail % 16).fold(hash_blob(hash, prefix), |hash, _| hash_append(hash, 0))
            }
            Self::Null | Self::Undefined => hash,
        })
    }

    fn matches(&self, field: &[u8]) -> DbResult<bool> {
        if field.first() != Some(&self.tag()) {
            return Ok(false);
        }
        Ok(match self {
            Self::Undefined | Self::Null => true,
            Self::Integer(value) => field_i64(field)? == *value,
            Self::Real(value) => f64::from_bits(field_i64(field)? as u64) == *value,
            Self::Text(bytes) => field_payload(field)? == bytes.as_ref(),
            Self::Blob(prefix, tail) => {
                let bytes = field_payload(field)?;
                bytes.len() == Self::payload_len(prefix, *tail)?
                    && bytes.starts_with(prefix)
                    && bytes[prefix.len()..].iter().all(|&byte| byte == 0)
            }
        })
    }
}

fn hash_append(hash: u32, add: u32) -> u32 {
    (hash << 3) ^ hash ^ add
}

fn hash_i64(hash: u32, value: i64) -> u32 {
    hash_append(hash_append(hash, value as u32), (value >> 32) as u32)
}

fn hash_blob(hash: u32, bytes: &[u8]) -> u32 {
    bytes
        .iter()
        .fold(hash, |hash, &byte| hash_append(hash, u32::from(byte)))
}

fn field_i64(field: &[u8]) -> DbResult<i64> {
    let bytes = field.get(1..9).ok_or_else(corrupt)?;
    Ok(util::get_8byte(bytes)? as i64)
}

fn field_payload(field: &[u8]) -> DbResult<&[u8]> {
    let (len, width) = session_varint_get(field.get(1..).ok_or_else(corrupt)?)?;
    field.get(1 + width..1 + width + len).ok_or_else(corrupt)
}

pub fn session_serial_len(bytes: &[u8]) -> DbResult<usize> {
    Ok(match *bytes.first().ok_or_else(corrupt)? {
        INTEGER | REAL => 9,
        TEXT | BLOB => {
            let (len, width) = session_varint_get(&bytes[1..])?;
            1 + width + len
        }
        _ => 1,
    })
}

fn split_field<'a>(cursor: &mut &'a [u8]) -> DbResult<&'a [u8]> {
    let len = session_serial_len(cursor)?;
    let (field, tail) = cursor.split_at_checked(len).ok_or_else(corrupt)?;
    *cursor = tail;
    Ok(field)
}

pub fn session_skip_record(cursor: &mut &[u8], columns: usize) -> DbResult<()> {
    for _ in 0..columns {
        split_field(cursor)?;
    }
    Ok(())
}

pub fn session_change_hash(pk: &[u8], pk_only: bool, mut record: &[u8]) -> DbResult<u32> {
    let mut hash = 0;
    for &key in pk {
        if pk_only && key == 0 {
            continue;
        }
        let field = split_field(&mut record)?;
        if key != 0 {
            hash = hash_append(hash, u32::from(field[0]));
            hash = match field[0] {
                INTEGER | REAL => hash_i64(hash, field_i64(field)?),
                TEXT | BLOB => hash_blob(hash, field_payload(field)?),
                UNDEFINED | NULL => hash,
                _ => return Err(corrupt()),
            };
        }
    }
    Ok(hash)
}

pub fn session_change_equal(
    pk: &[u8],
    left_pk_only: bool,
    mut left: &[u8],
    right_pk_only: bool,
    mut right: &[u8],
) -> DbResult<bool> {
    for &key in pk {
        if key != 0 {
            if split_field(&mut left)? != split_field(&mut right)? {
                return Ok(false);
            }
        } else {
            if !left_pk_only {
                split_field(&mut left)?;
            }
            if !right_pk_only {
                split_field(&mut right)?;
            }
        }
    }
    Ok(true)
}

fn session_merge_value<'a>(
    left: &mut &'a [u8],
    right: &mut Option<&'a [u8]>,
) -> DbResult<&'a [u8]> {
    let preferred = right.as_mut().map(split_field).transpose()?;
    let fallback = split_field(left)?;
    Ok(preferred
        .filter(|field| field[0] != UNDEFINED)
        .unwrap_or(fallback))
}

pub fn session_merge_record<'a>(
    output: &mut SessionBuffer,
    columns: usize,
    mut left: &'a [u8],
    right: &'a [u8],
) -> DbResult<()> {
    let mut right = Some(right);
    for _ in 0..columns {
        output.append_blob(session_merge_value(&mut left, &mut right)?)?;
    }
    Ok(())
}

pub fn session_merge_update(
    output: &mut SessionBuffer,
    pk: &[u8],
    patchset: bool,
    old: (&[u8], Option<&[u8]>),
    new: (&[u8], Option<&[u8]>),
) -> DbResult<bool> {
    let rewind = output.0.len();
    if !patchset {
        let (mut old1, mut old2) = old;
        let (mut new1, mut new2) = new;
        let mut changed = false;
        for &key in pk {
            let before = session_merge_value(&mut old1, &mut old2)?;
            let after = session_merge_value(&mut new1, &mut new2)?;
            if key != 0 || before != after {
                changed |= key == 0;
                output.append_blob(before)?;
            } else {
                output.append_byte(UNDEFINED)?;
            }
        }
        if !changed {
            output.0.truncate(rewind);
            return Ok(false);
        }
    }
    let (mut old1, mut old2) = old;
    let (mut new1, mut new2) = new;
    for &key in pk {
        let before = session_merge_value(&mut old1, &mut old2)?;
        let after = session_merge_value(&mut new1, &mut new2)?;
        if !patchset && (key != 0 || before == after) {
            output.append_byte(UNDEFINED)?;
        } else {
            output.append_blob(after)?;
        }
    }
    Ok(true)
}

pub enum ChangesetSource<'a> {
    Buffer(&'a [u8]),
    Stream(Box<ChangesetInput<'a>>),
}

/// An independent wire reader. Iterators keep their own reader private.
pub struct SessionInput<'a> {
    source: ChangesetSource<'a>,
    buffer: SessionBuffer,
    pub(crate) current: usize,
    pub(crate) next: usize,
    pub(crate) no_discard: bool,
    eof: bool,
}

impl<'a> SessionInput<'a> {
    pub fn new(source: ChangesetSource<'a>) -> Self {
        Self {
            eof: matches!(source, ChangesetSource::Buffer(_)),
            source,
            buffer: SessionBuffer::default(),
            current: 0,
            next: 0,
            no_discard: false,
        }
    }

    pub fn data(&self) -> &[u8] {
        match &self.source {
            ChangesetSource::Buffer(bytes) => bytes,
            ChangesetSource::Stream(_) => &self.buffer.0,
        }
    }

    pub fn remaining(&self) -> &[u8] {
        self.data().get(self.next..).unwrap_or_default()
    }

    pub(crate) fn discard_data(&mut self) {
        if matches!(self.source, ChangesetSource::Stream(_)) && self.current >= stream_chunk_size(0)
        {
            self.buffer.0.drain(..self.current);
            self.next -= self.current;
            self.current = 0;
        }
    }

    pub fn input_buffer(&mut self, bytes: usize) -> DbResult<()> {
        while !self.eof && self.next.saturating_add(bytes) >= self.buffer.0.len() {
            let chunk = stream_chunk_size(0);
            if !self.no_discard {
                self.discard_data();
            }
            let ChangesetSource::Stream(input) = &mut self.source else {
                break;
            };
            self.buffer.grow(chunk)?;
            let len = self.buffer.0.len();
            self.buffer.0.resize(len + chunk, 0);
            match input(&mut self.buffer.0[len..]) {
                Ok(n) if n <= chunk => {
                    self.buffer.0.truncate(len + n);
                    self.eof = n == 0;
                }
                Ok(_) => {
                    self.buffer.0.truncate(len);
                    return Err(misuse("invalid changeset input length"));
                }
                Err(error) => {
                    self.buffer.0.truncate(len);
                    return Err(error);
                }
            }
        }
        Ok(())
    }

    pub fn buffer_record(&mut self, columns: usize) -> DbResult<usize> {
        let mut len = 0;
        for _ in 0..columns {
            self.input_buffer(len + 10)?;
            let field = self.remaining().get(len..).ok_or_else(corrupt)?;
            match *field.first().ok_or_else(corrupt)? {
                TEXT | BLOB => {
                    let (value_len, width) = session_varint_get_safe(&field[1..])?;
                    len += 1 + width + value_len;
                    self.input_buffer(len)?;
                }
                INTEGER | REAL => len += 9,
                UNDEFINED | NULL => len += 1,
                _ => return Err(corrupt()),
            }
            if len > self.remaining().len() {
                return Err(corrupt());
            }
        }
        Ok(len)
    }

    pub fn read_record(
        &mut self,
        columns: usize,
        pk_only: Option<&[u8]>,
    ) -> DbResult<Vec<Option<Value>>> {
        let mut record = Vec::new();
        self.read_record_into(columns, pk_only, &mut record)?;
        Ok(record)
    }

    pub(crate) fn read_record_into(
        &mut self,
        columns: usize,
        pk_only: Option<&[u8]>,
        record: &mut Vec<Option<Value>>,
    ) -> DbResult<()> {
        if pk_only.is_some_and(|pk| pk.len() != columns) {
            return Err(corrupt());
        }
        record.clear();
        record.try_reserve_exact(columns)?;
        for column in 0..columns {
            if pk_only.is_some_and(|pk| pk[column] == 0) {
                record.push(None);
            } else {
                record.push(self.read_value()?);
            }
        }
        Ok(())
    }

    fn read_value(&mut self) -> DbResult<Option<Value>> {
        self.read_value_with_limits(SQLITE_MAX_LENGTH as usize, SQLITE_MAX_ALLOCATION_SIZE)
    }

    fn read_value_with_limits(
        &mut self,
        length_limit: usize,
        allocation_limit: usize,
    ) -> DbResult<Option<Value>> {
        self.input_buffer(9)?;
        let tag = *self.remaining().first().ok_or_else(corrupt)?;
        self.next += 1;
        Ok(match tag {
            UNDEFINED => None,
            INTEGER | REAL => {
                let data = self.remaining().get(..8).ok_or_else(corrupt)?;
                let bits = util::get_8byte(data)?;
                self.next += 8;
                Some(if tag == INTEGER {
                    Value::Integer(bits as i64)
                } else {
                    let real = f64::from_bits(bits);
                    if real.is_nan() {
                        Value::Null
                    } else {
                        Value::Real(real)
                    }
                })
            }
            TEXT | BLOB => {
                let (len, width) = session_varint_get_safe(self.remaining())?;
                if width > self.remaining().len() {
                    return Err(corrupt());
                }
                self.next += width;
                self.input_buffer(len)?;
                let payload = self.remaining().get(..len).ok_or_else(corrupt)?;
                let value = Self::detached_bytes(tag, payload, length_limit, allocation_limit);
                self.next += len;
                Some(value?)
            }
            // The decoded-value path initializes every nonzero tag to SQL NULL.
            _ => Some(Value::Null),
        })
    }

    fn detached_bytes(
        tag: u8,
        payload: &[u8],
        length_limit: usize,
        allocation_limit: usize,
    ) -> DbResult<Value> {
        // SQLite allocates and copies the payload before the detached value checks its length.
        let capacity = payload
            .len()
            .checked_add(1)
            .filter(|&size| size <= allocation_limit)
            .ok_or_else(nomem)?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(capacity)?;
        bytes.extend_from_slice(payload);
        Ok(if bytes.len() > length_limit {
            Value::Null
        } else if tag == TEXT {
            Value::Text {
                bytes,
                encoding: Encoding::Utf8,
            }
        } else {
            Value::Blob(bytes)
        })
    }

    /// Return the column count, varint width and total header length (without the marker).
    pub fn buffer_table_header(&mut self) -> DbResult<(usize, usize, usize)> {
        self.input_buffer(9)?;
        let (columns, width) = session_varint_get_safe(self.remaining())?;
        if columns > 65_536 {
            return Err(corrupt());
        }
        let mut end = width + columns;
        self.input_buffer(end + 100)?;
        loop {
            let remaining = self.remaining();
            if let Some(tail) = remaining.get(end..) {
                if let Some(nul) = tail.iter().position(|&byte| byte == 0) {
                    return Ok((columns, width, end + nul + 1));
                }
                end += tail.len();
            }
            self.input_buffer(end + 100)?;
            if end >= self.remaining().len() {
                return Err(corrupt());
            }
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct ChangesetTable {
    pub name: Vec<u8>,
    pub primary_key: Vec<u8>,
}

impl ChangesetTable {
    /// Decode a standalone wire header, starting just after its `T` or `P` marker.
    pub fn decode(bytes: &[u8]) -> DbResult<Self> {
        let mut reader = sqlite3changeset_start(bytes)?;
        reader.read_table_header()?;
        reader.table.ok_or_else(corrupt)
    }
}

/// Opaque iterator state; row views borrow the iterator until it advances.
///
/// ```compile_fail
/// use session::sqlite3session::part_01::sqlite3changeset_start;
/// let mut iter = sqlite3changeset_start(&[]).unwrap();
/// iter.old.clear();
/// ```
///
/// ```compile_fail
/// use session::sqlite3session::part_01::sqlite3changeset_start;
/// let mut iter = sqlite3changeset_start(&[]).unwrap();
/// iter.input.next = usize::MAX;
/// ```
pub struct ChangesetIterator<'a> {
    pub(crate) input: SessionInput<'a>,
    pub(crate) table: Option<ChangesetTable>,
    pub(crate) patchset: bool,
    pub(crate) invert: bool,
    pub(crate) skip_empty: bool,
    pub(crate) error: Option<DbError>,
    pub(crate) operation: Option<ChangeOp>,
    pub(crate) indirect: ChangesetIndirect,
    pub(crate) old: Vec<Option<Value>>,
    pub(crate) new: Vec<Option<Value>>,
    pub(crate) conflict: Option<Vec<Value>>,
    pub(crate) foreign_key_conflicts: Option<i32>,
}

impl ChangesetIterator<'_> {
    pub fn is_streaming(&self) -> bool {
        matches!(self.input.source, ChangesetSource::Stream(_))
    }

    pub fn is_inverted(&self) -> bool {
        self.invert
    }

    pub fn skips_empty(&self) -> bool {
        self.skip_empty
    }

    pub fn is_patchset(&self) -> bool {
        self.patchset
    }

    pub fn operation(&self) -> Option<ChangesetOp<'_>> {
        let table = self.table.as_ref()?;
        Some(ChangesetOp {
            table: &table.name,
            columns: table.primary_key.len(),
            operation: self.operation?,
            indirect: self.indirect,
        })
    }

    pub fn primary_key(&self) -> Option<&[u8]> {
        self.operation?;
        Some(&self.table.as_ref()?.primary_key)
    }

    pub fn old_values(&self) -> Option<&[Option<Value>]> {
        matches!(self.operation?, ChangeOp::Delete | ChangeOp::Update).then_some(&self.old)
    }

    pub fn new_values(&self) -> Option<&[Option<Value>]> {
        matches!(self.operation?, ChangeOp::Insert | ChangeOp::Update).then_some(&self.new)
    }

    pub fn conflict_values(&self) -> Option<&[Value]> {
        self.conflict.as_deref()
    }

    pub fn foreign_key_conflicts(&self) -> Option<i32> {
        self.foreign_key_conflicts
    }

    /// Read a table header after its T/P marker has been consumed.
    pub(crate) fn read_table_header(&mut self) -> DbResult<()> {
        if let Some(error) = &self.error {
            return Err(error.clone());
        }
        let result: DbResult<()> = (|| {
            let (columns, width, end) = self.input.buffer_table_header()?;
            if columns == 0 {
                return Err(corrupt());
            }
            let bytes = self.input.remaining();
            for values in [&mut self.old, &mut self.new] {
                values.clear();
                values.try_reserve_exact(columns)?;
                values.resize_with(columns, || None);
            }
            self.table = Some(ChangesetTable {
                primary_key: copy_bytes(&bytes[width..width + columns])?,
                name: copy_bytes(&bytes[width + columns..end - 1])?,
            });
            self.input.next += end;
            Ok(())
        })();
        if let Err(error) = &result {
            self.error = Some(error.clone());
        }
        result
    }
}

pub fn session_changeset_start(
    source: ChangesetSource<'_>,
    flags: ChangesetStartFlags,
    skip_empty: bool,
) -> ChangesetIterator<'_> {
    ChangesetIterator {
        input: SessionInput::new(source),
        table: None,
        patchset: false,
        invert: flags.contains(ChangesetStartFlags::INVERT),
        skip_empty,
        error: None,
        operation: None,
        indirect: ChangesetIndirect(0),
        old: Vec::new(),
        new: Vec::new(),
        conflict: None,
        foreign_key_conflicts: None,
    }
}

pub fn sqlite3changeset_start(data: &[u8]) -> DbResult<ChangesetIterator<'_>> {
    sqlite3changeset_start_v2(data, ChangesetStartFlags::default())
}

pub fn sqlite3changeset_start_v2(
    data: &[u8],
    flags: ChangesetStartFlags,
) -> DbResult<ChangesetIterator<'_>> {
    Ok(session_changeset_start(
        ChangesetSource::Buffer(data),
        flags,
        false,
    ))
}

pub fn sqlite3changeset_start_strm(
    input: Box<ChangesetInput<'_>>,
) -> DbResult<ChangesetIterator<'_>> {
    sqlite3changeset_start_v2_strm(input, ChangesetStartFlags::default())
}

pub fn sqlite3changeset_start_v2_strm(
    input: Box<ChangesetInput<'_>>,
    flags: ChangesetStartFlags,
) -> DbResult<ChangesetIterator<'_>> {
    Ok(session_changeset_start(
        ChangesetSource::Stream(input),
        flags,
        false,
    ))
}

/// One row of `table_xinfo`, retaining the original preupdate column index.
pub struct SessionColumn {
    pub name: Vec<u8>,
    pub default_sql: Option<Vec<u8>>,
    pub index: u16,
    pub primary_key: u8,
    pub hidden: bool,
}

/// A prepared statement scoped to the session connection.
pub trait SessionStatement {
    fn bind(&mut self, parameter: usize, value: &Value) -> DbResult<()>;
    fn step(&mut self) -> DbResult<Option<&[Value]>>;
    /// Step once and return the unmodified row and `sqlite3_column_int64` of
    /// its zero-based column. Coerce the live result cell before projecting it
    /// to `Value`, since `Value::Blob` does not retain the cell's encoding.
    fn step_with_int64(&mut self, column: usize) -> DbResult<Option<(&[Value], i64)>>;
    fn reset(&mut self) -> DbResult<()>;
    fn finalize(self: Box<Self>) -> DbResult<()>;
}

/// Connection services used by session capture (no session dependency in the engine).
pub trait SessionHost: Send + Sync {
    /// Invoke `work` exactly once under connection admission. SQL and callbacks
    /// on this thread may reenter the same admission scope.
    fn with_session_scope(&self, work: &mut dyn FnMut());
    /// The single session chain owned by this connection.
    fn session_hooks(&self) -> &Arc<SessionHooks>;
    /// Replace the connection's one preupdate slot, without invoking the hook.
    fn set_preupdate_hook(&self, hook: Option<PreUpdateHook>);
    /// Read ordered table metadata, or `None` for a missing table.
    fn table_xinfo(&self, database: &[u8], table: &[u8]) -> DbResult<Option<Vec<SessionColumn>>>;
    /// Check table existence (not views) through schema metadata, without preparing
    /// SQL or invoking authorizer/trace callbacks. Propagate schema loading errors.
    fn table_exists(&self, database: &[u8], table: &[u8]) -> DbResult<bool>;
    fn prepare(&self, sql: &[u8]) -> DbResult<Box<dyn SessionStatement + '_>>;
}

#[derive(Default)]
pub struct SessionHooks {
    chain: Mutex<SessionChain>,
}

#[derive(Default)]
struct SessionChain {
    next: u64,
    sessions: Vec<(u64, Weak<Capture>)>,
}

impl SessionHooks {
    fn register(self: &Arc<Self>, host: &dyn SessionHost, session: &Arc<Capture>) -> DbResult<u64> {
        let id = {
            let mut chain = self.chain.lock().expect("session chain poisoned");
            chain.sessions.try_reserve(1)?;
            chain.next = chain.next.checked_add(1).ok_or_else(nomem)?;
            let id = chain.next;
            chain.sessions.push((id, Arc::downgrade(session)));
            id
        };
        self.install(host);
        Ok(id)
    }

    fn remove(self: &Arc<Self>, host: &dyn SessionHost, id: u64) {
        self.chain
            .lock()
            .expect("session chain poisoned")
            .sessions
            .retain(|(key, _)| *key != id);
        self.install(host);
    }

    fn install(self: &Arc<Self>, host: &dyn SessionHost) {
        let active = !self
            .chain
            .lock()
            .expect("session chain poisoned")
            .sessions
            .is_empty();
        let chain = Arc::downgrade(self);
        let hook: Option<PreUpdateHook> = active.then(|| -> PreUpdateHook {
            Arc::new(move |event| {
                if let Some(chain) = chain.upgrade() {
                    chain.dispatch(event);
                }
            })
        });
        host.set_preupdate_hook(hook);
    }

    fn dispatch(&self, event: PreUpdate<'_>) {
        let mut last = None;
        loop {
            let session = {
                let chain = self.chain.lock().expect("session chain poisoned");
                let end = last.map_or(chain.sessions.len(), |id| {
                    chain.sessions.partition_point(|(other, _)| *other < id)
                });
                end.checked_sub(1).map(|index| {
                    let (id, session) = &chain.sessions[index];
                    (*id, session.upgrade())
                })
            };
            let Some((id, session)) = session else { break };
            last = Some(id);
            if let Some(session) = session {
                session.x_preupdate(&event);
            }
        }
    }
}

pub struct SessionCapture {
    shared: Arc<Capture>,
    id: u64,
}

impl Drop for SessionCapture {
    fn drop(&mut self) {
        let host = self.shared.host.as_ref();
        host.with_session_scope(&mut || host.session_hooks().remove(host, self.id));
    }
}

struct Capture {
    host: Arc<dyn SessionHost>,
    database: Vec<u8>,
    state: Mutex<CaptureState>,
}

#[derive(Default)]
struct CaptureState {
    tables: Vec<SessionTable>,
    enabled: i32,
    indirect: i32,
    auto_attach: bool,
    implicit_pk: bool,
    size_enabled: bool,
    max_size: i64,
    error: Option<DbError>,
    filter: Option<Arc<SessionTableFilter>>,
}

struct SessionTable {
    name: Arc<Vec<u8>>,
    metadata: Option<Arc<TableMetadata>>,
    buckets: Vec<Option<usize>>,
    changes: Vec<SessionChange>,
    entries: usize,
}

pub struct TableMetadata {
    pub columns: Vec<SessionColumn>,
    pub pk: Vec<u8>,
    pub total_columns: usize,
    pub rowid: bool,
    pub stat1: bool,
}

struct SessionChange {
    op: ChangeOp,
    indirect: bool,
    columns: usize,
    record: Arc<Vec<u8>>,
    max_size: usize,
    next: Option<usize>,
}

trait SessionHook {
    fn value(&self, new: bool, column: u16) -> DbResult<&Value>;
    fn new_rowid_value(&self) -> Option<&Value> {
        None
    }
    fn count(&self) -> usize;
    fn depth(&self) -> u32;
    fn blob_write(&self) -> bool;
}

impl SessionHook for PreUpdate<'_> {
    fn value(&self, new: bool, column: u16) -> DbResult<&Value> {
        if new {
            self.values.new_value(column)
        } else {
            self.values.old(column)
        }
    }

    fn count(&self) -> usize {
        usize::from(self.column_count)
    }

    fn depth(&self) -> u32 {
        self.trigger_depth
    }

    fn blob_write(&self) -> bool {
        self.blob_write_column.is_some()
    }
}

struct SessionDiffCtx<'a> {
    row: &'a [Value],
    rowid: bool,
    old_offset: usize,
}

impl SessionHook for SessionDiffCtx<'_> {
    fn value(&self, new: bool, column: u16) -> DbResult<&Value> {
        let offset = if new { 0 } else { self.old_offset };
        self.row
            .get(offset + usize::from(self.rowid) + usize::from(column))
            .ok_or_else(schema)
    }

    fn new_rowid_value(&self) -> Option<&Value> {
        self.row.first().filter(|_| self.rowid)
    }

    fn count(&self) -> usize {
        let columns = if self.old_offset == 0 {
            self.row.len()
        } else {
            self.old_offset
        };
        columns - usize::from(self.rowid)
    }

    fn depth(&self) -> u32 {
        0
    }

    fn blob_write(&self) -> bool {
        false
    }
}

struct SessionStat1Ctx<'a> {
    hook: &'a dyn SessionHook,
    empty_blob: Value,
}

impl SessionHook for SessionStat1Ctx<'_> {
    fn value(&self, new: bool, column: u16) -> DbResult<&Value> {
        let value = self.hook.value(new, column)?;
        Ok(if column == 1 && value.is_null() {
            &self.empty_blob
        } else {
            value
        })
    }

    fn count(&self) -> usize {
        self.hook.count()
    }

    fn depth(&self) -> u32 {
        self.hook.depth()
    }

    fn blob_write(&self) -> bool {
        self.hook.blob_write()
    }
}

fn name_bytes(bytes: &[u8]) -> &[u8] {
    bytes.split(|&byte| byte == 0).next().unwrap_or_default()
}

fn with_scope<T>(host: &dyn SessionHost, work: impl FnOnce() -> T) -> T {
    let mut work = Some(work);
    let mut result = None;
    host.with_session_scope(&mut || {
        result = Some(work.take().expect("session scope called twice")());
    });
    result.expect("session scope did not execute")
}

impl CaptureState {
    fn attached_index(&self, name: &[u8]) -> Option<usize> {
        self.tables
            .iter()
            .position(|table| table.name.eq_ignore_ascii_case(name))
    }

    fn attach(&mut self, name: &[u8]) -> DbResult<usize> {
        if let Some(index) = self.attached_index(name) {
            return Ok(index);
        }
        self.tables.try_reserve(1)?;
        let index = self.tables.len();
        self.tables.push(SessionTable {
            name: Arc::new(copy_bytes(name)?),
            metadata: None,
            buckets: Vec::new(),
            changes: Vec::new(),
            entries: 0,
        });
        Ok(index)
    }
}

impl Capture {
    fn state(&self) -> std::sync::MutexGuard<'_, CaptureState> {
        self.state.lock().expect("session state poisoned")
    }

    fn find_table(&self, name: &[u8], force_auto_attach: bool) -> DbResult<Option<usize>> {
        let filter = {
            let mut state = self.state();
            if let Some(index) = state.attached_index(name) {
                return Ok(Some(index));
            }
            if !force_auto_attach && !state.auto_attach {
                return Ok(None);
            }
            let Some(filter) = state.filter.clone() else {
                return state.attach(name).map(Some);
            };
            filter
        };
        if filter(name) {
            self.state().attach(name).map(Some)
        } else {
            Ok(None)
        }
    }

    fn fail(&self, error: DbError) {
        self.state().error.get_or_insert(error);
    }

    fn x_preupdate(&self, event: &PreUpdate<'_>) {
        if !self.database.eq_ignore_ascii_case(event.database) {
            return;
        }
        {
            let state = self.state();
            if state.enabled == 0 || state.error.is_some() {
                return;
            }
        }
        let result = (|| {
            if let Some(index) = self.find_table(event.table, false)? {
                let rowid = if event.op == ChangeOp::Insert {
                    event.new_rowid
                } else {
                    event.old_rowid
                };
                self.preupdate_one_change(index, event.op, rowid, event)?;
                if event.op == ChangeOp::Update {
                    self.preupdate_one_change(index, ChangeOp::Insert, event.new_rowid, event)?;
                }
            }
            Ok(())
        })();
        if let Err(error) = result {
            self.fail(error);
        }
    }

    fn init_table(&self, index: usize) -> DbResult<Option<Arc<TableMetadata>>> {
        let (name, rowid) = {
            let state = self.state();
            let table = &state.tables[index];
            if let Some(meta) = &table.metadata {
                return Ok(meta
                    .pk
                    .iter()
                    .any(|&key| key != 0)
                    .then(|| Arc::clone(meta)));
            }
            (Arc::clone(&table.name), state.implicit_pk)
        };
        let meta = Arc::new(session_table_info(
            self.host.as_ref(),
            &self.database,
            &name,
            rowid,
        )?);
        let mut state = self.state();
        if state.size_enabled {
            let columns = meta.pk.len();
            state.max_size += (2 + session_varint_len(columns) + columns + name.len()) as i64;
        }
        if !meta.pk.is_empty() {
            state.tables[index].metadata = Some(Arc::clone(&meta));
        }
        Ok(meta.pk.iter().any(|&key| key != 0).then_some(meta))
    }

    fn reinit_table(
        &self,
        index: usize,
        old: &TableMetadata,
        from_preupdate: bool,
    ) -> DbResult<Arc<TableMetadata>> {
        let (name, rowid) = {
            let state = self.state();
            (Arc::clone(&state.tables[index].name), state.implicit_pk)
        };
        let meta = Arc::new(session_table_info(
            self.host.as_ref(),
            &self.database,
            &name,
            rowid,
        )?);
        if meta.rowid != old.rowid || meta.pk.len() < old.pk.len() {
            return Err(schema());
        }
        {
            let mut state = self.state();
            if state.size_enabled {
                let header_len = |columns| columns + session_varint_len(columns);
                state.max_size += (header_len(meta.pk.len()) - header_len(old.pk.len())) as i64;
            }
            if !meta.pk.starts_with(&old.pk) || meta.pk[old.pk.len()..].iter().any(|&key| key != 0)
            {
                return Err(schema());
            }
            state.tables[index].metadata = Some(Arc::clone(&meta));
        }
        if from_preupdate || meta.pk.len() != old.pk.len() {
            self.update_changes(index, &meta)?;
        }
        Ok(meta)
    }

    fn update_changes(&self, index: usize, meta: &TableMetadata) -> DbResult<()> {
        let mut stmt = session_prepare_defaults(self.host.as_ref(), meta)?;
        let result = (|| {
            let Some(defaults) = stmt.step()? else {
                return Ok(());
            };
            if defaults.len() != meta.pk.len() {
                return Err(schema());
            }
            let mut state = self.state();
            let CaptureState {
                tables, max_size, ..
            } = &mut *state;
            for change in &mut tables[index].changes {
                if change.columns < defaults.len() {
                    *max_size += session_update_one_change(change, defaults)? as i64;
                }
            }
            Ok(())
        })();
        session_finalize_stmt(stmt, result)
    }

    fn preupdate_one_change(
        &self,
        index: usize,
        op: ChangeOp,
        rowid: Option<i64>,
        hook: &dyn SessionHook,
    ) -> DbResult<()> {
        if self.state().error.is_some() {
            return Ok(());
        }
        let Some(mut meta) = self.init_table(index)? else {
            return Ok(());
        };
        if meta.total_columns < hook.count() {
            meta = self.reinit_table(index, &meta, true)?;
        }
        if meta.total_columns != hook.count() {
            return Err(schema());
        }
        let stat1 = SessionStat1Ctx {
            hook,
            empty_blob: Value::Blob(Vec::new()),
        };
        let hook = if meta.stat1 { &stat1 } else { hook };
        let mut state = self.state();
        let CaptureState {
            tables,
            indirect,
            size_enabled,
            max_size,
            ..
        } = &mut *state;
        let table = &mut tables[index];
        table.grow_hash(&meta)?;
        let new = op == ChangeOp::Insert;
        let Some(hash) = session_preupdate_hash(&meta, rowid, hook, new)? else {
            return Ok(());
        };
        let bucket = hash as usize % table.buckets.len();
        let indirect = *indirect != 0 || hook.depth() != 0;
        let mut candidate = table.buckets[bucket];
        let index = loop {
            match candidate {
                Some(index) => {
                    let change = &table.changes[index];
                    if session_preupdate_equal(&meta, rowid, hook, new, &change.record)? {
                        table.changes[index].indirect &= indirect;
                        break index;
                    }
                    candidate = change.next;
                }
                None => {
                    // The key counts as an entry even if reading the old payload fails.
                    table.entries += 1;
                    let record = capture_record(&meta, rowid, hook, new)?;
                    table.changes.try_reserve(1)?;
                    let index = table.changes.len();
                    table.changes.push(SessionChange {
                        op,
                        indirect,
                        columns: meta.pk.len(),
                        record: Arc::new(record),
                        max_size: 0,
                        next: table.buckets[bucket],
                    });
                    table.buckets[bucket] = Some(index);
                    break index;
                }
            }
        };
        if *size_enabled {
            *max_size +=
                session_update_max_size(op, &meta, hook, &mut table.changes[index])? as i64;
        }
        Ok(())
    }
}

impl TableMetadata {
    fn column_keys(&self) -> impl Iterator<Item = (&SessionColumn, &u8)> {
        let start = usize::from(self.rowid);
        self.columns[start..].iter().zip(&self.pk[start..])
    }
}

fn stat1_columns(
    host: &dyn SessionHost,
    database: &[u8],
    table: &[u8],
) -> DbResult<Vec<SessionColumn>> {
    match host.table_exists(database, table) {
        Ok(true) => {}
        Ok(false) => return Ok(Vec::new()),
        Err(error) if error.code == ResultCode::ERROR => return Ok(Vec::new()),
        Err(error) => return Err(error),
    }
    let mut statement = host.prepare(STAT1_METADATA_SQL)?;
    let result = (|| {
        // sessionTableInfo runs the same statement once to size, then again to read columns.
        let mut count = 0;
        while statement.step()?.is_some() {
            count += 1;
        }
        statement.reset()?;
        let mut columns = Vec::new();
        columns.try_reserve_exact(count)?;
        while let Some(row) = statement.step()? {
            let [Value::Integer(index), Value::Text { bytes, encoding }, _, _, default, Value::Integer(key), Value::Integer(hidden)] =
                row
            else {
                return Err(schema());
            };
            let default_sql = match default {
                Value::Null => None,
                Value::Text { bytes, encoding } => {
                    Some(copy_bytes(&session_text_utf8(bytes, *encoding)?)?)
                }
                _ => return Err(schema()),
            };
            columns.push(SessionColumn {
                name: copy_bytes(&session_text_utf8(bytes, *encoding)?)?,
                default_sql,
                index: u16::try_from(*index).map_err(|_| schema())?,
                primary_key: u8::try_from(*key).map_err(|_| schema())?,
                hidden: *hidden != 0,
            });
        }
        statement.reset()?;
        Ok(columns)
    })();
    session_finalize_stmt(statement, result)
}

pub fn session_table_info(
    host: &dyn SessionHost,
    database: &[u8],
    table: &[u8],
    implicit_pk: bool,
) -> DbResult<TableMetadata> {
    let stat1 = table.eq_ignore_ascii_case(b"sqlite_stat1");
    let mut columns = if stat1 {
        stat1_columns(host, database, table)?
    } else {
        host.table_xinfo(database, table)?.unwrap_or_default()
    };
    let total_columns = columns.len();
    let has_pk = columns.iter().any(|col| col.primary_key != 0);
    columns.retain(|column| !column.hidden);
    let rowid = implicit_pk && !has_pk && !columns.is_empty();
    if rowid {
        columns.try_reserve(1)?;
        columns.insert(
            0,
            SessionColumn {
                name: copy_bytes(SESSIONS_ROWID)?,
                default_sql: None,
                index: 0,
                primary_key: 1,
                hidden: false,
            },
        );
    }
    let mut pk = Vec::new();
    pk.try_reserve_exact(columns.len())?;
    pk.extend(columns.iter().map(|column| column.primary_key));
    Ok(TableMetadata {
        columns,
        pk,
        total_columns,
        rowid,
        stat1,
    })
}

impl SessionTable {
    fn grow_hash(&mut self, meta: &TableMetadata) -> DbResult<()> {
        if !self.buckets.is_empty() && self.entries < self.buckets.len() / 2 {
            return Ok(());
        }
        let new_size = self
            .buckets
            .len()
            .max(128)
            .checked_mul(2)
            .ok_or_else(nomem)?;
        let mut new_buckets = Vec::new();
        if let Err(error) = new_buckets.try_reserve_exact(new_size) {
            return if self.buckets.is_empty() {
                Err(error.into())
            } else {
                Ok(())
            };
        }
        new_buckets.resize(new_size, None);
        for &head in &self.buckets {
            let mut next = head;
            while let Some(index) = next {
                let change = &mut self.changes[index];
                // SQLite rehashes the typed record even when preupdate lookup hashes a bare ROWID.
                let hash = session_change_hash(&meta.pk, false, &change.record)?;
                let bucket = hash as usize % new_size;
                next = change.next;
                change.next = new_buckets[bucket];
                new_buckets[bucket] = Some(index);
            }
        }
        self.buckets = new_buckets;
        Ok(())
    }

    fn memory_used(&self) -> usize {
        let table = self.name.capacity()
            + self.buckets.capacity() * size_of::<Option<usize>>()
            + self.changes.capacity() * size_of::<SessionChange>();
        let records = self
            .changes
            .iter()
            .map(|c| size_of::<Vec<u8>>() + c.record.capacity())
            .sum::<usize>();
        let metadata = self.metadata.as_ref().map_or(0, |meta| {
            size_of::<TableMetadata>()
                + meta.pk.capacity()
                + meta.columns.capacity() * size_of::<SessionColumn>()
                + meta
                    .columns
                    .iter()
                    .map(|column| {
                        column.name.capacity()
                            + column.default_sql.as_ref().map_or(0, Vec::capacity)
                    })
                    .sum::<usize>()
        });
        size_of::<Vec<u8>>() + table + records + metadata
    }
}

fn capture_rowid_hash(rowid: i64) -> u32 {
    hash_i64(0, rowid)
}

fn session_preupdate_hash(
    meta: &TableMetadata,
    rowid: Option<i64>,
    hook: &dyn SessionHook,
    new: bool,
) -> DbResult<Option<u32>> {
    if meta.rowid {
        return Ok(Some(capture_rowid_hash(rowid.ok_or_else(schema)?)));
    }
    let mut hash = 0;
    let mut null = false;
    for (column, &key) in meta.column_keys() {
        if key != 0 {
            let value = WireValue::from_sql(Some(hook.value(new, column.index)?))?;
            null |= value.tag() == NULL;
            hash = value.hash(hash)?;
        }
    }
    Ok((!null).then_some(hash))
}

fn session_preupdate_equal(
    meta: &TableMetadata,
    rowid: Option<i64>,
    hook: &dyn SessionHook,
    new: bool,
    mut record: &[u8],
) -> DbResult<bool> {
    if meta.rowid {
        return Ok(record.first() == Some(&INTEGER) && Some(field_i64(record)?) == rowid);
    }
    for (column, &key) in meta.column_keys() {
        let field = split_field(&mut record)?;
        if key != 0 && !WireValue::from_sql(Some(hook.value(new, column.index)?))?.matches(field)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn capture_record(
    metadata: &TableMetadata,
    rowid: Option<i64>,
    hook: &dyn SessionHook,
    new: bool,
) -> DbResult<Vec<u8>> {
    let value = |column: &SessionColumn, key| {
        let value = if !new || key != 0 {
            Some(hook.value(new, column.index)?)
        } else {
            None
        };
        WireValue::from_sql(value)
    };
    let mut size = if metadata.rowid { 9usize } else { 0 };
    for (column, &key) in metadata.column_keys() {
        size = size
            .checked_add(value(column, key)?.serialized_len()?)
            .ok_or_else(nomem)?;
    }
    if size > SESSION_MAX_BUFFER_SZ {
        return Err(nomem());
    }
    let mut record = SessionBuffer::default();
    record.0.try_reserve_exact(size)?;
    if metadata.rowid {
        WireValue::Integer(rowid.ok_or_else(schema)?).serialize(&mut record)?;
    }
    for (column, &key) in metadata.column_keys() {
        value(column, key)?.serialize(&mut record)?;
    }
    Ok(record.0)
}

fn session_update_one_change(change: &mut SessionChange, defaults: &[Value]) -> DbResult<usize> {
    let mut record = SessionBuffer(copy_bytes(&change.record)?);
    for value in &defaults[change.columns..] {
        record.append_value(Some(value))?;
    }
    let increment = record.0.len() - change.record.len();
    change.record = Arc::new(record.0);
    change.columns = defaults.len();
    change.max_size += increment;
    Ok(increment)
}

fn session_update_max_size(
    op: ChangeOp,
    meta: &TableMetadata,
    hook: &dyn SessionHook,
    change: &mut SessionChange,
) -> DbResult<usize> {
    let mut size = 2;
    let sized =
        |value| WireValue::from_sql(value).and_then(|value| Ok((value.serialized_len()?, value)));
    if change.op == ChangeOp::Insert {
        if meta.rowid {
            size += 9;
        }
        if op != ChangeOp::Delete {
            if meta.rowid {
                // Diff exposes the selected ROWID; the preupdate hook has no value at -1.
                size += sized(hook.new_rowid_value()).map_or(0, |(len, _)| len);
            }
            for (column, _) in meta.column_keys() {
                // For INSERT estimates an unavailable value is undefined. A failed
                // serialization adds no bytes to the estimate in either branch.
                size += sized(hook.value(true, column.index).ok()).map_or(0, |(len, _)| len);
            }
        }
    } else if op == ChangeOp::Delete {
        size += change.record.len() * if hook.blob_write() { 2 } else { 1 };
    } else {
        let mut record = change.record.as_slice();
        if meta.rowid {
            size += 10;
            split_field(&mut record)?;
        }
        for (column, &key) in meta.column_keys() {
            let field = split_field(&mut record)?;
            let value = hook.value(true, column.index).map_err(|_| nomem())?;
            let (matches, new_len) = match sized(Some(value)) {
                Ok((len, value)) => (value.matches(field)?, len),
                Err(_) => (false, 0),
            };
            if !matches {
                if key != 0 {
                    size = change.record.len() + 2;
                    break;
                }
                size += field.len() + new_len;
            } else {
                size += 1 + if key != 0 { field.len() } else { 1 };
            }
        }
    }
    let previous = change.max_size;
    change.max_size = previous.max(size);
    Ok(change.max_size - previous)
}

pub fn sqlite3session_create(
    host: &Arc<dyn SessionHost>,
    database: &[u8],
) -> DbResult<SessionCapture> {
    let capture = Arc::new(Capture {
        host: Arc::clone(host),
        database: copy_bytes(name_bytes(database))?,
        state: Mutex::new(CaptureState {
            enabled: 1,
            ..CaptureState::default()
        }),
    });
    let id = with_scope(host.as_ref(), || {
        host.session_hooks().register(host.as_ref(), &capture)
    })?;
    Ok(SessionCapture {
        shared: capture,
        id,
    })
}

pub fn sqlite3session_delete(session: SessionCapture) {
    drop(session);
}

pub fn sqlite3session_attach(session: &mut SessionCapture, table: Option<&[u8]>) -> DbResult<()> {
    with_scope(session.shared.host.as_ref(), || {
        let mut state = session.shared.state();
        if let Some(table) = table {
            state.attach(name_bytes(table))?;
        } else {
            state.auto_attach = true;
        }
        Ok(())
    })
}

pub fn sqlite3session_table_filter(
    session: &SessionCapture,
    filter: Option<Box<SessionTableFilter>>,
) {
    let filter = filter.map(Arc::from);
    let previous = with_scope(session.shared.host.as_ref(), || {
        let mut state = session.shared.state();
        state.auto_attach = true;
        std::mem::replace(&mut state.filter, filter)
    });
    drop(previous);
}

pub fn sqlite3session_enable(session: &mut SessionCapture, setting: i32) -> i32 {
    with_scope(session.shared.host.as_ref(), || {
        let mut state = session.shared.state();
        if setting >= 0 {
            state.enabled = setting;
        }
        state.enabled
    })
}

pub fn sqlite3session_indirect(session: &mut SessionCapture, setting: i32) -> i32 {
    with_scope(session.shared.host.as_ref(), || {
        let mut state = session.shared.state();
        if setting >= 0 {
            state.indirect = setting;
        }
        state.indirect
    })
}

pub fn sqlite3session_object_config(
    session: &mut SessionCapture,
    op: i32,
    setting: &mut i32,
) -> DbResult<()> {
    with_scope(session.shared.host.as_ref(), || {
        let mut state = session.shared.state();
        let attached = !state.tables.is_empty();
        let option = match op {
            SQLITE_SESSION_OBJCONFIG_SIZE => &mut state.size_enabled,
            SQLITE_SESSION_OBJCONFIG_ROWID => &mut state.implicit_pk,
            _ => return Err(misuse("invalid session object configuration")),
        };
        let wrong_time = attached && *setting >= 0;
        if *setting >= 0 && !wrong_time {
            *option = *setting != 0;
        }
        *setting = i32::from(*option);
        if wrong_time {
            Err(misuse(
                "session configuration must precede table attachment",
            ))
        } else {
            Ok(())
        }
    })
}

pub fn sqlite3session_isempty(session: &SessionCapture) -> bool {
    with_scope(session.shared.host.as_ref(), || {
        session
            .shared
            .state()
            .tables
            .iter()
            .all(|table| table.entries == 0)
    })
}

pub fn sqlite3session_memory_used(session: &SessionCapture) -> i64 {
    let state = session.shared.state();
    (state.tables.capacity() * size_of::<SessionTable>()
        + state
            .tables
            .iter()
            .map(SessionTable::memory_used)
            .sum::<usize>()) as i64
}

pub fn sqlite3session_changeset_size(session: &SessionCapture) -> i64 {
    session.shared.state().max_size
}

pub fn session_prepare_defaults<'a>(
    host: &'a dyn SessionHost,
    metadata: &TableMetadata,
) -> DbResult<Box<dyn SessionStatement + 'a>> {
    let mut sql = SessionBuffer::default();
    sql.append_str(b"SELECT ")?;
    for (index, column) in metadata.columns.iter().enumerate() {
        if index != 0 {
            sql.append_str(b", ")?;
        }
        sql.append_str(column.default_sql.as_deref().unwrap_or(b"NULL"))?;
    }
    host.prepare(&sql.0)
}

pub fn session_finalize_stmt<T>(
    statement: Box<dyn SessionStatement + '_>,
    result: DbResult<T>,
) -> DbResult<T> {
    let finalized = statement.finalize();
    result.and_then(|value| finalized.map(|()| value))
}

fn session_exec(host: &dyn SessionHost, sql: &[u8]) -> DbResult<()> {
    let mut statement = host.prepare(sql)?;
    let mut result = statement.step();
    while matches!(result, Ok(Some(_))) {
        result = statement.step();
    }
    let result = result.map(|_| ());
    session_finalize_stmt(statement, result)
}

fn qualified_table(
    sql: &mut SessionBuffer,
    database: &[u8],
    table: &[u8],
    quote: u8,
) -> DbResult<()> {
    sql.append_ident(database, quote)?;
    sql.append_byte(b'.')?;
    sql.append_ident(table, quote)
}

fn qualified_column(
    sql: &mut SessionBuffer,
    database: &[u8],
    table: &[u8],
    column: &[u8],
) -> DbResult<()> {
    qualified_table(sql, database, table, b'"')?;
    sql.append_byte(b'.')?;
    sql.append_ident(column, b'"')
}

pub fn session_select_stmt<'a>(
    host: &'a dyn SessionHost,
    database: &[u8],
    table: &[u8],
    metadata: &TableMetadata,
    ignore_noop: bool,
    exact: bool,
) -> DbResult<Box<dyn SessionStatement + 'a>> {
    let mut sql = SessionBuffer::default();
    let mut pk_fields = SessionBuffer::default();
    let mut pk_parameters = SessionBuffer::default();
    let mut exact_pk = SessionBuffer::default();
    let mut noop = SessionBuffer::default();
    sql.append_str(b"SELECT ")?;
    noop.append_str(b", 1")?;
    if table.eq_ignore_ascii_case(b"sqlite_stat1") {
        sql.append_str(b"tbl, ?2, stat")?;
        pk_fields.append_str(b"tbl, idx")?;
        pk_parameters.append_str(b"?1, (CASE WHEN ?2=X'' THEN NULL ELSE ?2 END)")?;
        noop.append_str(b" AND (?6 OR ?3 IS stat)")?;
    } else {
        for (index, column) in metadata.columns.iter().enumerate() {
            let param = index + 1;
            let name = &column.name;
            if index != 0 {
                sql.append_str(b", ")?;
            }
            sql.append_ident(name, b'"')?;
            if metadata.pk[index] != 0 {
                if !pk_fields.0.is_empty() {
                    pk_fields.append_str(b", ")?;
                    pk_parameters.append_str(b", ")?;
                }
                pk_fields.append_ident(name, b'"')?;
                pk_parameters.append_printf(format_args!("?{param}"))?;
                if exact {
                    exact_pk.append_str(b" AND typeof(")?;
                    exact_pk.append_ident(name, b'"')?;
                    exact_pk.append_printf(format_args!(")=typeof(?{param}) AND "))?;
                    exact_pk.append_ident(name, b'"')?;
                    exact_pk.append_printf(format_args!("=?{param} COLLATE BINARY"))?;
                }
            } else if ignore_noop {
                noop.append_printf(format_args!(
                    " AND (?{} OR ?{param} IS ",
                    param + metadata.pk.len()
                ))?;
                noop.append_ident(table, b'"')?;
                noop.append_byte(b'.')?;
                noop.append_ident(name, b'"')?;
                noop.append_byte(b')')?;
            }
        }
    }
    if ignore_noop {
        sql.append_blob(&noop.0)?;
    }
    sql.append_str(b" FROM ")?;
    qualified_table(&mut sql, database, table, b'\'')?;
    sql.append_str(b" WHERE (")?;
    sql.append_blob(&pk_fields.0)?;
    sql.append_str(b") IS (")?;
    sql.append_blob(&pk_parameters.0)?;
    sql.append_byte(b')')?;
    sql.append_blob(&exact_pk.0)?;
    host.prepare(&sql.0)
}

fn session_select_bind(
    statement: &mut dyn SessionStatement,
    pk: &[u8],
    mut record: &[u8],
) -> DbResult<()> {
    for (index, &key) in pk.iter().enumerate() {
        let field = split_field(&mut record)?;
        if key == 0 {
            continue;
        }
        let value = decode_field(field)?;
        let value = value
            .as_ref()
            .filter(|value| !value.is_null())
            .ok_or_else(corrupt)?;
        statement.bind(index + 1, value)?;
    }
    Ok(())
}

fn decode_field(field: &[u8]) -> DbResult<Option<Value>> {
    SessionInput::new(ChangesetSource::Buffer(field)).read_value()
}

fn session_append_delete(
    output: &mut SessionBuffer,
    patchset: bool,
    indirect: u8,
    pk: &[u8],
    mut record: &[u8],
) -> DbResult<()> {
    output.append_byte(DELETE)?;
    output.append_byte(indirect)?;
    if patchset {
        for &key in pk {
            let field = split_field(&mut record)?;
            if key != 0 {
                output.append_blob(field)?;
            }
        }
    } else {
        output.append_blob(record)?;
    }
    Ok(())
}

fn session_append_update(
    output: &mut SessionBuffer,
    patchset: bool,
    indirect: u8,
    pk: &[u8],
    mut old: &[u8],
    new: &[Value],
) -> DbResult<()> {
    let rewind = output.0.len();
    let mut encoded_new = SessionBuffer::default();
    let mut changed = false;
    output.append_byte(UPDATE)?;
    output.append_byte(indirect)?;
    for (&key, value) in pk.iter().zip(new) {
        let field = split_field(&mut old)?;
        let value = WireValue::from_sql(Some(value))?;
        let different = !value.matches(field)?;
        changed |= different;
        if !patchset {
            if different || key != 0 {
                output.append_blob(field)?;
            } else {
                output.append_byte(UNDEFINED)?;
            }
        }
        if different || (patchset && key != 0) {
            value.serialize(&mut encoded_new)?;
        } else {
            encoded_new.append_byte(UNDEFINED)?;
        }
    }
    if changed {
        output.append_blob(&encoded_new.0)?;
    } else {
        output.0.truncate(rewind);
    }
    Ok(())
}

impl Capture {
    fn generate(
        &self,
        patchset: bool,
        mut output: Option<&mut ChangesetOutput<'_>>,
    ) -> DbResult<Vec<u8>> {
        if let Some(error) = self.state().error.clone() {
            return Err(error);
        }
        with_scope(self.host.as_ref(), || {
            session_exec(self.host.as_ref(), b"SAVEPOINT changeset")?;
            let result = (|| {
                let mut buf = SessionBuffer::default();
                let mut index = 0;
                loop {
                    let tables = self.state().tables.len();
                    if index >= tables {
                        break;
                    }
                    self.generate_table(index, patchset, &mut buf, &mut output)?;
                    index += 1;
                }
                if let Some(write) = output {
                    if !buf.0.is_empty() {
                        write(&buf.0)?;
                    }
                    Ok(Vec::new())
                } else {
                    Ok(buf.0)
                }
            })();
            // SQLite releases this read scope even after an output error, without
            // replacing the generation result with the result of RELEASE.
            let _release = session_exec(self.host.as_ref(), b"RELEASE changeset");
            result
        })
    }

    fn generate_table(
        &self,
        index: usize,
        patchset: bool,
        buf: &mut SessionBuffer,
        output: &mut Option<&mut ChangesetOutput<'_>>,
    ) -> DbResult<()> {
        let (name, meta) = {
            let state = self.state();
            let table = &state.tables[index];
            if table.entries == 0 {
                return Ok(());
            }
            (
                Arc::clone(&table.name),
                Arc::clone(table.metadata.as_ref().ok_or_else(schema)?),
            )
        };
        let meta = self
            .reinit_table(index, &meta, false)
            .inspect_err(|error| self.fail(error.clone()))?;
        let rewind = buf.0.len();
        buf.append_table_header(patchset, &name, &meta.pk)?;
        let mut stmt = session_select_stmt(
            self.host.as_ref(),
            &self.database,
            &name,
            &meta,
            false,
            true,
        )?;
        let mut header_only = Some(buf.0.len());
        let result = (|| {
            let mut bucket = 0;
            let mut previous = None::<usize>;
            loop {
                let (change_index, operation, indirect, record) = {
                    let state = self.state();
                    let table = &state.tables[index];
                    // The callback can grow the current table and relink the previous entry.
                    let mut next = previous.and_then(|index| table.changes[index].next);
                    while next.is_none() && bucket < table.buckets.len() {
                        next = table.buckets[bucket];
                        bucket += 1;
                    }
                    let Some(change_index) = next else { break };
                    let change = &table.changes[change_index];
                    (
                        change_index,
                        change.op,
                        u8::from(change.indirect),
                        Arc::clone(&change.record),
                    )
                };
                session_select_bind(stmt.as_mut(), &meta.pk, &record)?;
                if let Some(row) = stmt.step()? {
                    if row.len() != meta.pk.len() {
                        return Err(schema());
                    }
                    if operation == ChangeOp::Insert {
                        buf.append_byte(INSERT)?;
                        buf.append_byte(indirect)?;
                        for value in row {
                            buf.append_value(Some(value))?;
                        }
                    } else {
                        session_append_update(buf, patchset, indirect, &meta.pk, &record, row)?;
                    }
                } else if operation != ChangeOp::Insert {
                    session_append_delete(buf, patchset, indirect, &meta.pk, &record)?;
                }
                stmt.reset()?;
                if let Some(write) = output.as_deref_mut() {
                    if header_only != Some(buf.0.len()) && buf.0.len() > stream_chunk_size(0) {
                        write(&buf.0)?;
                        header_only = None;
                        buf.0.clear();
                    }
                }
                previous = Some(change_index);
            }
            Ok(())
        })();
        session_finalize_stmt(stmt, result)?;
        if header_only == Some(buf.0.len()) {
            buf.0.truncate(rewind);
        }
        Ok(())
    }
}

pub fn sqlite3session_changeset(session: &mut SessionCapture) -> DbResult<Vec<u8>> {
    session.shared.generate(false, None)
}

pub fn sqlite3session_patchset(session: &mut SessionCapture) -> DbResult<Vec<u8>> {
    session.shared.generate(true, None)
}

pub fn sqlite3session_changeset_strm(
    session: &mut SessionCapture,
    output: &mut ChangesetOutput<'_>,
) -> DbResult<()> {
    session.shared.generate(false, Some(output)).map(|_| ())
}

pub fn sqlite3session_patchset_strm(
    session: &mut SessionCapture,
    output: &mut ChangesetOutput<'_>,
) -> DbResult<()> {
    session.shared.generate(true, Some(output)).map(|_| ())
}

fn session_expr_compare(
    table: &[u8],
    left: &[u8],
    right: &[u8],
    meta: &TableMetadata,
    primary_key: bool,
) -> DbResult<SessionBuffer> {
    let mut sql = SessionBuffer::default();
    for (column, &key) in meta.columns.iter().zip(&meta.pk) {
        if (key != 0) == primary_key {
            if !sql.0.is_empty() {
                sql.append_str(if primary_key { b" AND " } else { b" OR " })?;
            }
            qualified_column(&mut sql, left, table, &column.name)?;
            sql.append_str(if primary_key { b"=" } else { b" IS NOT " })?;
            qualified_column(&mut sql, right, table, &column.name)?;
        }
    }
    if sql.0.is_empty() {
        sql.append_byte(b'0')?;
    }
    Ok(sql)
}

fn session_all_cols(
    sql: &mut SessionBuffer,
    database: &[u8],
    table: &[u8],
    meta: &TableMetadata,
) -> DbResult<()> {
    for (index, column) in meta.columns.iter().enumerate() {
        if index != 0 {
            sql.append_str(b", ")?;
        }
        qualified_column(sql, database, table, &column.name)?;
    }
    Ok(())
}

fn session_select_find_new(
    left: &[u8],
    right: &[u8],
    table: &[u8],
    rowid: bool,
    compare: &[u8],
) -> DbResult<SessionBuffer> {
    let mut sql = SessionBuffer::default();
    sql.append_str(b"SELECT ")?;
    if rowid {
        sql.append_str(SESSIONS_ROWID)?;
        sql.append_str(b", ")?;
    }
    sql.append_str(b"* FROM ")?;
    qualified_table(&mut sql, left, table, b'"')?;
    sql.append_str(b" WHERE NOT EXISTS (  SELECT 1 FROM ")?;
    qualified_table(&mut sql, right, table, b'"')?;
    sql.append_str(b" WHERE ")?;
    sql.append_blob(compare)?;
    sql.append_byte(b')')?;
    Ok(sql)
}

fn diff_missing(database: &[u8], table: &[u8]) -> DbError {
    let mut message = Vec::new();
    let prefix = b"no such table: ";
    let capacity = (prefix.len() + 1)
        .checked_add(database.len())
        .and_then(|len| len.checked_add(table.len()));
    if !capacity.is_some_and(|len| message.try_reserve_exact(len).is_ok()) {
        return DbError::new(ResultCode::SCHEMA, "no such table");
    }
    message.extend_from_slice(prefix);
    message.extend_from_slice(database);
    message.push(b'.');
    message.extend_from_slice(table);
    DbError::from_bytes(ResultCode::SCHEMA, message)
}

impl Capture {
    fn diff_rows(
        &self,
        index: usize,
        op: ChangeOp,
        rowid: bool,
        old_offset: usize,
        sql: &[u8],
    ) -> DbResult<()> {
        let mut stmt = self.host.prepare(sql)?;
        let result = (|| {
            loop {
                let next = if rowid {
                    stmt.step_with_int64(0)?.map(|(row, id)| (row, Some(id)))
                } else {
                    stmt.step()?.map(|row| (row, None))
                };
                let Some((row, id)) = next else { break };
                let hook = SessionDiffCtx {
                    row,
                    rowid,
                    old_offset,
                };
                if let Err(error) = self.preupdate_one_change(index, op, id, &hook) {
                    // Like a preupdate callback, capture failures persist on the
                    // session; the diff itself reports the SQL statement result.
                    self.fail(error);
                }
            }
            Ok(())
        })();
        session_finalize_stmt(stmt, result)
    }

    fn diff(&self, from: &[u8], table: &[u8]) -> DbResult<()> {
        with_scope(self.host.as_ref(), || {
            if let Some(error) = self.state().error.clone() {
                return Err(error);
            }
            let Some(index) = self.find_table(table, true)? else {
                return Ok(());
            };
            let Some(to) = self
                .init_table(index)
                .inspect_err(|error| self.fail(error.clone()))?
            else {
                return Ok(());
            };
            let (name, implicit_pk) = {
                let state = self.state();
                (Arc::clone(&state.tables[index].name), state.implicit_pk)
            };
            let mut exists = SessionBuffer::default();
            exists.append_str(b"SELECT * FROM ")?;
            exists.append_ident(from, b'\'')?;
            exists.append_str(b".sqlite_schema")?;
            match self.host.prepare(&exists.0) {
                Ok(stmt) => stmt.finalize()?,
                Err(error) if error.code == ResultCode::ERROR => {
                    return Err(diff_missing(from, table))
                }
                Err(error) => return Err(error),
            }
            let other = session_table_info(self.host.as_ref(), from, table, implicit_pk)?;
            if other.columns.is_empty() {
                return Err(diff_missing(from, table));
            }
            if to.pk != other.pk
                || to
                    .columns
                    .iter()
                    .zip(&other.columns)
                    .any(|(left, right)| !left.name.eq_ignore_ascii_case(&right.name))
            {
                return Err(DbError::new(
                    ResultCode::SCHEMA,
                    "table schemas do not match",
                ));
            }
            let database = &self.database;
            let compare = session_expr_compare(&name, database, from, &to, true)?;
            for (op, left, right) in [
                (ChangeOp::Insert, database.as_slice(), from),
                (ChangeOp::Delete, from, database.as_slice()),
            ] {
                let sql = session_select_find_new(left, right, &name, to.rowid, &compare.0)?;
                self.diff_rows(index, op, to.rowid, 0, &sql.0)?;
            }
            let non_pk = session_expr_compare(&name, database, from, &to, false)?;
            let mut sql = SessionBuffer::default();
            sql.append_str(b"SELECT ")?;
            session_all_cols(&mut sql, database, &name, &to)?;
            sql.append_byte(b',')?;
            session_all_cols(&mut sql, from, &name, &to)?;
            sql.append_str(b" FROM ")?;
            qualified_table(&mut sql, database, &name, b'"')?;
            sql.append_str(b", ")?;
            qualified_table(&mut sql, from, &name, b'"')?;
            sql.append_str(b" WHERE ")?;
            sql.append_blob(&compare.0)?;
            sql.append_str(b" AND (")?;
            sql.append_blob(&non_pk.0)?;
            sql.append_byte(b')')?;
            self.diff_rows(index, ChangeOp::Update, to.rowid, to.columns.len(), &sql.0)
        })
    }
}

pub fn sqlite3session_diff(
    session: &SessionCapture,
    from_database: &[u8],
    table: &[u8],
) -> DbResult<()> {
    session
        .shared
        .diff(name_bytes(from_database), name_bytes(table))
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::PreUpdateValues;
    use std::collections::VecDeque;

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    #[test]
    fn decoded_payload_applies_length_limit_after_copy() {
        for tag in [TEXT, BLOB] {
            let wire = [tag, 3, b'a', b'b', b'c', NULL];
            let input = || SessionInput::new(ChangesetSource::Buffer(&wire));
            let expected = if tag == TEXT {
                text(b"abc")
            } else {
                Value::Blob(b"abc".to_vec())
            };
            assert_eq!(input().read_value_with_limits(3, 4), Ok(Some(expected)));
            let mut reader = input();
            assert_eq!(reader.read_value_with_limits(2, 4), Ok(Some(Value::Null)));
            assert_eq!(reader.remaining(), &[NULL]);
            let mut reader = input();
            assert_eq!(
                reader.read_value_with_limits(2, 3).unwrap_err().code,
                ResultCode::NOMEM
            );
            assert_eq!(reader.remaining(), &[NULL]);
            assert_eq!(input().buffer_record(1), Ok(5));
        }
    }

    #[test]
    fn wire_values_preserve_types_bytes_and_varint_boundaries() {
        let mut wire = SessionBuffer::default();
        for value in [
            None,
            Some(Value::Null),
            Some(Value::Integer(i64::MIN)),
            Some(Value::Real(-0.0)),
            Some(text(&[0, 0xff])),
            Some(Value::Text {
                bytes: vec![0xac, 0x20],
                encoding: Encoding::Utf16Le,
            }),
            Some(Value::BlobWithZeros {
                prefix: vec![42],
                tail: 127,
            }),
        ] {
            wire.append_value(value.as_ref()).unwrap();
        }
        let prefix = b"\0\x05\x01\x80\0\0\0\0\0\0\0\x02\x80\0\0\0\0\0\0\0\x03\x02\0\xff\x03\x03\xe2\x82\xac\x04\x81\0*";
        assert_eq!(&wire.0[..prefix.len()], prefix);
        assert_eq!(&wire.0[prefix.len()..], &[0; 127]);
        let mut input = SessionInput::new(ChangesetSource::Buffer(&wire.0));
        assert_eq!(input.buffer_record(7), Ok(wire.0.len()));
        let values = input.read_record(7, None).unwrap();
        assert_eq!(
            values[..3],
            [None, Some(Value::Null), Some(Value::Integer(i64::MIN))]
        );
        assert!(matches!(values[3], Some(Value::Real(real)) if real.is_sign_negative()));
        assert_eq!(values[4], Some(text(&[0, 0xff])));
        assert_eq!(values[5], Some(text(&[0xe2, 0x82, 0xac])));
        assert!(
            matches!(&values[6], Some(Value::Blob(bytes)) if bytes.len() == 128 && bytes[0] == 42)
        );
        assert_eq!(session_varint_get(&[0xff; 9]), Ok((0x7fff_ffff, 9)));
        drop(input);
        assert_eq!(
            wire.grow(SESSION_MAX_BUFFER_SZ).unwrap_err().code,
            ResultCode::NOMEM
        );
    }

    #[test]
    fn stream_is_lazy_and_retains_header_read_errors() {
        let mut bytes = b"T\x03\x02\0\x01larger\0\x01\0\0\0\0\0\0\0\x07\x05\x04\0".as_slice();
        let mut iter = sqlite3changeset_start_v2_strm(
            Box::new(|out| {
                let n = bytes.len().min(out.len()).min(2);
                out[..n].copy_from_slice(&bytes[..n]);
                bytes = &bytes[n..];
                Ok(n)
            }),
            ChangesetStartFlags(0x4002),
        )
        .unwrap();
        assert!(iter.invert);
        assert!(iter.input.data().is_empty());
        iter.input.input_buffer(1).unwrap();
        iter.input.next += 1;
        iter.read_table_header().unwrap();
        assert!(iter.operation().is_none());
        assert!(iter.old_values().is_none());
        iter.operation = Some(ChangeOp::Insert);
        iter.new = iter.input.read_record(3, None).unwrap();
        assert_eq!(
            iter.operation(),
            Some(ChangesetOp {
                table: b"larger",
                columns: 3,
                operation: ChangeOp::Insert,
                indirect: ChangesetIndirect(0),
            })
        );
        assert_eq!(iter.primary_key(), Some([2, 0, 1].as_slice()));
        assert!(iter.old_values().is_none());
        assert_eq!(
            iter.new_values().unwrap(),
            &[
                Some(Value::Integer(7)),
                Some(Value::Null),
                Some(Value::Blob(vec![]))
            ]
        );
        assert_eq!(
            ChangesetTable::decode(b"\x03\x02\0\x01larger\0").unwrap(),
            *iter.table.as_ref().unwrap()
        );

        for data in [
            b"\0x\0".as_slice(),
            b"\x84\x80\x01",
            b"\x01\x01unterminated",
        ] {
            let mut iter = sqlite3changeset_start(data).unwrap();
            assert_eq!(
                iter.read_table_header().unwrap_err().code,
                ResultCode::CORRUPT
            );
            assert_eq!(iter.error.unwrap().code, ResultCode::CORRUPT);
        }
        let failure = DbError::new(ResultCode(10 | (27 << 8)), "read failed");
        let mut iter = sqlite3changeset_start_strm(Box::new(|_| Err(failure.clone()))).unwrap();
        assert_eq!(iter.read_table_header(), Err(failure.clone()));
        assert_eq!(iter.error, Some(failure.clone()));

        let mut input = SessionInput::new(ChangesetSource::Buffer(b"\x04\x80"));
        assert_eq!(
            input.read_record(1, None).unwrap_err().code,
            ResultCode::CORRUPT
        );
        let mut input = SessionInput::new(ChangesetSource::Buffer(b"\x06"));
        assert_eq!(
            input.buffer_record(1).unwrap_err().code,
            ResultCode::CORRUPT
        );
        assert_eq!(input.read_record(1, None).unwrap(), [Some(Value::Null)]);
    }

    #[test]
    fn compact_keys_and_update_merges_match_wire_semantics() {
        let left = b"\x03\x01x\x01\0\0\0\0\0\0\0\x07\x04\0";
        let right = b"\x01\0\0\0\0\0\0\0\x07\x04\0";
        let pk = [0, 2, 1];
        assert_eq!(
            session_change_hash(&pk, false, left),
            session_change_hash(&pk, true, right)
        );
        assert!(session_change_equal(&pk, false, left, true, right).unwrap());
        assert!(
            !session_change_equal(&pk, false, left, true, b"\x01\0\0\0\0\0\0\0\x07\x03\0").unwrap()
        );

        let mut output = SessionBuffer(vec![99]);
        let first_old = b"\x01\0\0\0\0\0\0\0\x07\x03\x01a";
        let first_new = b"\0\x03\x01b";
        assert!(!session_merge_update(
            &mut output,
            &[1, 0],
            false,
            (first_old, None),
            (first_new, Some(b"\0\x03\x01a"))
        )
        .unwrap());
        assert_eq!(output.0, [99]);
        assert!(session_merge_update(
            &mut output,
            &[1, 0],
            false,
            (first_old, None),
            (first_new, Some(b"\0\x05"))
        )
        .unwrap());
        assert_eq!(&output.0[1..], b"\x01\0\0\0\0\0\0\0\x07\x03\x01a\0\x05");
        let mut record = SessionBuffer::default();
        session_merge_record(&mut record, 2, b"\x05\x04\0", b"\0\x05").unwrap();
        assert_eq!(record.0, [NULL, NULL]);
    }

    struct Rows<'a> {
        old: &'a [Value],
        new: &'a [Value],
    }

    impl PreUpdateValues for Rows<'_> {
        fn old(&self, index: u16) -> DbResult<&Value> {
            self.old.get(usize::from(index)).ok_or_else(schema)
        }

        fn new_value(&self, index: u16) -> DbResult<&Value> {
            self.new.get(usize::from(index)).ok_or_else(schema)
        }
    }

    struct Plan {
        sql: &'static [u8],
        bindings: Vec<(usize, Value)>,
        rows: Vec<Vec<Value>>,
        lookup_by_rowid: bool,
        prepare_error: Option<DbError>,
    }

    struct TestStatement {
        plan: Plan,
        bound: usize,
        row: usize,
        encoding: Encoding,
    }

    impl SessionStatement for TestStatement {
        fn bind(&mut self, parameter: usize, value: &Value) -> DbResult<()> {
            if self.plan.lookup_by_rowid {
                assert_eq!(parameter, 1);
                self.row = self
                    .plan
                    .rows
                    .iter()
                    .position(|row| row.first() == Some(value))
                    .unwrap_or(self.plan.rows.len());
                return Ok(());
            }
            let (index, expected) = &self.plan.bindings[self.bound];
            assert_eq!((parameter, value), (*index, expected));
            self.bound += 1;
            Ok(())
        }

        fn step(&mut self) -> DbResult<Option<&[Value]>> {
            let row = self.plan.rows.get(self.row);
            self.row += 1;
            Ok(row.map(Vec::as_slice))
        }

        fn step_with_int64(&mut self, column: usize) -> DbResult<Option<(&[Value], i64)>> {
            let encoding = self.encoding;
            self.step()?
                .map(|row| {
                    let value = row.get(column).ok_or_else(schema)?;
                    let mut cell = Mem::from_value(value.clone(), ValueSettings::default());
                    if matches!(
                        value,
                        Value::Blob(_) | Value::BlobWithZeros { .. } | Value::ZeroBlob(_)
                    ) {
                        cell.change_encoding(encoding)?;
                    }
                    Ok((row, cell.int_value()))
                })
                .transpose()
        }

        fn reset(&mut self) -> DbResult<()> {
            if self.plan.sql == STAT1_METADATA_SQL {
                self.row = 0;
            }
            Ok(())
        }

        fn finalize(self: Box<Self>) -> DbResult<()> {
            assert_eq!(self.bound, self.plan.bindings.len());
            Ok(())
        }
    }

    #[derive(Default)]
    struct TestHost {
        hooks: Arc<SessionHooks>,
        slot: Mutex<Option<PreUpdateHook>>,
        sql: Mutex<VecDeque<Plan>>,
        main: Mutex<Vec<SessionColumn>>,
        xinfo_error: Mutex<Option<DbError>>,
        encoding: Encoding,
    }

    impl TestHost {
        fn plan_stat1(&self) {
            let rows = [b"tbl".as_slice(), b"idx", b"stat"]
                .into_iter()
                .zip([1, 2, 0])
                .enumerate()
                .map(|(index, (name, key))| {
                    vec![
                        Value::Integer(index as i64),
                        text(name),
                        text(b""),
                        Value::Integer(0),
                        text(b""),
                        Value::Integer(key),
                        Value::Integer(0),
                    ]
                })
                .collect();
            self.plan(STAT1_METADATA_SQL, vec![], rows);
        }

        fn plan(&self, sql: &'static [u8], bindings: Vec<(usize, Value)>, rows: Vec<Vec<Value>>) {
            self.sql.lock().unwrap().push_back(Plan {
                sql,
                bindings,
                rows,
                lookup_by_rowid: false,
                prepare_error: None,
            });
        }

        fn plan_lookup(&self, sql: &'static [u8], rows: Vec<Vec<Value>>) {
            self.sql.lock().unwrap().push_back(Plan {
                sql,
                bindings: Vec::new(),
                rows,
                lookup_by_rowid: true,
                prepare_error: None,
            });
        }

        fn deny_prepare(&self, sql: &'static [u8], error: DbError) {
            self.sql.lock().unwrap().push_back(Plan {
                sql,
                bindings: Vec::new(),
                rows: Vec::new(),
                lookup_by_rowid: false,
                prepare_error: Some(error),
            });
        }

        fn emit(&self, op: ChangeOp, table: &[u8], old: &[Value], new: &[Value], depth: u32) {
            self.emit_event(PreUpdate {
                op,
                database: b"main",
                table,
                old_rowid: Some(42),
                new_rowid: Some(42),
                column_count: old.len().max(new.len()).try_into().unwrap(),
                trigger_depth: depth,
                blob_write_column: None,
                values: &Rows { old, new },
            });
        }

        fn emit_event(&self, event: PreUpdate<'_>) {
            let slot = self.slot.lock().unwrap().clone();
            if let Some(hook) = slot {
                hook(event);
            }
        }
    }

    fn column(index: u16, name: &[u8], primary_key: u8) -> SessionColumn {
        SessionColumn {
            name: name.to_vec(),
            index,
            primary_key,
            default_sql: None,
            hidden: false,
        }
    }

    impl SessionHost for TestHost {
        fn with_session_scope(&self, work: &mut dyn FnMut()) {
            work();
        }

        fn session_hooks(&self) -> &Arc<SessionHooks> {
            &self.hooks
        }

        fn set_preupdate_hook(&self, hook: Option<PreUpdateHook>) {
            *self.slot.lock().unwrap() = hook;
        }

        fn table_xinfo(
            &self,
            database: &[u8],
            name: &[u8],
        ) -> DbResult<Option<Vec<SessionColumn>>> {
            if let Some(error) = &*self.xinfo_error.lock().unwrap() {
                return Err(error.clone());
            }
            if ![b"main".as_slice(), b"aux"].contains(&database)
                || ![b"t".as_slice(), b"u"]
                    .iter()
                    .any(|known| name.eq_ignore_ascii_case(known))
            {
                return Ok(None);
            }
            Ok(Some(
                self.main
                    .lock()
                    .unwrap()
                    .iter()
                    .map(|col| SessionColumn {
                        name: col.name.clone(),
                        default_sql: col.default_sql.clone(),
                        index: col.index,
                        primary_key: col.primary_key,
                        hidden: col.hidden,
                    })
                    .collect(),
            ))
        }

        fn table_exists(&self, database: &[u8], table: &[u8]) -> DbResult<bool> {
            Ok([b"main".as_slice(), b"aux"].contains(&database)
                && table.eq_ignore_ascii_case(b"sqlite_stat1"))
        }

        fn prepare(&self, sql: &[u8]) -> DbResult<Box<dyn SessionStatement + '_>> {
            let expected = self.sql.lock().unwrap().pop_front().expect("unplanned SQL");
            assert_eq!(sql, expected.sql, "{}", String::from_utf8_lossy(sql));
            if let Some(error) = expected.prepare_error {
                return Err(error);
            }
            Ok(Box::new(TestStatement {
                plan: expected,
                bound: 0,
                row: 0,
                encoding: self.encoding,
            }))
        }
    }

    const SELECT_T: &[u8] = b"SELECT \"id\", \"v\" FROM 'main'.'t' WHERE (\"id\") IS (?1) AND typeof(\"id\")=typeof(?1) AND \"id\"=?1 COLLATE BINARY";
    const SELECT_U: &[u8] = b"SELECT \"id\", \"v\" FROM 'main'.'u' WHERE (\"id\") IS (?1) AND typeof(\"id\")=typeof(?1) AND \"id\"=?1 COLLATE BINARY";
    const SELECT_T_ROWID: &[u8] = b"SELECT \"_rowid_\", \"v\" FROM 'main'.'t' WHERE (\"_rowid_\") IS (?1) AND typeof(\"_rowid_\")=typeof(?1) AND \"_rowid_\"=?1 COLLATE BINARY";

    fn test_host() -> (Arc<TestHost>, Arc<dyn SessionHost>) {
        let mock = Arc::new(TestHost::default());
        *mock.main.lock().unwrap() = vec![column(0, b"id", 1), column(1, b"v", 0)];
        let host: Arc<dyn SessionHost> = mock.clone();
        (mock, host)
    }

    fn generation(mock: &TestHost, sql: &'static [u8], key: i64, row: Vec<Value>) {
        mock.plan(b"SAVEPOINT changeset", vec![], vec![]);
        mock.plan(sql, vec![(1, Value::Integer(key))], vec![row]);
        mock.plan(b"RELEASE changeset", vec![], vec![]);
    }

    #[test]
    fn capture_keeps_first_old_values_and_clears_indirect_for_direct_change() {
        let (mock, host) = test_host();
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        assert_eq!(sqlite3session_memory_used(&session), 0);
        let mut size = 7;
        sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_SIZE, &mut size)
            .unwrap();
        assert_eq!(size, 1);
        sqlite3session_attach(&mut session, Some(b"t")).unwrap();
        sqlite3session_attach(&mut session, Some(b"T")).unwrap();
        size = 0;
        assert_eq!(
            sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_SIZE, &mut size)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(size, 1);
        assert_eq!(sqlite3session_enable(&mut session, 0), 0);
        let a = [Value::Integer(1), text(b"a")];
        let b = [Value::Integer(1), text(b"b")];
        mock.emit(ChangeOp::Update, b"t", &a, &b, 0);
        assert!(sqlite3session_isempty(&session));
        assert_eq!(sqlite3session_enable(&mut session, 9), 9);
        assert_eq!(sqlite3session_enable(&mut session, -1), 9);
        mock.emit(
            ChangeOp::Insert,
            b"t",
            &[],
            &[Value::Null, text(b"ignored")],
            0,
        );
        assert!(sqlite3session_isempty(&session));
        mock.emit(ChangeOp::Update, b"T", &a, &b, 1);
        assert_eq!(sqlite3session_indirect(&mut session, 0), 0);
        mock.emit(ChangeOp::Update, b"t", &b, &b, 0);
        assert!(!sqlite3session_isempty(&session));
        assert!(sqlite3session_memory_used(&session) > 0);

        generation(&mock, SELECT_T, 1, b.to_vec());
        let expected = b"T\x02\x01\0t\0\x17\0\x01\0\0\0\0\0\0\0\x01\x03\x01a\0\x03\x01b";
        assert_eq!(sqlite3session_changeset(&mut session).unwrap(), expected);
        assert_eq!(
            sqlite3session_changeset_size(&session),
            expected.len() as i64
        );
        generation(&mock, SELECT_T, 1, b.to_vec());
        assert_eq!(
            sqlite3session_patchset(&mut session).unwrap(),
            b"P\x02\x01\0t\0\x17\0\x01\0\0\0\0\0\0\0\x01\x03\x01b"
        );
        generation(&mock, SELECT_T, 1, a.to_vec());
        assert!(sqlite3session_changeset(&mut session).unwrap().is_empty());
        assert!(!sqlite3session_isempty(&session));
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    #[test]
    fn active_session_chain_unlinks_middle_and_restores_empty_slot() {
        let (mock, host) = test_host();
        let calls = Arc::new(Mutex::new(Vec::new()));
        let make_session = |id| {
            let calls = Arc::clone(&calls);
            let session = sqlite3session_create(&host, b"main").unwrap();
            sqlite3session_table_filter(
                &session,
                Some(Box::new(move |_| {
                    calls.lock().unwrap().push(id);
                    false
                })),
            );
            session
        };
        let first = make_session(1);
        let second = make_session(2);
        let third = make_session(3);
        sqlite3session_delete(second);
        mock.emit(
            ChangeOp::Insert,
            b"t",
            &[],
            &[Value::Integer(1), Value::Null],
            0,
        );
        assert_eq!(*calls.lock().unwrap(), [3, 1]);
        sqlite3session_delete(third);
        mock.emit(
            ChangeOp::Insert,
            b"t",
            &[],
            &[Value::Integer(1), Value::Null],
            0,
        );
        assert_eq!(*calls.lock().unwrap(), [3, 1, 1]);
        sqlite3session_delete(first);
        assert!(mock.slot.lock().unwrap().is_none());
    }

    #[test]
    fn filter_can_replace_or_clear_its_own_registration() {
        for replace in [false, true] {
            let (mock, host) = test_host();
            let session = Arc::new(sqlite3session_create(&host, b"main").unwrap());
            let handle = Arc::downgrade(&session);
            let calls = Arc::new(AtomicUsize::new(0));
            let replacement_calls = Arc::clone(&calls);
            sqlite3session_table_filter(
                &session,
                Some(Box::new(move |name| {
                    assert_eq!(name, b"t");
                    let replacement = replace.then(|| -> Box<SessionTableFilter> {
                        let calls = Arc::clone(&replacement_calls);
                        Box::new(move |name: &[u8]| {
                            assert_eq!(name, b"u");
                            calls.fetch_add(1, Ordering::Relaxed);
                            true
                        })
                    });
                    sqlite3session_table_filter(&handle.upgrade().unwrap(), replacement);
                    false
                })),
            );
            let row = [Value::Integer(1), Value::Null];
            mock.emit(ChangeOp::Insert, b"t", &[], &row, 0);
            assert!(sqlite3session_isempty(&session));
            mock.emit(ChangeOp::Insert, b"u", &[], &row, 0);
            assert!(!sqlite3session_isempty(&session));
            assert_eq!(calls.load(Ordering::Relaxed), usize::from(replace));
        }
    }

    #[test]
    fn filter_can_diff_another_unattached_table_and_reject_the_outer_table() {
        let (mock, host) = test_host();
        let session = Arc::new(sqlite3session_create(&host, b"main").unwrap());
        let handle = Arc::downgrade(&session);
        let calls = Arc::new(Mutex::new(Vec::new()));
        sqlite3session_table_filter(
            &session,
            Some(Box::new({
                let calls = Arc::clone(&calls);
                move |table| {
                    calls.lock().unwrap().push(table.to_vec());
                    match table {
                        b"t" => {
                            sqlite3session_diff(&handle.upgrade().unwrap(), b"aux", b"u").unwrap();
                            false
                        }
                        b"u" => true,
                        _ => panic!("unexpected filter table"),
                    }
                }
            })),
        );
        let row = vec![Value::Integer(2), Value::Null];
        mock.plan(b"SELECT * FROM 'aux'.sqlite_schema", vec![], vec![]);
        mock.plan(b"SELECT * FROM \"main\".\"u\" WHERE NOT EXISTS (  SELECT 1 FROM \"aux\".\"u\" WHERE \"main\".\"u\".\"id\"=\"aux\".\"u\".\"id\")",
            vec![], vec![row.clone()]);
        mock.plan(b"SELECT * FROM \"aux\".\"u\" WHERE NOT EXISTS (  SELECT 1 FROM \"main\".\"u\" WHERE \"main\".\"u\".\"id\"=\"aux\".\"u\".\"id\")",
            vec![], vec![]);
        mock.plan(b"SELECT \"main\".\"u\".\"id\", \"main\".\"u\".\"v\",\"aux\".\"u\".\"id\", \"aux\".\"u\".\"v\" FROM \"main\".\"u\", \"aux\".\"u\" WHERE \"main\".\"u\".\"id\"=\"aux\".\"u\".\"id\" AND (\"main\".\"u\".\"v\" IS NOT \"aux\".\"u\".\"v\")",
            vec![], vec![]);
        let slot = mock.slot.lock().unwrap().clone().unwrap();
        mock.emit(
            ChangeOp::Insert,
            b"t",
            &[],
            &[Value::Integer(1), Value::Null],
            0,
        );
        assert_eq!(*calls.lock().unwrap(), [b"t".to_vec(), b"u".to_vec()]);
        assert!(Arc::ptr_eq(
            &slot,
            mock.slot.lock().unwrap().as_ref().unwrap()
        ));
        generation(&mock, SELECT_U, 2, row);
        let mut session = Arc::into_inner(session).unwrap();
        assert_eq!(
            sqlite3session_changeset(&mut session).unwrap(),
            b"T\x02\x01\0u\0\x12\0\x01\0\0\0\0\0\0\0\x02\x05"
        );
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    #[test]
    fn hidden_preupdate_column_growth_runs_default_select_and_retains_denial() {
        let (mock, host) = test_host();
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_attach(&mut session, None).unwrap();
        let row = [Value::Integer(1), Value::Null];
        mock.emit(ChangeOp::Insert, b"t", &[], &row, 0);
        mock.main.lock().unwrap().push(SessionColumn {
            hidden: true,
            ..column(2, b"generated", 0)
        });
        let denied = DbError::new(ResultCode::AUTH, "not authorized");
        mock.deny_prepare(b"SELECT NULL, NULL", denied.clone());
        mock.emit(
            ChangeOp::Insert,
            b"t",
            &[],
            &[Value::Integer(2), Value::Null, Value::Null],
            0,
        );
        assert!(mock.sql.lock().unwrap().is_empty());
        assert_eq!(sqlite3session_changeset(&mut session), Err(denied));
    }

    #[test]
    fn failed_old_value_read_counts_entry_only_after_key_lookup() {
        struct FailedOld {
            key: Value,
            fail_key: bool,
            error: DbError,
        }

        impl PreUpdateValues for FailedOld {
            fn old(&self, column: u16) -> DbResult<&Value> {
                if column == 0 && !self.fail_key {
                    Ok(&self.key)
                } else {
                    Err(self.error.clone())
                }
            }

            fn new_value(&self, _: u16) -> DbResult<&Value> {
                panic!("DELETE has no new values");
            }
        }

        for fail_key in [false, true] {
            let (mock, host) = test_host();
            let mut session = sqlite3session_create(&host, b"main").unwrap();
            sqlite3session_attach(&mut session, Some(b"t")).unwrap();
            let error = DbError::new(ResultCode(10 | (27 << 8)), "read failed");
            mock.emit_event(PreUpdate {
                op: ChangeOp::Delete,
                database: b"main",
                table: b"t",
                old_rowid: Some(1),
                new_rowid: None,
                column_count: 2,
                trigger_depth: 0,
                blob_write_column: None,
                values: &FailedOld {
                    key: Value::Integer(1),
                    fail_key,
                    error: error.clone(),
                },
            });
            assert_eq!(sqlite3session_isempty(&session), fail_key);
            assert_eq!(sqlite3session_changeset(&mut session), Err(error));
        }
    }

    #[test]
    fn refresh_extends_old_records_with_defaults_and_schema_errors_stick() {
        let (mock, host) = test_host();
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_SIZE, &mut 1).unwrap();
        sqlite3session_attach(&mut session, None).unwrap();
        mock.emit(
            ChangeOp::Update,
            b"t",
            &[Value::Integer(1), text(b"a")],
            &[Value::Integer(1), text(b"b")],
            0,
        );
        mock.main.lock().unwrap().push(SessionColumn {
            default_sql: Some(b"9".to_vec()),
            ..column(2, b"w", 0)
        });
        mock.plan(b"SAVEPOINT changeset", vec![], vec![]);
        mock.plan(
            b"SELECT NULL, NULL, 9",
            vec![],
            vec![vec![Value::Null, Value::Null, Value::Integer(9)]],
        );
        mock.plan(b"SELECT \"id\", \"v\", \"w\" FROM 'main'.'t' WHERE (\"id\") IS (?1) AND typeof(\"id\")=typeof(?1) AND \"id\"=?1 COLLATE BINARY",
            vec![(1, Value::Integer(1))], vec![vec![Value::Integer(1), text(b"b"), Value::Integer(9)]]);
        mock.plan(b"RELEASE changeset", vec![], vec![]);
        assert_eq!(
            sqlite3session_changeset(&mut session).unwrap(),
            b"T\x03\x01\0\0t\0\x17\0\x01\0\0\0\0\0\0\0\x01\x03\x01a\0\0\x03\x01b\0"
        );
        let size = sqlite3session_changeset_size(&session);
        {
            let mut columns = mock.main.lock().unwrap();
            columns[0].primary_key = 2;
            columns.push(column(3, b"new_key", 1));
        }
        mock.plan(b"SAVEPOINT changeset", vec![], vec![]);
        mock.plan(b"RELEASE changeset", vec![], vec![]);
        let error = sqlite3session_changeset(&mut session).unwrap_err();
        assert_eq!(error.code, ResultCode::SCHEMA);
        assert_eq!(sqlite3session_changeset(&mut session), Err(error));
        assert_eq!(sqlite3session_changeset_size(&session), size + 1);
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    #[test]
    fn compact_delete_uses_implicit_rowid_and_skips_hidden_columns() {
        let (mock, host) = test_host();
        *mock.main.lock().unwrap() = vec![
            column(0, b"id", 0),
            SessionColumn {
                hidden: true,
                ..column(1, b"hidden", 0)
            },
            column(2, b"v", 0),
        ];
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_ROWID, &mut 1).unwrap();
        sqlite3session_attach(&mut session, Some(b"t")).unwrap();
        mock.emit(
            ChangeOp::Delete,
            b"t",
            &[Value::Integer(10), text(b"hidden"), text(b"old")],
            &[],
            0,
        );
        mock.plan(b"SAVEPOINT changeset", vec![], vec![]);
        mock.plan(b"SELECT \"_rowid_\", \"id\", \"v\" FROM 'main'.'t' WHERE (\"_rowid_\") IS (?1) AND typeof(\"_rowid_\")=typeof(?1) AND \"_rowid_\"=?1 COLLATE BINARY",
            vec![(1, Value::Integer(42))], vec![]);
        mock.plan(b"RELEASE changeset", vec![], vec![]);
        assert_eq!(
            sqlite3session_patchset(&mut session).unwrap(),
            b"P\x03\x01\0\0t\0\x09\0\x01\0\0\0\0\0\0\0*"
        );
    }

    #[test]
    fn implicit_rowid_hash_growth_matches_reference_changeset() {
        let (mock, host) = test_host();
        *mock.main.lock().unwrap() = vec![column(0, b"v", 0)];
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_ROWID, &mut 1).unwrap();
        sqlite3session_attach(&mut session, Some(b"t")).unwrap();

        for key in 0..128 {
            mock.emit_event(PreUpdate {
                op: ChangeOp::Insert,
                database: b"main",
                table: b"t",
                old_rowid: None,
                new_rowid: Some(key),
                column_count: 1,
                trigger_depth: 0,
                blob_write_column: None,
                values: &Rows {
                    old: &[],
                    new: &[Value::Null],
                },
            });
        }
        mock.emit(ChangeOp::Update, b"t", &[Value::Null], &[text(b"new")], 0);

        mock.plan(b"SAVEPOINT changeset", vec![], vec![]);
        mock.plan_lookup(
            SELECT_T_ROWID,
            (0..128)
                .map(|key| {
                    let value = if key == 42 { text(b"new") } else { Value::Null };
                    vec![Value::Integer(key), value]
                })
                .collect(),
        );
        mock.plan(b"RELEASE changeset", vec![], vec![]);

        // SQLite 3.55.0 reference order; -42 denotes the UPDATE of ROWID 42.
        let keys: [i64; 129] = [
            9, 64, 65, 8, 11, 66, 67, 10, 13, 68, 69, 12, 15, 70, 71, 14, 73, 0, 1, 72, 75, 2, 3,
            74, 77, 4, 5, 76, 79, 6, 7, 78, 27, 82, 83, 26, 25, 80, 81, 24, 31, 86, 87, 30, 29, 84,
            85, 28, 91, 18, 19, 90, 89, 16, 17, 88, 95, 22, 23, 94, 93, 20, 21, 92, 45, 100, 101,
            44, 47, 102, 103, 46, 41, 96, 97, 40, 43, 98, 99, 42, 109, 36, 37, 108, 111, 38, 39,
            110, 105, 32, 33, 104, 107, 34, -42, 35, 106, 63, 118, 119, 62, 61, 116, 117, 60, 59,
            114, 115, 58, 57, 112, 113, 56, 127, 54, 55, 126, 125, 52, 53, 124, 123, 50, 51, 122,
            121, 48, 49, 120,
        ];
        let mut expected = b"T\x02\x01\0t\0".to_vec();
        for key in keys {
            if key < 0 {
                expected.extend_from_slice(b"\x17\0\x01\0\0\0\0\0\0\0*\x05\0\x03\x03new");
            } else {
                expected.extend_from_slice(b"\x12\0\x01");
                expected.extend_from_slice(&key.to_be_bytes());
                expected.extend_from_slice(if key == 42 { b"\x03\x03new" } else { b"\x05" });
            }
        }
        assert_eq!(sqlite3session_changeset(&mut session).unwrap(), expected);
    }

    #[test]
    fn stat1_capture_bypasses_pragma_denial_and_maps_null_index_to_empty_blob() {
        let (mock, host) = test_host();
        *mock.xinfo_error.lock().unwrap() = Some(DbError::new(ResultCode::AUTH, "PRAGMA denied"));
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_attach(&mut session, Some(b"sqlite_stat1")).unwrap();
        mock.plan_stat1();
        mock.emit(
            ChangeOp::Insert,
            b"sqlite_stat1",
            &[],
            &[text(b"t"), Value::Null, text(b"3")],
            0,
        );
        mock.plan(b"SAVEPOINT changeset", vec![], vec![]);
        mock.plan_stat1();
        mock.plan(b"SELECT tbl, ?2, stat FROM 'main'.'sqlite_stat1' WHERE (tbl, idx) IS (?1, (CASE WHEN ?2=X'' THEN NULL ELSE ?2 END))",
            vec![(1, text(b"t")), (2, Value::Blob(vec![]))], vec![vec![text(b"t"), Value::Blob(vec![]), text(b"3")]]);
        mock.plan(b"RELEASE changeset", vec![], vec![]);
        assert_eq!(
            sqlite3session_changeset(&mut session).unwrap(),
            b"T\x03\x01\x02\0sqlite_stat1\0\x12\0\x03\x01t\x04\0\x03\x013"
        );
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    #[test]
    fn stat1_metadata_select_denial_is_sticky() {
        let (mock, host) = test_host();
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_attach(&mut session, Some(b"sqlite_stat1")).unwrap();
        let denied = DbError::new(ResultCode::AUTH, "SELECT denied");
        mock.deny_prepare(STAT1_METADATA_SQL, denied.clone());
        mock.emit(
            ChangeOp::Insert,
            b"sqlite_stat1",
            &[],
            &[text(b"t"), Value::Null, text(b"3")],
            0,
        );
        assert!(sqlite3session_isempty(&session));
        assert_eq!(sqlite3session_changeset(&mut session), Err(denied));
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    #[test]
    fn stream_output_failure_still_releases_the_savepoint() {
        let (mock, host) = test_host();
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_attach(&mut session, Some(b"t")).unwrap();
        let row = vec![Value::Integer(1), Value::Blob(vec![10; 1100])];
        mock.emit(ChangeOp::Insert, b"t", &[], &row, 0);
        generation(&mock, SELECT_T, 1, row);
        let failure = DbError::new(ResultCode::ABORT, "consumer stopped");
        assert_eq!(
            sqlite3session_patchset_strm(&mut session, &mut |bytes| {
                assert_eq!(&bytes[..8], b"P\x02\x01\0t\0\x12\0");
                assert!(bytes.len() > 1100);
                Err(failure.clone())
            }),
            Err(failure)
        );
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    #[test]
    fn streaming_generation_visits_tables_attached_by_output_callback() {
        let (mock, host) = test_host();
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_attach(&mut session, None).unwrap();
        let first = vec![
            Value::Integer(1),
            Value::Blob(vec![10; stream_chunk_size(0) + 1]),
        ];
        let second = vec![Value::Integer(2), Value::Null];
        mock.emit(ChangeOp::Insert, b"t", &[], &first, 0);
        mock.plan(b"SAVEPOINT changeset", vec![], vec![]);
        mock.plan(SELECT_T, vec![(1, Value::Integer(1))], vec![first]);
        mock.plan(SELECT_U, vec![(1, Value::Integer(2))], vec![second.clone()]);
        mock.plan(b"RELEASE changeset", vec![], vec![]);
        let mut chunks = Vec::new();
        sqlite3session_changeset_strm(&mut session, &mut |bytes| {
            if chunks.is_empty() {
                mock.emit(ChangeOp::Insert, b"u", &[], &second, 0);
            }
            chunks.push(bytes.to_vec());
            Ok(())
        })
        .unwrap();
        assert_eq!(chunks.len(), 2);
        assert!(chunks[0].starts_with(b"T\x02\x01\0t\0\x12\0"));
        assert_eq!(chunks[1], b"T\x02\x01\0u\0\x12\0\x01\0\0\0\0\0\0\0\x02\x05");
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    #[test]
    fn streaming_generation_matches_reference_after_callback_splits_a_bucket() {
        let (mock, host) = test_host();
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_attach(&mut session, Some(b"t")).unwrap();
        for key in std::iter::once(256).chain(1..=126).chain([0]) {
            mock.emit(
                ChangeOp::Insert,
                b"t",
                &[],
                &[Value::Integer(key), Value::Null],
                0,
            );
        }
        let blob = vec![0; 1025];
        mock.plan(b"SAVEPOINT changeset", vec![], vec![]);
        mock.plan_lookup(
            SELECT_T,
            vec![
                vec![Value::Integer(0), Value::Blob(blob.clone())],
                vec![Value::Integer(256), Value::Null],
                vec![Value::Integer(1000), Value::Null],
            ],
        );
        mock.plan(b"RELEASE changeset", vec![], vec![]);
        let mut chunks = Vec::new();
        sqlite3session_changeset_strm(&mut session, &mut |bytes| {
            if chunks.is_empty() {
                mock.emit(
                    ChangeOp::Insert,
                    b"t",
                    &[],
                    &[Value::Integer(1000), Value::Null],
                    0,
                );
            }
            chunks.push(bytes.to_vec());
            Ok(())
        })
        .unwrap();
        // SQLite 3.55.0 emits 0, then 1000 and 256. The old successor is not also visited here.
        let mut first = b"T\x02\x01\0t\0\x12\0\x01\0\0\0\0\0\0\0\0\x04\x88\x01".to_vec();
        first.extend_from_slice(&blob);
        assert_eq!(
            chunks,
            [
                first,
                b"\x12\0\x01\0\0\0\0\0\0\x03\xe8\x05\x12\0\x01\0\0\0\0\0\0\x01\0\x05".to_vec()
            ]
        );
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    const DIFF_SHADOW_ROWID_UPDATE: &[u8] = b"SELECT \"main\".\"t\".\"_rowid_\", \"main\".\"t\".\"_rowid_\",\"aux\".\"t\".\"_rowid_\", \"aux\".\"t\".\"_rowid_\" FROM \"main\".\"t\", \"aux\".\"t\" WHERE \"main\".\"t\".\"_rowid_\"=\"aux\".\"t\".\"_rowid_\" AND (\"main\".\"t\".\"_rowid_\" IS NOT \"aux\".\"t\".\"_rowid_\")";

    fn plan_rowid_diff(
        mock: &TestHost,
        main_only: Vec<Vec<Value>>,
        aux_only: Vec<Vec<Value>>,
        compare: &'static [u8],
    ) {
        mock.plan(b"SELECT * FROM 'aux'.sqlite_schema", vec![], vec![]);
        mock.plan(b"SELECT _rowid_, * FROM \"main\".\"t\" WHERE NOT EXISTS (  SELECT 1 FROM \"aux\".\"t\" WHERE \"main\".\"t\".\"_rowid_\"=\"aux\".\"t\".\"_rowid_\")",
            vec![], main_only);
        mock.plan(b"SELECT _rowid_, * FROM \"aux\".\"t\" WHERE NOT EXISTS (  SELECT 1 FROM \"main\".\"t\" WHERE \"main\".\"t\".\"_rowid_\"=\"aux\".\"t\".\"_rowid_\")",
            vec![], aux_only);
        mock.plan(compare, vec![], vec![]);
    }

    #[test]
    fn rowid_size_estimate_counts_the_value_returned_by_each_hook() {
        let (mock, host) = test_host();
        *mock.main.lock().unwrap() = vec![column(0, b"v", 0)];
        let make_session = || {
            let mut session = sqlite3session_create(&host, b"main").unwrap();
            for option in [
                SQLITE_SESSION_OBJCONFIG_ROWID,
                SQLITE_SESSION_OBJCONFIG_SIZE,
            ] {
                sqlite3session_object_config(&mut session, option, &mut 1).unwrap();
            }
            session
        };

        let mut preupdate = make_session();
        sqlite3session_attach(&mut preupdate, Some(b"t")).unwrap();
        mock.emit(ChangeOp::Insert, b"t", &[], &[Value::Null], 0);
        assert_eq!(sqlite3session_changeset_size(&preupdate), 19);
        sqlite3session_delete(preupdate);

        let diff = make_session();
        plan_rowid_diff(&mock, vec![vec![Value::Integer(42), Value::Null]], vec![],
            b"SELECT \"main\".\"t\".\"_rowid_\", \"main\".\"t\".\"v\",\"aux\".\"t\".\"_rowid_\", \"aux\".\"t\".\"v\" FROM \"main\".\"t\", \"aux\".\"t\" WHERE \"main\".\"t\".\"_rowid_\"=\"aux\".\"t\".\"_rowid_\" AND (\"main\".\"t\".\"v\" IS NOT \"aux\".\"t\".\"v\")");
        sqlite3session_diff(&diff, b"aux", b"t").unwrap();
        assert_eq!(sqlite3session_changeset_size(&diff), 27);
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    struct SizingValues {
        key: Value,
        new: DbResult<Value>,
    }

    impl PreUpdateValues for SizingValues {
        fn old(&self, index: u16) -> DbResult<&Value> {
            Ok(if index == 0 { &self.key } else { &Value::Null })
        }

        fn new_value(&self, index: u16) -> DbResult<&Value> {
            if index == 0 {
                Ok(&self.key)
            } else {
                self.new.as_ref().map_err(Clone::clone)
            }
        }
    }

    #[test]
    fn size_only_read_and_serialization_errors_on_insert_do_not_poison_capture() {
        for (new, size) in [
            (
                Err(DbError::new(ResultCode::IOERR, "size-only read failed")),
                18,
            ),
            (Ok(Value::ZeroBlob((SESSION_MAX_BUFFER_SZ + 1) as u64)), 17),
        ] {
            let (mock, host) = test_host();
            let mut session = sqlite3session_create(&host, b"main").unwrap();
            sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_SIZE, &mut 1)
                .unwrap();
            sqlite3session_attach(&mut session, Some(b"t")).unwrap();
            mock.emit_event(PreUpdate {
                op: ChangeOp::Insert,
                database: b"main",
                table: b"t",
                old_rowid: None,
                new_rowid: Some(1),
                column_count: 2,
                trigger_depth: 0,
                blob_write_column: None,
                values: &SizingValues {
                    key: Value::Integer(1),
                    new,
                },
            });
            assert_eq!(sqlite3session_changeset_size(&session), size);
            generation(&mock, SELECT_T, 1, vec![Value::Integer(1), Value::Null]);
            assert_eq!(
                sqlite3session_changeset(&mut session).unwrap(),
                b"T\x02\x01\0t\0\x12\0\x01\0\0\0\0\0\0\0\x01\x05"
            );
        }
    }

    #[test]
    fn unavailable_new_value_on_update_estimate_becomes_sticky_nomem() {
        let (mock, host) = test_host();
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_SIZE, &mut 1).unwrap();
        sqlite3session_attach(&mut session, Some(b"t")).unwrap();
        mock.emit_event(PreUpdate {
            op: ChangeOp::Update,
            database: b"main",
            table: b"t",
            old_rowid: Some(1),
            new_rowid: Some(1),
            column_count: 2,
            trigger_depth: 0,
            blob_write_column: None,
            values: &SizingValues {
                key: Value::Integer(1),
                new: Err(DbError::new(ResultCode::IOERR, "size-only read failed")),
            },
        });
        assert_eq!(
            sqlite3session_changeset(&mut session).unwrap_err().code,
            ResultCode::NOMEM
        );
    }

    #[test]
    fn diff_coerces_text_from_a_column_shadowing_the_rowid_alias() {
        let (mock, host) = test_host();
        *mock.main.lock().unwrap() = vec![column(0, b"_rowid_", 0)];
        let mut session = sqlite3session_create(&host, b"main").unwrap();
        sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_ROWID, &mut 1).unwrap();
        sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_SIZE, &mut 1).unwrap();
        plan_rowid_diff(
            &mock,
            vec![vec![text(b"1"), text(b"1")]],
            vec![],
            DIFF_SHADOW_ROWID_UPDATE,
        );
        sqlite3session_diff(&session, b"aux", b"t").unwrap();
        assert!(!sqlite3session_isempty(&session));
        assert_eq!(sqlite3session_changeset_size(&session), 23);
        let state = session.shared.state();
        assert_eq!(
            state.tables[0].changes[0].record.as_slice(),
            b"\x01\0\0\0\0\0\0\0\x01\0"
        );
        assert!(state.error.is_none());
        assert!(mock.sql.lock().unwrap().is_empty());
    }

    #[test]
    fn diff_delete_coerces_a_blob_rowid_using_the_result_cell_encoding() {
        let payload = b"\x31\x00\x32\x00";
        for (encoding, key) in [(Encoding::Utf8, 1i64), (Encoding::Utf16Le, 12)] {
            let mock = Arc::new(TestHost {
                encoding,
                main: Mutex::new(vec![column(0, b"_rowid_", 0)]),
                ..TestHost::default()
            });
            let host: Arc<dyn SessionHost> = mock.clone();
            let mut session = sqlite3session_create(&host, b"main").unwrap();
            sqlite3session_object_config(&mut session, SQLITE_SESSION_OBJCONFIG_ROWID, &mut 1)
                .unwrap();
            let blob = Value::Blob(payload.to_vec());
            plan_rowid_diff(
                &mock,
                vec![],
                vec![vec![blob.clone(), blob]],
                DIFF_SHADOW_ROWID_UPDATE,
            );
            sqlite3session_diff(&session, b"aux", b"t").unwrap();

            mock.plan(b"SAVEPOINT changeset", vec![], vec![]);
            mock.plan(b"SELECT \"_rowid_\", \"_rowid_\" FROM 'main'.'t' WHERE (\"_rowid_\") IS (?1) AND typeof(\"_rowid_\")=typeof(?1) AND \"_rowid_\"=?1 COLLATE BINARY",
                vec![(1, Value::Integer(key))], vec![]);
            mock.plan(b"RELEASE changeset", vec![], vec![]);
            let mut expected = b"T\x02\x01\0t\0\x09\0\x01".to_vec();
            expected.extend_from_slice(&key.to_be_bytes());
            expected.extend_from_slice(b"\x04\x04");
            expected.extend_from_slice(payload);
            assert_eq!(sqlite3session_changeset(&mut session).unwrap(), expected);
            assert!(mock.sql.lock().unwrap().is_empty());
        }
    }

    #[test]
    fn diff_reports_missing_source_as_schema_error() {
        let (mock, host) = test_host();
        let session = sqlite3session_create(&host, b"main").unwrap();
        mock.deny_prepare(
            b"SELECT * FROM 'missing'.sqlite_schema",
            DbError::new(ResultCode::ERROR, "unknown database"),
        );
        let error = sqlite3session_diff(&session, b"missing", b"t").unwrap_err();
        assert_eq!(error.code, ResultCode::SCHEMA);
        assert_eq!(error.message_bytes(), b"no such table: missing.t");
    }

    #[test]
    fn diff_uses_sql_comparison_and_records_insert_delete_and_update() {
        let (mock, host) = test_host();
        let session = sqlite3session_create(&host, b"main").unwrap();
        mock.plan(b"SELECT * FROM 'aux'.sqlite_schema", vec![], vec![]);
        mock.plan(b"SELECT * FROM \"main\".\"t\" WHERE NOT EXISTS (  SELECT 1 FROM \"aux\".\"t\" WHERE \"main\".\"t\".\"id\"=\"aux\".\"t\".\"id\")",
            vec![], vec![vec![Value::Integer(1), Value::Null]]);
        mock.plan(b"SELECT * FROM \"aux\".\"t\" WHERE NOT EXISTS (  SELECT 1 FROM \"main\".\"t\" WHERE \"main\".\"t\".\"id\"=\"aux\".\"t\".\"id\")",
            vec![], vec![vec![Value::Integer(2), Value::Null]]);
        mock.plan(b"SELECT \"main\".\"t\".\"id\", \"main\".\"t\".\"v\",\"aux\".\"t\".\"id\", \"aux\".\"t\".\"v\" FROM \"main\".\"t\", \"aux\".\"t\" WHERE \"main\".\"t\".\"id\"=\"aux\".\"t\".\"id\" AND (\"main\".\"t\".\"v\" IS NOT \"aux\".\"t\".\"v\")",
            vec![], vec![vec![Value::Integer(3), text(b"new"), Value::Integer(3), text(b"old")]]);
        sqlite3session_diff(&session, b"aux", b"t").unwrap();
        let state = session.shared.state();
        let operations: Vec<_> = state.tables[0]
            .changes
            .iter()
            .map(|change| change.op)
            .collect();
        assert_eq!(
            operations,
            [ChangeOp::Insert, ChangeOp::Delete, ChangeOp::Update]
        );
        assert_eq!(
            state.tables[0].changes[2].record.as_slice(),
            b"\x01\0\0\0\0\0\0\0\x03\x03\x03old"
        );
        assert!(mock.sql.lock().unwrap().is_empty());
    }
}
