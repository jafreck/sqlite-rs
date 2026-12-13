//! Byte buffers, packed position lists and term sets used by FTS5.

use crate::types::{
    fts5_fast_get_varint32, Fts5Buffer, Fts5BufferOps, Fts5PoslistReader, Fts5PoslistWriter,
};
use crate::varint::fts5_put_varint;
use core::malloc::{sqlite3_malloc64, Allocation};
use core::printf::{sqlite3_mprintf, FormattedString, PrintfArg, PrintfContext};
use core::sqliteint::{DbError, DbResult, ResultCode};
use core::util::{get_4byte, put_4byte};

const OFFSET_MASK: i64 = i32::MAX as i64;
const COLUMN_MASK: i64 = OFFSET_MASK << 32;
const POSLIST_RESERVE: usize = 15;
const TERMSET_BUCKETS: usize = 512;

/// Provider for the out-of-line operations on the shared FTS5 buffer.
pub struct BufferOps;

impl Fts5BufferOps for BufferOps {
    fn append_varint(buffer: &mut Fts5Buffer, value: i64) -> DbResult<()> {
        let mut encoded = [0; 9];
        buffer.grow(encoded.len())?;
        let width = fts5_put_varint(&mut encoded, value as u64)?;
        buffer
            .bytes
            .extend_from_slice(&encoded[..usize::from(width)]);
        Ok(())
    }

    fn append_blob(buffer: &mut Fts5Buffer, data: &[u8]) -> DbResult<()> {
        buffer.grow(data.len())?;
        buffer.bytes.extend_from_slice(data);
        Ok(())
    }

    fn set(buffer: &mut Fts5Buffer, data: &[u8]) -> DbResult<()> {
        Self::zero(buffer);
        Self::append_blob(buffer, data)
    }

    fn zero(buffer: &mut Fts5Buffer) {
        buffer.bytes.clear();
    }

    fn free(buffer: &mut Fts5Buffer) {
        *buffer = Fts5Buffer::default();
    }
}

impl Fts5Buffer {
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Transfer the byte string with its terminator included in the returned vector.
    pub fn into_nul_terminated(mut self) -> DbResult<Vec<u8>> {
        self.grow(1)?;
        self.bytes.push(0);
        Ok(self.bytes)
    }
}

pub fn fts5_buffer_size(buffer: &mut Fts5Buffer, size: usize) -> DbResult<()> {
    buffer.grow(size.saturating_sub(buffer.bytes.len()))
}

pub fn fts5_buffer_append_string(buffer: &mut Fts5Buffer, string: &[u8]) -> DbResult<()> {
    let string = c_string_bytes(string);
    buffer.grow(string.len() + 1)?;
    buffer.bytes.extend_from_slice(string);
    // Keep the terminator outside the logical contents, where the next append starts.
    buffer.bytes.spare_capacity_mut()[0].write(0);
    Ok(())
}

pub fn fts5_buffer_append_printf(
    buffer: &mut Fts5Buffer,
    format: &[u8],
    arguments: &[PrintfArg<'_>],
) -> DbResult<()> {
    let formatted = fts5_mprintf(format, arguments)?;
    fts5_buffer_append_string(buffer, formatted.as_ref())
}

pub fn fts5_mprintf(format: &[u8], arguments: &[PrintfArg<'_>]) -> DbResult<FormattedString> {
    sqlite3_mprintf(
        c_string_bytes(format),
        arguments,
        &mut PrintfContext::default(),
    )
    .map_err(|mut error| {
        // FTS5 reports a NULL result from SQLite's public formatter as NOMEM.
        if error.code == ResultCode::TOOBIG {
            error.code = ResultCode::NOMEM;
        }
        error
    })
}

pub fn fts5_put32(output: &mut [u8], value: i32) -> DbResult<()> {
    put_4byte(output, value as u32)
}

pub fn fts5_get32(input: &[u8]) -> DbResult<i32> {
    get_4byte(input).map(|value| value as i32)
}

/// Decode the next position in a standalone list, returning true at EOF.
pub fn fts5_poslist_next64(bytes: &[u8], cursor: &mut usize, position: &mut i64) -> DbResult<bool> {
    fts5_poslist_next64_with_backing(bytes, bytes.len(), cursor, position)
}

#[derive(Clone, Copy)]
pub(crate) struct PoslistView<'a> {
    pub backing: &'a [u8],
    pub logical_len: usize,
}

impl<'a> PoslistView<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Self {
        Self {
            backing: bytes,
            logical_len: bytes.len(),
        }
    }

    pub fn next_position(&self, offset: &mut usize, position: &mut i64) -> DbResult<bool> {
        fts5_poslist_next64_with_backing(self.backing, self.logical_len, offset, position)
    }

    pub fn reader(&self) -> DbResult<Fts5PoslistReader<'a>> {
        let mut reader = Fts5PoslistReader::default();
        fts5_poslist_reader_init_with_backing(self.backing, self.logical_len, &mut reader)?;
        Ok(reader)
    }
}

/// Returns true at EOF or for an invalid offset following a column marker.
/// A position must start before `logical_end`, but may finish in the remaining
/// initialized backing bytes. Truncation does not commit the cursor or position.
pub fn fts5_poslist_next64_with_backing(
    backing: &[u8],
    logical_end: usize,
    cursor: &mut usize,
    position: &mut i64,
) -> DbResult<bool> {
    if *cursor >= logical_end {
        *position = -1;
        return Ok(true);
    }

    let mut next = *cursor;
    let value = fts5_fast_get_varint32(backing, &mut next)?;
    match value {
        0 => {}
        1 => {
            let column = i64::from(fts5_fast_get_varint32(backing, &mut next)?);
            let offset = i64::from(fts5_fast_get_varint32(backing, &mut next)?);
            if offset < 2 {
                *position = -1;
                return Ok(true);
            }
            *position = (column << 32) | ((offset - 2) & OFFSET_MASK);
        }
        _ => {
            let column = *position & COLUMN_MASK;
            let offset = (*position & OFFSET_MASK) + i64::from(value - 2);
            *position = column | (offset & OFFSET_MASK);
        }
    }
    *cursor = next;
    Ok(false)
}

pub fn fts5_poslist_reader_next(reader: &mut Fts5PoslistReader<'_>) -> DbResult<bool> {
    fts5_poslist_reader_next_with_backing(reader, reader.bytes.len())
}

/// Advance a reader initialized with backing bytes, using the same logical end.
pub fn fts5_poslist_reader_next_with_backing(
    reader: &mut Fts5PoslistReader<'_>,
    logical_end: usize,
) -> DbResult<bool> {
    reader.eof |= fts5_poslist_next64_with_backing(
        reader.bytes,
        logical_end,
        &mut reader.cursor,
        &mut reader.position,
    )?;
    Ok(reader.eof)
}

pub fn fts5_poslist_reader_init<'list>(
    bytes: &'list [u8],
    reader: &mut Fts5PoslistReader<'list>,
) -> DbResult<bool> {
    fts5_poslist_reader_init_with_backing(bytes, bytes.len(), reader)
}

/// Initialize and advance using the initialized backing bytes. Pass `logical_end`
/// to `fts5_poslist_reader_next_with_backing` on subsequent calls.
pub fn fts5_poslist_reader_init_with_backing<'list>(
    backing: &'list [u8],
    logical_end: usize,
    reader: &mut Fts5PoslistReader<'list>,
) -> DbResult<bool> {
    *reader = Fts5PoslistReader {
        bytes: backing,
        ..Fts5PoslistReader::default()
    };
    fts5_poslist_reader_next_with_backing(reader, logical_end)
}

/// Append without allocating. The caller must reserve room before writing.
pub fn fts5_poslist_safe_append(
    buffer: &mut Fts5Buffer,
    previous: &mut i64,
    position: i64,
) -> DbResult<()> {
    if position < *previous {
        return Ok(());
    }

    let mut encoded = [0; POSLIST_RESERVE];
    let column = position & COLUMN_MASK;
    let mut base = *previous;
    let mut len = 0;
    if column != base & COLUMN_MASK {
        encoded[0] = 1;
        len = 1 + usize::from(fts5_put_varint(&mut encoded[1..], (position >> 32) as u64)?);
        base = column;
    }
    let delta = position.wrapping_sub(base).wrapping_add(2);
    len += usize::from(fts5_put_varint(&mut encoded[len..], delta as u64)?);
    if buffer.bytes.capacity() - buffer.bytes.len() < len {
        return Err(DbError::new(
            ResultCode::TOOBIG,
            "FTS5 position buffer is too small",
        ));
    }
    buffer.bytes.extend_from_slice(&encoded[..len]);
    *previous = position;
    Ok(())
}

pub fn fts5_poslist_writer_append(
    buffer: &mut Fts5Buffer,
    writer: &mut Fts5PoslistWriter,
    position: i64,
) -> DbResult<()> {
    buffer.grow(POSLIST_RESERVE)?;
    fts5_poslist_safe_append(buffer, &mut writer.previous, position)
}

pub fn fts5_malloc_zero(size: i64) -> DbResult<Option<Allocation>> {
    if size <= 0 {
        return Ok(None);
    }
    let mut allocation = sqlite3_malloc64(size as u64)?;
    if let Some(bytes) = &mut allocation {
        bytes.as_mut().fill(0);
    }
    Ok(allocation)
}

pub fn fts5_strndup(input: &[u8], len: i32) -> DbResult<Allocation> {
    let input = if len < 0 {
        c_string_bytes(input)
    } else {
        input.get(..len as usize).ok_or_else(|| {
            DbError::new(ResultCode::MISUSE, "FTS5 string length exceeds the input")
        })?
    };
    let len = input.len();
    let mut copy = sqlite3_malloc64(len as u64 + 1)?
        .ok_or_else(|| DbError::new(ResultCode::NOMEM, "out of memory"))?;
    let bytes = copy.as_mut();
    bytes[..len].copy_from_slice(input);
    bytes[len] = 0;
    Ok(copy)
}

fn c_string_bytes(bytes: &[u8]) -> &[u8] {
    let len = bytes
        .iter()
        .position(|&byte| byte == 0)
        .unwrap_or(bytes.len());
    &bytes[..len]
}

pub const fn fts5_is_bareword(byte: u8) -> bool {
    !byte.is_ascii() || byte.is_ascii_alphanumeric() || matches!(byte, b'_' | 0x1a)
}

struct Fts5TermsetEntry {
    term: Vec<u8>,
    index: i32,
}

pub struct Fts5Termset {
    buckets: Vec<Vec<Fts5TermsetEntry>>,
}

pub fn fts5_termset_new() -> DbResult<Fts5Termset> {
    let mut buckets = Vec::new();
    buckets.try_reserve_exact(TERMSET_BUCKETS)?;
    buckets.resize_with(TERMSET_BUCKETS, Vec::new);
    Ok(Fts5Termset { buckets })
}

/// Returns true when the same byte term was already in this index.
pub fn fts5_termset_add(set: Option<&mut Fts5Termset>, index: i32, term: &[u8]) -> DbResult<bool> {
    let Some(set) = set else {
        return Ok(false);
    };
    let bucket = &mut set.buckets[termset_bucket(index, term)];
    if bucket
        .iter()
        .rev()
        .any(|entry| entry.index == index && entry.term == term)
    {
        return Ok(true);
    }

    let mut copy = Vec::new();
    copy.try_reserve_exact(term.len())?;
    copy.extend_from_slice(term);
    bucket.try_reserve(1)?;
    bucket.push(Fts5TermsetEntry { term: copy, index });
    Ok(false)
}

fn termset_bucket(index: i32, term: &[u8]) -> usize {
    let mut hash = 13u32;
    for &byte in term.iter().rev() {
        // The FTS5 hash uses signed char in the default Unix/macOS profile.
        hash = (hash << 3) ^ hash ^ (byte as i8 as u32);
    }
    (((hash << 3) ^ hash ^ index as u32) as usize) % TERMSET_BUCKETS
}

pub fn fts5_termset_free(set: Option<Fts5Termset>) {
    drop(set);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::FTS5_CORRUPT;

    #[test]
    fn buffer_keeps_string_terminators_outside_its_binary_contents() {
        use crate::{
            fts5_buffer_append_printf, fts5_buffer_append_string, fts5_buffer_size, BufferOps,
            Fts5Buffer,
        };

        let mut buffer = Fts5Buffer::default();
        fts5_buffer_size(&mut buffer, 65).unwrap();
        let capacity = buffer.bytes.capacity();
        buffer.append_blob::<BufferOps>(b"pre\0").unwrap();
        fts5_buffer_append_string(&mut buffer, b"fix\0discarded").unwrap();
        fts5_buffer_append_printf(
            &mut buffer,
            b":%Q/%d",
            &[PrintfArg::Text(Some(b"a'b\xff")), PrintfArg::Integer(-7)],
        )
        .unwrap();
        fts5_buffer_append_string(&mut buffer, b"\0").unwrap();
        let expected = b"pre\0fix:'a''b\xff'/-7";
        assert_eq!(buffer.as_bytes(), expected);
        assert_eq!(buffer.bytes.capacity(), capacity);
        assert_eq!(
            fts5_buffer_size(&mut buffer, usize::MAX).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(buffer.as_bytes(), expected);
        assert_eq!(
            buffer.into_nul_terminated().unwrap(),
            b"pre\0fix:'a''b\xff'/-7\0"
        );
    }

    #[test]
    fn buffer_reuses_storage_for_replace_and_zero_but_not_free() {
        let mut buffer = Fts5Buffer::default();
        buffer.append_varint::<BufferOps>(128).unwrap();
        buffer.append_varint::<BufferOps>(-1).unwrap();
        assert_eq!(
            buffer.as_bytes(),
            b"\x81\0\xff\xff\xff\xff\xff\xff\xff\xff\xff"
        );
        let capacity = buffer.bytes.capacity();
        buffer.set::<BufferOps>(b"\0\xff").unwrap();
        assert_eq!(buffer.as_bytes(), b"\0\xff");
        buffer.zero::<BufferOps>();
        assert_eq!(buffer.as_bytes(), b"");
        assert_eq!(buffer.bytes.capacity(), capacity);
        buffer.free::<BufferOps>();
        assert_eq!(buffer.as_bytes(), b"");
        assert_eq!(buffer.bytes.capacity(), 0);
    }

    #[test]
    fn oversized_printf_reports_nomem_without_changing_the_buffer() {
        let mut buffer = Fts5Buffer::default();
        buffer.append_blob::<BufferOps>(b"existing").unwrap();
        let error = fts5_buffer_append_printf(
            &mut buffer,
            b"%*s",
            &[
                PrintfArg::Integer(i64::from(i32::MAX)),
                PrintfArg::Text(Some(b"x")),
            ],
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert_eq!(buffer.as_bytes(), b"existing");
    }

    #[test]
    fn position_writer_and_reader_preserve_duplicates_and_column_changes() {
        let mut buffer = Fts5Buffer::default();
        let mut writer = Fts5PoslistWriter::default();
        let next_column = 129i64 << 32;
        let positions = [0, 0, 3, 129, next_column + 1, next_column + 3];
        for position in positions.into_iter().chain([next_column + 2]) {
            fts5_poslist_writer_append(&mut buffer, &mut writer, position).unwrap();
        }
        assert_eq!(writer.previous, next_column + 3);
        assert_eq!(buffer.as_bytes(), &[2, 2, 5, 0x81, 0, 1, 0x81, 1, 3, 4]);

        let mut reader = Fts5PoslistReader::default();
        assert!(!fts5_poslist_reader_init(buffer.as_bytes(), &mut reader).unwrap());
        assert_eq!(reader.position, positions[0]);
        for position in &positions[1..] {
            assert!(!fts5_poslist_reader_next(&mut reader).unwrap());
            assert_eq!(reader.position, *position);
        }
        assert!(fts5_poslist_reader_next(&mut reader).unwrap());
        assert_eq!(
            (reader.position, reader.cursor),
            (-1, buffer.as_bytes().len())
        );
        assert!(fts5_poslist_reader_init(b"", &mut reader).unwrap());
        assert_eq!((reader.position, reader.cursor), (-1, 0));
    }

    #[test]
    fn position_decoder_handles_zero_deltas_wrap_and_malformed_columns() {
        let mut cursor = 0;
        let mut position = (7 << 32) | OFFSET_MASK;
        assert!(!fts5_poslist_next64(&[0, 3], &mut cursor, &mut position).unwrap());
        assert_eq!(position, (7 << 32) | OFFSET_MASK);
        assert!(!fts5_poslist_next64(&[0, 3], &mut cursor, &mut position).unwrap());
        assert_eq!((cursor, position), (2, 7 << 32));
        assert!(fts5_poslist_next64(&[0, 3, 1, 4, 1], &mut cursor, &mut position).unwrap());
        assert_eq!((cursor, position), (2, -1));

        for tail in [&b"\x80"[..], b"\x01", b"\x01\x04\x80"] {
            cursor = 0;
            position = 12;
            let error = fts5_poslist_next64(tail, &mut cursor, &mut position).unwrap_err();
            assert_eq!(error.code, FTS5_CORRUPT);
            assert_eq!((cursor, position), (0, 12));
        }
    }

    #[test]
    fn position_decoder_finishes_started_positions_in_initialized_backing() {
        let cases: &[(&[u8], usize, i64)] = &[
            (b"\x80\x02\x03", 2, 0),
            (b"\x01\x81\x00\x80\x05\x03", 5, (128 << 32) + 3),
        ];
        let logical_end = 1;
        for &(backing, width, expected) in cases {
            let (mut cursor, mut position) = (0, 0);
            assert!(!fts5_poslist_next64_with_backing(
                backing,
                logical_end,
                &mut cursor,
                &mut position,
            )
            .unwrap());
            assert_eq!((cursor, position), (width, expected));
            assert!(fts5_poslist_next64_with_backing(
                backing,
                logical_end,
                &mut cursor,
                &mut position,
            )
            .unwrap());
            assert_eq!((cursor, position), (width, -1));

            (cursor, position) = (0, 12);
            let error = fts5_poslist_next64_with_backing(
                &backing[..width - 1],
                logical_end,
                &mut cursor,
                &mut position,
            )
            .unwrap_err();
            assert_eq!(error.code, FTS5_CORRUPT);
            assert_eq!((cursor, position), (0, 12));
        }
    }

    #[test]
    fn position_reader_uses_the_logical_end_to_start_positions() {
        let backing = b"\x03\x80\x02\x03";
        let mut reader = Fts5PoslistReader::default();
        assert!(fts5_poslist_reader_init_with_backing(backing, 0, &mut reader).unwrap());
        assert_eq!((reader.cursor, reader.position), (0, -1));

        let logical_end = 2;
        assert!(!fts5_poslist_reader_init_with_backing(backing, logical_end, &mut reader).unwrap());
        assert_eq!((reader.cursor, reader.position), (1, 1));
        assert!(!fts5_poslist_reader_next_with_backing(&mut reader, logical_end).unwrap());
        assert_eq!((reader.cursor, reader.position), (3, 1));
        assert!(fts5_poslist_reader_next_with_backing(&mut reader, logical_end).unwrap());
        assert_eq!((reader.cursor, reader.position), (3, -1));

        assert!(
            !fts5_poslist_reader_init_with_backing(&backing[..2], logical_end, &mut reader)
                .unwrap()
        );
        let error = fts5_poslist_reader_next_with_backing(&mut reader, logical_end).unwrap_err();
        assert_eq!(error.code, FTS5_CORRUPT);
        assert_eq!((reader.cursor, reader.position, reader.eof), (1, 1, false));
    }

    #[test]
    fn safe_position_append_requires_capacity_without_changing_the_previous_position() {
        let mut buffer = Fts5Buffer::default();
        let mut previous = 7;
        let position = COLUMN_MASK | (OFFSET_MASK - 2);
        let error = fts5_poslist_safe_append(&mut buffer, &mut previous, position).unwrap_err();
        assert_eq!(error.code, ResultCode::TOOBIG);
        assert_eq!(previous, 7);
        assert_eq!(buffer.as_bytes(), b"");

        fts5_buffer_size(&mut buffer, POSLIST_RESERVE).unwrap();
        fts5_poslist_safe_append(&mut buffer, &mut previous, position).unwrap();
        assert_eq!(previous, position);
        assert_eq!(
            buffer.as_bytes(),
            b"\x01\x87\xff\xff\xff\x7f\x87\xff\xff\xff\x7f"
        );

        let mut reader = Fts5PoslistReader::default();
        assert!(!fts5_poslist_reader_init(buffer.as_bytes(), &mut reader).unwrap());
        assert_eq!(reader.position, position);
        assert!(fts5_poslist_reader_next(&mut reader).unwrap());
    }

    #[test]
    fn zero_allocation_and_byte_string_copy_handle_bounds_and_embedded_nuls() {
        for size in [i64::MIN, -1, 0] {
            assert!(fts5_malloc_zero(size).unwrap().is_none());
        }
        assert_eq!(fts5_malloc_zero(3).unwrap().unwrap().as_ref()[..3], [0; 3]);
        assert_eq!(
            fts5_malloc_zero(i64::MAX).unwrap_err().code,
            ResultCode::NOMEM
        );
        let input = b"\xff\0xy";
        assert_eq!(fts5_strndup(input, -1).unwrap().as_ref()[..2], *b"\xff\0");
        assert_eq!(fts5_strndup(input, 3).unwrap().as_ref()[..4], *b"\xff\0x\0");
        assert_eq!(fts5_strndup(b"", 0).unwrap().as_ref()[0], 0);
        assert_eq!(fts5_strndup(input, 5).unwrap_err().code, ResultCode::MISUSE);
    }

    #[test]
    fn endian_metadata_preserves_sign_bits_and_rejects_short_fields() {
        let mut bytes = [0x55; 5];
        fts5_put32(&mut bytes, i32::MIN + 0x1234).unwrap();
        assert_eq!(bytes, [0x80, 0, 0x12, 0x34, 0x55]);
        assert_eq!(fts5_get32(&bytes), Ok(i32::MIN + 0x1234));
        assert_eq!(
            fts5_get32(&bytes[..3]).unwrap_err().code,
            ResultCode::CORRUPT
        );
        assert_eq!(
            fts5_put32(&mut bytes[..3], 0).unwrap_err().code,
            ResultCode::TOOBIG
        );
        assert_eq!(bytes, [0x80, 0, 0x12, 0x34, 0x55]);
    }

    #[test]
    fn barewords_include_high_bytes_and_the_substitute_character() {
        for byte in [b'0', b'9', b'A', b'Z', b'a', b'z', b'_', 0x1a, 0x80, 0xff] {
            assert!(fts5_is_bareword(byte), "{byte:#04x}");
        }
        for byte in [
            0, 0x19, 0x1b, b' ', b'/', b':', b'@', b'[', b'`', b'{', 0x7f,
        ] {
            assert!(!fts5_is_bareword(byte), "{byte:#04x}");
        }
    }

    #[test]
    fn termset_distinguishes_colliding_terms_and_prefix_indexes() {
        let mut set = fts5_termset_new().unwrap();
        assert_eq!(termset_bucket(0, b"a"), termset_bucket(0, b"2c"));
        assert_eq!(termset_bucket(0, b"\xff"), 330);
        let terms: &[(i32, &[u8])] = &[(0, b"a"), (0, b"2c"), (1, b"a"), (0, b"a\0"), (0, b"")];
        for &(index, term) in terms {
            assert!(!fts5_termset_add(Some(&mut set), index, term).unwrap());
        }
        for &(index, term) in terms {
            assert!(fts5_termset_add(Some(&mut set), index, term).unwrap());
        }
        assert!(!fts5_termset_add(None, 0, b"a").unwrap());
        fts5_termset_free(Some(set));
        fts5_termset_free(None);
    }
}
