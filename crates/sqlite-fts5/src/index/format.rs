//! FTS5 index state, shadow-table records and segment page layout.

use crate::buffer::{fts5_mprintf, BufferOps, PoslistView};
use crate::hash::Fts5Hash;
use crate::types::{
    Fts5Buffer, Fts5Colset, Fts5IndexIter, FTS5_CORRUPT, FTS5_MAX_PREFIX_INDEXES, FTS5_MAX_SEGMENT,
};
use crate::varint::{fts5_get_varint, fts5_get_varint32, fts5_put_varint};
use crate::{Fts5Config, Fts5Posting};
use core::printf::PrintfArg::{self, Integer, Text};
use core::sqliteint::{
    BlobId, BlobMode, DbError, DbResult, Encoding, PrepareFlags, ResultCode, SqlHost, StatementId,
    StepOutcome, Value,
};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use core::util::{get_4byte, get_8byte, put_4byte};
use std::cmp::Ordering;
use std::ops::{BitOr, Range};
use std::sync::{Arc, Mutex};

pub const FTS5_OPT_WORK_UNIT: usize = 1000;
pub const FTS5_WORK_UNIT: usize = 64;
pub const FTS5_MIN_DLIDX_SIZE: usize = 4;
pub const FTS5_MAIN_PREFIX: u8 = b'0';
const _: () = assert!(FTS5_MAX_PREFIX_INDEXES <= 31);

pub const FTS5_MAX_LEVEL: usize = 64;
pub const FTS5_MAX_PGNO: u32 = 0x7fff_ff00;
pub const FTS5_AVERAGES_ROWID: i64 = 1;
pub const FTS5_STRUCTURE_ROWID: i64 = 10;
pub const FTS5_STRUCTURE_V2: [u8; 4] = [0xff, 0x00, 0x00, 0x01];
pub const FTS5_DATA_ID_B: u32 = 16;
pub const FTS5_DATA_DLI_B: u32 = 1;
pub const FTS5_DATA_HEIGHT_B: u32 = 5;
pub const FTS5_DATA_PAGE_B: u32 = 31;
pub const FTS5_DATA_ZERO_PADDING: usize = 8;
pub const FTS5_DATA_PADDING: usize = 20;

// Reference allocation overheads on 64-bit Unix.
const FTS5_DATA_HEADER_ALLOC_BYTES: usize = 16;
const FTS5_STRUCTURE_SEGMENT_ALLOC_BYTES: usize = 56;

pub const fn fts5_dri(segment: u32, doclist_index: bool, height: u32, page: u32) -> i64 {
    ((segment as i64) << (FTS5_DATA_PAGE_B + FTS5_DATA_HEIGHT_B + FTS5_DATA_DLI_B))
        + ((doclist_index as i64) << (FTS5_DATA_PAGE_B + FTS5_DATA_HEIGHT_B))
        + ((height as i64) << FTS5_DATA_PAGE_B)
        + page as i64
}

pub const fn fts5_segment_rowid(segment: u32, page: u32) -> i64 {
    fts5_dri(segment, false, 0, page)
}

pub const fn fts5_dlidx_rowid(segment: u32, height: u32, page: u32) -> i64 {
    fts5_dri(segment, true, height, page)
}

pub fn fts5_tombstone_rowid(segment: u32, page: u32) -> DbResult<i64> {
    validate_segment_id(segment)?;
    Ok(fts5_dri(segment | (1 << FTS5_DATA_ID_B), false, 0, page))
}

pub const fn fts5_add_pgno(page: i32, delta: i32) -> i32 {
    let sum = page as i64 + delta as i64;
    if sum > FTS5_MAX_PGNO as i64 {
        FTS5_MAX_PGNO as i32 + 1
    } else {
        sum as i32
    }
}

fn corrupt_record() -> DbError {
    DbError::new(FTS5_CORRUPT, "invalid FTS5 index record")
}

fn validate_segment_id(id: u32) -> DbResult<()> {
    if (1..(1 << FTS5_DATA_ID_B)).contains(&id) {
        Ok(())
    } else {
        Err(corrupt_record())
    }
}

fn out_of_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "FTS5 index allocation is too large")
}

fn reserve<T>(items: &mut Vec<T>, additional: usize) -> DbResult<()> {
    items
        .len()
        .checked_add(additional)
        .and_then(|len| len.checked_mul(size_of::<T>()))
        .filter(|&bytes| bytes <= SQLITE_MAX_ALLOCATION_SIZE)
        .ok_or_else(out_of_memory)?;
    items.try_reserve_exact(additional)?;
    Ok(())
}

fn zero_bytes(len: usize) -> DbResult<Vec<u8>> {
    let mut bytes = Vec::new();
    reserve(&mut bytes, len)?;
    bytes.resize(len, 0);
    Ok(bytes)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    reserve(&mut copy, bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

pub fn fts5_get_u16(input: &[u8]) -> DbResult<u16> {
    let bytes = input.first_chunk().ok_or_else(corrupt_record)?;
    Ok(u16::from_be_bytes(*bytes))
}

pub fn fts5_get_u32(input: &[u8]) -> DbResult<u32> {
    get_4byte(input).map_err(|_| corrupt_record())
}

pub fn fts5_get_u64(input: &[u8]) -> DbResult<u64> {
    get_8byte(input).map_err(|_| corrupt_record())
}

pub fn fts5_put_u16(output: &mut [u8], value: u16) -> DbResult<()> {
    put_fixed(output, value.to_be_bytes())
}

pub fn fts5_put_u32(output: &mut [u8], value: u32) -> DbResult<()> {
    put_4byte(output, value)
}

pub fn fts5_put_u64(output: &mut [u8], value: u64) -> DbResult<()> {
    put_fixed(output, value.to_be_bytes())
}

fn put_fixed<const N: usize>(output: &mut [u8], bytes: [u8; N]) -> DbResult<()> {
    *output
        .first_chunk_mut()
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "short FTS5 integer output"))? = bytes;
    Ok(())
}

pub fn fts5_buffer_compare(left: &Fts5Buffer, right: &Fts5Buffer) -> Ordering {
    left.as_bytes().cmp(right.as_bytes())
}

/// Append into capacity previously reserved by the caller.
pub fn fts5_buffer_safe_append_blob(buffer: &mut Fts5Buffer, blob: &[u8]) -> DbResult<()> {
    if blob.len() > buffer.bytes.capacity() - buffer.bytes.len() {
        return Err(DbError::new(
            ResultCode::TOOBIG,
            "insufficient reserved space in FTS5 buffer",
        ));
    }
    buffer.bytes.extend_from_slice(blob);
    Ok(())
}

pub fn fts5_buffer_safe_append_varint(buffer: &mut Fts5Buffer, value: u64) -> DbResult<()> {
    let mut encoded = [0; 9];
    let width = usize::from(fts5_put_varint(&mut encoded, value)?);
    fts5_buffer_safe_append_blob(buffer, &encoded[..width])
}

#[derive(Debug)]
pub struct Fts5Data {
    bytes: Vec<u8>,
    len: usize,
    leaf_size: usize,
}

impl Fts5Data {
    fn padded_len(len: usize) -> DbResult<usize> {
        // SQLite allocates the aligned header, payload and padding together.
        len.checked_add(FTS5_DATA_PADDING)
            .filter(|&padded| padded <= SQLITE_MAX_ALLOCATION_SIZE - FTS5_DATA_HEADER_ALLOC_BYTES)
            .ok_or_else(out_of_memory)
    }

    fn allocate(len: usize) -> DbResult<Self> {
        Ok(Self {
            bytes: zero_bytes(Self::padded_len(len)?)?,
            len,
            leaf_size: 0,
        })
    }

    /// Also used when an iterator synthesizes a record from pending terms.
    pub fn from_bytes(bytes: &[u8]) -> DbResult<Self> {
        let mut data = Self::allocate(bytes.len())?;
        data.bytes[..data.len].copy_from_slice(bytes);
        Ok(data)
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    pub fn padded_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub const fn len(&self) -> usize {
        self.len
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub const fn leaf_size(&self) -> usize {
        self.leaf_size
    }

    pub fn init_leaf(&mut self) -> DbResult<()> {
        let leaf_size = usize::from(fts5_get_u16(
            self.as_bytes().get(2..).ok_or_else(corrupt_record)?,
        )?);
        if !(4..=self.len).contains(&leaf_size) {
            return Err(corrupt_record());
        }
        self.leaf_size = leaf_size;
        Ok(())
    }

    pub fn mark_termless(&mut self) {
        self.leaf_size = self.len;
    }

    pub fn assert_szleaf_ok(&self) {
        debug_assert!(
            self.leaf_size == self.len
                || fts5_get_u16(&self.bytes[2..]).map(usize::from) == Ok(self.leaf_size)
        );
    }

    pub const fn leaf_is_termless(&self) -> bool {
        self.leaf_size >= self.len
    }

    pub fn leaf_first_rowid_off(&self) -> DbResult<u16> {
        fts5_get_u16(&self.bytes)
    }

    /// First offset in the (varint-encoded) leaf footer.
    pub fn leaf_first_term_off(&self) -> DbResult<u32> {
        let bytes = self
            .bytes
            .get(self.leaf_size..)
            .ok_or_else(corrupt_record)?;
        fts5_get_varint32(bytes).map(|(value, _)| value)
    }

    /// Fixed-width footer accessor corresponding to the source layout macro.
    pub fn leaf_term_off(&self, index: usize) -> DbResult<u16> {
        let offset = index
            .checked_mul(2)
            .and_then(|offset| self.leaf_size.checked_add(offset))
            .ok_or_else(corrupt_record)?;
        fts5_get_u16(self.bytes.get(offset..).ok_or_else(corrupt_record)?)
    }
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Fts5StructureSegment {
    pub segment_id: u32,
    pub first_page: u32,
    pub last_page: u32,
    pub first_origin: u64,
    pub last_origin: u64,
    pub tombstone_pages: u32,
    pub tombstone_entries: u64,
    pub entries: u64,
}

impl Fts5StructureSegment {
    pub const fn size(&self) -> u32 {
        1 + self.last_page - self.first_page
    }
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Fts5StructureLevel {
    pub merging: usize,
    /// Oldest first. `merging` is the length of the input prefix.
    pub segments: Vec<Fts5StructureSegment>,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Fts5Structure {
    pub write_counter: u64,
    /// Zero for legacy records, otherwise the next origin to allocate.
    pub next_origin: u64,
    pub levels: Vec<Fts5StructureLevel>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fts5StructureRef {
    data: Arc<Fts5Structure>,
    // Tombstone edits replace snapshot data without invalidating existing scans.
    identity: Arc<()>,
}

impl Fts5StructureRef {
    pub fn new(structure: Fts5Structure) -> Self {
        Self {
            data: Arc::new(structure),
            identity: Arc::new(()),
        }
    }

    fn same_structure(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.identity, &other.identity)
    }
}

impl std::ops::Deref for Fts5StructureRef {
    type Target = Fts5Structure;

    fn deref(&self) -> &Fts5Structure {
        &self.data
    }
}

struct StructureInput<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl StructureInput<'_> {
    fn more(&self) -> DbResult<()> {
        if self.offset >= self.bytes.len() {
            return Err(corrupt_record());
        }
        Ok(())
    }

    fn read<T>(&mut self, decode: fn(&[u8]) -> DbResult<(T, u8)>) -> DbResult<T> {
        // SQLite checks the logical end before a level or segment, then
        // decodes individual fields from the zero-padded backing record.
        let tail = self.bytes.get(self.offset..).unwrap_or_default();
        let mut padded = [0; 9];
        let input = if tail.len() < padded.len() {
            padded[..tail.len()].copy_from_slice(tail);
            &padded
        } else {
            tail
        };
        let (value, width) = decode(input)?;
        self.offset += usize::from(width);
        Ok(value)
    }
}

impl Fts5Structure {
    pub fn segment_count(&self) -> usize {
        self.levels.iter().map(|level| level.segments.len()).sum()
    }

    pub fn decode(bytes: &[u8]) -> DbResult<(i32, Self)> {
        let mut header = [0; 8];
        let count = bytes.len().min(header.len());
        header[..count].copy_from_slice(&bytes[..count]);
        let cookie = fts5_get_u32(&header)? as i32;
        let v2 = header[4..] == FTS5_STRUCTURE_V2;
        let mut input = StructureInput {
            bytes,
            offset: if v2 { 8 } else { 4 },
        };
        let level_count = input.read(fts5_get_varint32)? as usize;
        let declared_segment_count = u64::from(input.read(fts5_get_varint32)?);
        if level_count > FTS5_MAX_SEGMENT || declared_segment_count > FTS5_MAX_SEGMENT as u64 {
            return Err(corrupt_record());
        }
        let write_counter = input.read(fts5_get_varint)?;
        let mut levels = Vec::new();
        reserve(&mut levels, level_count)?;
        let mut decoded_segment_count = 0u64;
        let mut last_origin = 0;
        let mut preceding_merge = 0;
        for i in 0..level_count {
            input.more()?;
            let merging = input.read(fts5_get_varint32)? as usize;
            let count = input.read(fts5_get_varint32)? as usize;
            if count < merging {
                return Err(corrupt_record());
            }
            if count > SQLITE_MAX_ALLOCATION_SIZE / FTS5_STRUCTURE_SEGMENT_ALLOC_BYTES {
                return Err(out_of_memory());
            }

            let mut segments = Vec::new();
            reserve(&mut segments, count)?;
            for _ in 0..count {
                input.more()?;
                let mut segment = Fts5StructureSegment {
                    segment_id: input.read(fts5_get_varint32)?,
                    first_page: input.read(fts5_get_varint32)?,
                    last_page: input.read(fts5_get_varint32)?,
                    ..Fts5StructureSegment::default()
                };
                if v2 {
                    segment.first_origin = input.read(fts5_get_varint)?;
                    segment.last_origin = input.read(fts5_get_varint)?;
                    segment.tombstone_pages = input.read(fts5_get_varint32)?;
                    segment.tombstone_entries = input.read(fts5_get_varint)?;
                    segment.entries = input.read(fts5_get_varint)?;
                    last_origin = last_origin.max(segment.last_origin);
                }
                if segment.last_page < segment.first_page || segment.last_page > FTS5_MAX_PGNO {
                    return Err(corrupt_record());
                }
                segments.push(segment);
            }
            if (preceding_merge != 0 && count == 0) || (i + 1 == level_count && merging != 0) {
                return Err(corrupt_record());
            }
            decoded_segment_count += count as u64;
            levels.push(Fts5StructureLevel { merging, segments });
            preceding_merge = merging;
        }
        // A later level's decode or allocation error takes precedence over a bad total.
        if decoded_segment_count != declared_segment_count {
            return Err(corrupt_record());
        }
        let next_origin = if v2 { last_origin.wrapping_add(1) } else { 0 };
        Ok((
            cookie,
            Self {
                write_counter,
                next_origin,
                levels,
            },
        ))
    }

    pub fn encode(&self, cookie: i32) -> DbResult<Vec<u8>> {
        let mut buffer = Fts5Buffer::default();
        let v2 = self.next_origin > 0;
        buffer.grow(4 + usize::from(v2) * FTS5_STRUCTURE_V2.len() + 3 * 9)?;
        fts5_buffer_safe_append_blob(&mut buffer, &(cookie.max(0) as u32).to_be_bytes())?;
        if v2 {
            fts5_buffer_safe_append_blob(&mut buffer, &FTS5_STRUCTURE_V2)?;
        }
        fts5_buffer_safe_append_varint(&mut buffer, self.levels.len() as u64)?;
        fts5_buffer_safe_append_varint(&mut buffer, self.segment_count() as u64)?;
        fts5_buffer_safe_append_varint(&mut buffer, self.write_counter)?;
        for level in &self.levels {
            debug_assert!(level.merging <= level.segments.len());
            buffer.append_varint::<BufferOps>(level.merging as i64)?;
            buffer.append_varint::<BufferOps>(level.segments.len() as i64)?;
            for segment in &level.segments {
                validate_segment_id(segment.segment_id)?;
                for value in [segment.segment_id, segment.first_page, segment.last_page] {
                    buffer.append_varint::<BufferOps>(i64::from(value))?;
                }
                if v2 {
                    for value in [
                        segment.first_origin,
                        segment.last_origin,
                        u64::from(segment.tombstone_pages),
                        segment.tombstone_entries,
                        segment.entries,
                    ] {
                        buffer.append_varint::<BufferOps>(value as i64)?;
                    }
                }
            }
        }
        Ok(buffer.bytes)
    }

    /// Return exclusive access, copying only when another snapshot is live.
    pub fn make_writable(snapshot: &mut Fts5StructureRef) -> DbResult<&mut Self> {
        if Arc::get_mut(&mut snapshot.data).is_none() {
            snapshot.identity = Arc::new(());
        }
        Self::make_writable_tombstones(snapshot)
    }

    pub(crate) fn make_writable_tombstones(snapshot: &mut Fts5StructureRef) -> DbResult<&mut Self> {
        if Arc::get_mut(&mut snapshot.data).is_none() {
            let mut levels = Vec::new();
            reserve(&mut levels, snapshot.levels.len())?;
            for level in &snapshot.levels {
                let mut segments = Vec::new();
                reserve(&mut segments, level.segments.len())?;
                segments.extend_from_slice(&level.segments);
                levels.push(Fts5StructureLevel {
                    merging: level.merging,
                    segments,
                });
            }
            snapshot.data = Arc::new(Self {
                write_counter: snapshot.write_counter,
                next_origin: snapshot.next_origin,
                levels,
            });
        }
        Ok(Arc::get_mut(&mut snapshot.data).expect("structure snapshot is now unique"))
    }

    pub fn add_level(snapshot: &mut Fts5StructureRef) -> DbResult<&mut Fts5StructureLevel> {
        let structure = Self::make_writable(snapshot)?;
        reserve(&mut structure.levels, 2)?;
        structure.levels.push(Fts5StructureLevel::default());
        Ok(structure.levels.last_mut().expect("level was appended"))
    }

    /// Adds zeroed slots at the requested end and returns them for initialization.
    pub fn extend_level(
        &mut self,
        level: usize,
        extra: usize,
        insert_at_front: bool,
    ) -> DbResult<&mut [Fts5StructureSegment]> {
        let segments = &mut self.levels[level].segments;
        let old_len = segments.len();
        reserve(segments, extra)?;
        segments.resize(old_len + extra, Fts5StructureSegment::default());
        if insert_at_front {
            segments.rotate_right(extra);
            Ok(&mut segments[..extra])
        } else {
            Ok(&mut segments[old_len..])
        }
    }

    pub fn promote_to(&mut self, to: usize, max_size: u32) -> DbResult<()> {
        if self.levels[to].merging != 0 {
            return Ok(());
        }
        for from in to + 1..self.levels.len() {
            if self.levels[from].merging != 0 {
                break;
            }
            while let Some(&segment) = self.levels[from].segments.last() {
                if segment.size() > max_size {
                    return Ok(());
                }
                self.extend_level(to, 1, true)?[0] = segment;
                self.levels[from].segments.pop();
            }
        }
        Ok(())
    }

    pub fn promote(&mut self, written_level: usize) -> DbResult<()> {
        let Some(segment) = self.levels[written_level].segments.last() else {
            return Ok(());
        };
        let size = segment.size();
        if let Some((previous, level)) = self.levels[..written_level]
            .iter()
            .enumerate()
            .rfind(|(_, level)| !level.segments.is_empty())
        {
            let largest = level.segments.iter().map(Fts5StructureSegment::size).max();
            if let Some(largest) = largest.filter(|&largest| largest >= size) {
                return self.promote_to(previous, largest);
            }
        }
        self.promote_to(written_level, size)
    }
}

/// The source's structure dump is compiled out, including its arguments.
#[macro_export]
macro_rules! fts5_print_structure {
    ($caption:expr, $structure:expr $(,)?) => {};
}

#[derive(Debug, Default)]
pub struct Fts5DoclistIter<'doclist> {
    pub remaining: &'doclist [u8],
    pub rowid: i64,
    pub poslist: Option<&'doclist [u8]>,
    pub size: u32,
}

#[derive(Debug, Default)]
pub struct Fts5PageWriter {
    pub page: u32,
    pub previous_index_offset: usize,
    pub data: Fts5Buffer,
    pub page_index: Fts5Buffer,
    pub term: Fts5Buffer,
}

#[derive(Debug, Default)]
pub struct Fts5DlidxWriter {
    pub page: u32,
    pub previous_rowid: Option<i64>,
    pub data: Fts5Buffer,
}

#[derive(Debug, Default)]
pub struct Fts5SegWriter {
    pub segment_id: u32,
    pub writer: Fts5PageWriter,
    pub previous_rowid: i64,
    pub first_rowid_in_doclist: bool,
    pub first_rowid_in_page: bool,
    pub first_term_in_page: bool,
    pub leaves_written: usize,
    pub empty_leaves: usize,
    pub doclist_index: Vec<Fts5DlidxWriter>,
    pub split_term: Fts5Buffer,
    pub split_page: u32,
}

#[derive(Debug, Default, Clone, Copy)]
pub struct Fts5CResult {
    pub first: u16,
    pub terms_equal: bool,
}

/// Slots are shared by iterators over the same segment and filled on demand.
#[derive(Debug, Default)]
pub struct Fts5TombstoneArray {
    pub pages: Mutex<Vec<Option<Fts5Data>>>,
}

impl Fts5TombstoneArray {
    pub fn new(page_count: usize) -> DbResult<Self> {
        let mut pages = Vec::new();
        reserve(&mut pages, page_count)?;
        pages.resize_with(page_count, || None);
        Ok(Self {
            pages: Mutex::new(pages),
        })
    }
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Fts5SegIterFlags(u8);

impl Fts5SegIterFlags {
    pub const fn contains(self, flags: Self) -> bool {
        self.0 & flags.0 == flags.0
    }
}

impl BitOr for Fts5SegIterFlags {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

pub const FTS5_SEGITER_ONETERM: Fts5SegIterFlags = Fts5SegIterFlags(0x01);
pub const FTS5_SEGITER_REVERSE: Fts5SegIterFlags = Fts5SegIterFlags(0x02);

pub type Fts5SegNext =
    fn(&mut Fts5Index, &mut dyn SqlHost, &Fts5Config, &mut Fts5SegIter) -> DbResult<bool>;

#[derive(Default)]
pub struct Fts5SegIter {
    pub segment: Option<Fts5StructureSegment>,
    pub flags: Fts5SegIterFlags,
    pub leaf_page: u32,
    pub leaf: Option<Fts5Data>,
    pub next_leaf: Option<Fts5Data>,
    pub leaf_offset: usize,
    pub tombstones: Option<Arc<Fts5TombstoneArray>>,
    pub next: Option<Fts5SegNext>,
    pub term_leaf_page: u32,
    pub term_leaf_offset: usize,
    pub page_index_offset: usize,
    pub end_of_doclist: usize,
    pub rowid_offset_index: usize,
    pub rowid_offsets: Vec<usize>,
    pub doclist_index: Option<Fts5DlidxIter>,
    pub term: Fts5Buffer,
    pub rowid: i64,
    pub poslist_size: usize,
    pub deleted: bool,
    pub shadows_delete: bool,
}

#[derive(Debug)]
pub enum Fts5PoslistSource {
    Buffer,
    Leaf { segment: usize, range: Range<usize> },
}

#[derive(Debug)]
pub struct Fts5IterOutput {
    pub rowid: i64,
    pub poslist: Fts5PoslistSource,
}

pub type Fts5SetOutputs<TokenData> =
    fn(&mut Fts5Iter<TokenData>, segment: usize) -> DbResult<()>;

/// Re-export the tokendata forward declarations from their definition owner.
pub use super::query::{Fts5TokenDataIter, Fts5TokenDataMap};

/// `TokenData` is the sidecar defined by the tokendata query implementation
/// (its C declarations are here but the definitions are outside this range).
pub struct Fts5Iter<TokenData = ()> {
    pub output: Option<Fts5IterOutput>,
    pub token_data: Option<Box<TokenData>>,
    pub poslist: Fts5Buffer,
    pub columns: Option<Fts5Colset>,
    pub set_outputs: Option<Fts5SetOutputs<TokenData>>,
    pub reverse: bool,
    pub skip_empty: bool,
    pub switch_rowid: i64,
    pub first: Vec<Fts5CResult>,
    pub segments: Vec<Fts5SegIter>,
}

impl<TokenData> Fts5Iter<TokenData> {
    pub fn new(segment_count: usize, columns: Option<&Fts5Colset>) -> DbResult<Self> {
        let capacity = segment_count
            .max(2)
            .checked_next_power_of_two()
            .ok_or_else(out_of_memory)?;
        let mut first = Vec::new();
        let mut segments = Vec::new();
        reserve(&mut first, capacity)?;
        reserve(&mut segments, capacity)?;
        first.resize(capacity, Fts5CResult::default());
        segments.resize_with(capacity, Fts5SegIter::default);
        let columns = columns
            .map(|set| {
                let mut columns = Vec::new();
                reserve(&mut columns, set.columns.len())?;
                columns.extend_from_slice(&set.columns);
                Ok::<_, DbError>(Fts5Colset { columns })
            })
            .transpose()?;
        Ok(Self {
            output: None,
            token_data: None,
            poslist: Fts5Buffer::default(),
            columns,
            set_outputs: None,
            reverse: false,
            skip_empty: false,
            switch_rowid: 0,
            first,
            segments,
        })
    }

    pub fn posting(&self) -> DbResult<Fts5IndexIter<'_>> {
        let Some(output) = &self.output else {
            return Ok(None);
        };
        let view = self.poslist_view(&output.poslist)?;
        Ok(Some(Fts5Posting {
            rowid: output.rowid,
            poslist: &view.backing[..view.logical_len],
        }))
    }

    pub(crate) fn poslist_view(&self, source: &Fts5PoslistSource) -> DbResult<PoslistView<'_>> {
        match source {
            Fts5PoslistSource::Buffer => Ok(PoslistView::from_bytes(self.poslist.as_bytes())),
            Fts5PoslistSource::Leaf { segment, range } => {
                let leaf = self
                    .segments
                    .get(*segment)
                    .and_then(|segment| segment.leaf.as_ref())
                    .ok_or_else(corrupt_record)?;
                let bytes = leaf
                    .as_bytes()
                    .get(range.clone())
                    .ok_or_else(corrupt_record)?;
                Ok(PoslistView {
                    backing: &leaf.padded_bytes()[range.start..],
                    logical_len: bytes.len(),
                })
            }
        }
    }
}

#[derive(Debug, Default)]
pub struct Fts5DlidxLvl {
    pub data: Option<Fts5Data>,
    pub offset: usize,
    pub eof: bool,
    pub first_offset: usize,
    pub leaf_page: u32,
    pub rowid: i64,
}

#[derive(Debug, Default)]
pub struct Fts5DlidxIter {
    pub segment_id: u32,
    pub levels: Vec<Fts5DlidxLvl>,
}

impl Fts5DlidxIter {
    pub fn new(segment_id: u32, level_count: usize) -> DbResult<Self> {
        let mut levels = Vec::new();
        reserve(&mut levels, level_count)?;
        levels.resize_with(level_count, Fts5DlidxLvl::default);
        Ok(Self { segment_id, levels })
    }
}

#[derive(Default)]
pub struct Fts5IndexStatements {
    pub writer: Option<StatementId>,
    pub deleter: Option<StatementId>,
    pub idx_writer: Option<StatementId>,
    pub idx_deleter: Option<StatementId>,
    pub idx_select: Option<StatementId>,
    pub idx_next_select: Option<StatementId>,
    pub delete_from_idx: Option<StatementId>,
    pub idx_key_update: Option<StatementId>,
    pub idx_clear_dlidx: Option<StatementId>,
    pub data_version: Option<StatementId>,
}

/// One index per FTS5 table. The table owns the configuration and the
/// connection owns statement/BLOB IDs. Borrow both only for each operation.
pub struct Fts5Index {
    pub work_unit: usize,
    pub hash: Option<Fts5Hash>,
    pub pending_bytes: usize,
    pub write_rowid: i64,
    pub delete: bool,
    pub contentless_deletes: usize,
    pub pending_rows: usize,
    pub error: Option<DbError>,
    pub flush_error: Option<DbError>,
    pub in_sync: bool,
    pub statements: Fts5IndexStatements,
    pub reads: i32,
    pub structure_version: i64,
    pub(crate) diagnostic: Option<DbError>,
    data_table: Vec<u8>,
    reader: Option<BlobId>,
    structure: Option<Fts5StructureRef>,
}

const INDEX_PREPARE_FLAGS: PrepareFlags = PrepareFlags::PERSISTENT
    .union(PrepareFlags::NO_VTAB)
    .union(PrepareFlags::FROM_DDL);

pub fn fts5_index_prepare_stmt(host: &mut dyn SqlHost, sql: &[u8]) -> DbResult<StatementId> {
    host.prepare(sql, INDEX_PREPARE_FLAGS)
        .map_err(|mut error| {
            if error.code == ResultCode::ERROR {
                error.code = ResultCode::CORRUPT;
            }
            error
        })?
        .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "FTS5 SQL did not prepare a statement"))
}

pub fn fts5_step_and_reset(host: &mut dyn SqlHost, statement: StatementId) -> DbResult<()> {
    let step = host.step(statement);
    host.reset(statement).and(step.map(|_| ()))
}

fn prepare_cached(
    host: &mut dyn SqlHost,
    slot: &mut Option<StatementId>,
    format: &[u8],
    args: &[PrintfArg<'_>],
) -> DbResult<StatementId> {
    if let Some(stmt) = *slot {
        return Ok(stmt);
    }
    let sql = fts5_mprintf(format, args)?;
    let stmt = fts5_index_prepare_stmt(host, sql.as_ref())?;
    *slot = Some(stmt);
    Ok(stmt)
}

fn corruption(format: &[u8], args: &[PrintfArg<'_>]) -> DbError {
    match fts5_mprintf(format, args).and_then(|msg| copy_bytes(msg.as_ref())) {
        Ok(message) => DbError::from_bytes(FTS5_CORRUPT, message),
        // The text is ancillary: failure to build it must not replace CORRUPT_VTAB.
        Err(_) => corrupt_record(),
    }
}

fn rowid_corruption(config: &Fts5Config, rowid: i64) -> DbError {
    corruption(
        b"fts5: corruption found reading blob %lld from table \"%s\"",
        &[Integer(rowid), Text(Some(&config.table))],
    )
}

impl Fts5Index {
    pub fn new(config: &Fts5Config) -> DbResult<Self> {
        let name = fts5_mprintf(b"%s_data", &[Text(Some(&config.table))])?;
        let data_table = copy_bytes(name.as_ref())?;
        Ok(Self {
            work_unit: FTS5_WORK_UNIT,
            hash: None,
            pending_bytes: 0,
            write_rowid: 0,
            delete: false,
            contentless_deletes: 0,
            pending_rows: 0,
            error: None,
            flush_error: None,
            in_sync: false,
            statements: Fts5IndexStatements::default(),
            reads: 0,
            structure_version: 0,
            diagnostic: None,
            data_table,
            reader: None,
            structure: None,
        })
    }

    fn status(&self) -> DbResult<()> {
        self.error.clone().map_or(Ok(()), Err)
    }

    fn remember<T>(&mut self, result: DbResult<T>) -> DbResult<T> {
        self.error = result.as_ref().err().cloned();
        result
    }

    pub fn corrupt_rowid(&mut self, config: &Fts5Config, rowid: i64) -> DbError {
        let error = rowid_corruption(config, rowid);
        self.diagnostic = Some(error.clone());
        self.error = Some(error.clone());
        error
    }

    pub fn corrupt_iter(&mut self, config: &Fts5Config, iterator: &Fts5SegIter) -> DbError {
        let Some(segment) = iterator.segment else {
            return self.corrupt_index(config);
        };
        let error = corruption(
            b"fts5: corruption on page %d, segment %d, table \"%s\"",
            &[
                Integer(i64::from(iterator.leaf_page)),
                Integer(i64::from(segment.segment_id)),
                Text(Some(&config.table)),
            ],
        );
        self.diagnostic = Some(error.clone());
        self.error = Some(error.clone());
        error
    }

    pub fn corrupt_index(&mut self, config: &Fts5Config) -> DbError {
        let error = corruption(
            b"fts5: corruption in table \"%s\"",
            &[Text(Some(&config.table))],
        );
        self.diagnostic = Some(error.clone());
        self.error = Some(error.clone());
        error
    }

    pub fn allocate_zeroed(&mut self, len: usize) -> DbResult<Vec<u8>> {
        self.status()?;
        self.remember(zero_bytes(len))
    }

    pub fn close_reader(&mut self, host: &mut dyn SqlHost) -> DbResult<()> {
        let close = self
            .reader
            .take()
            .map_or(Ok(()), |blob| host.blob_close(blob));
        self.remember(self.status().and(close))
    }

    fn position_reader(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rowid: i64,
    ) -> DbResult<BlobId> {
        if let Some(blob) = self.reader.take() {
            match host.blob_reopen(blob, rowid) {
                Ok(()) => {
                    self.reader = Some(blob);
                    return Ok(blob);
                }
                Err(error) => {
                    // Closing an aborted handle is mandatory. As in SQLite,
                    // the reopen failure (or subsequent open) determines rc.
                    let _ = host.blob_close(blob);
                    if error.code != ResultCode::ABORT {
                        return Err(error);
                    }
                }
            }
        }
        let blob = host.blob_open(
            &config.database,
            &self.data_table,
            b"block",
            rowid,
            BlobMode::ReadOnly,
        )?;
        self.reader = Some(blob);
        Ok(blob)
    }

    pub fn data_read(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rowid: i64,
    ) -> DbResult<Fts5Data> {
        self.status()?;
        self.reads = self.reads.wrapping_add(1);
        let result = (|| {
            let blob = self.position_reader(host, config, rowid).map_err(|error| {
                if error.code == ResultCode::ERROR {
                    let error = rowid_corruption(config, rowid);
                    self.diagnostic = Some(error.clone());
                    error
                } else {
                    error
                }
            })?;
            let mut data = Fts5Data::allocate(host.blob_size(blob)?)?;
            host.blob_read(blob, 0, &mut data.bytes[..data.len])?;
            Ok(data)
        })();
        self.remember(result)
    }

    pub fn leaf_read(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rowid: i64,
    ) -> DbResult<Fts5Data> {
        let mut data = self.data_read(host, config, rowid)?;
        data.init_leaf()
            .map_err(|_| self.corrupt_rowid(config, rowid))?;
        Ok(data)
    }

    fn write_blob(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rowid: i64,
        value: Vec<u8>,
    ) -> DbResult<()> {
        let stmt = prepare_cached(
            host,
            &mut self.statements.writer,
            b"REPLACE INTO '%q'.'%q_data'(id, block) VALUES(?,?)",
            &[Text(Some(&config.database)), Text(Some(&config.table))],
        )?;
        let write = host
            .bind(stmt, 1, &Value::Integer(rowid))
            .and_then(|()| host.bind(stmt, 2, &Value::Blob(value)))
            .and_then(|()| fts5_step_and_reset(host, stmt));
        write.and(host.bind(stmt, 2, &Value::Null))
    }

    pub fn data_write(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rowid: i64,
        bytes: &[u8],
    ) -> DbResult<()> {
        self.status()?;
        let result =
            copy_bytes(bytes).and_then(|bytes| self.write_blob(host, config, rowid, bytes));
        self.remember(result)
    }

    pub fn data_delete(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        first: i64,
        last: i64,
    ) -> DbResult<()> {
        self.status()?;
        let result = (|| {
            let stmt = prepare_cached(
                host,
                &mut self.statements.deleter,
                b"DELETE FROM '%q'.'%q_data' WHERE id>=? AND id<=?",
                &[Text(Some(&config.database)), Text(Some(&config.table))],
            )?;
            host.bind(stmt, 1, &Value::Integer(first))?;
            host.bind(stmt, 2, &Value::Integer(last))?;
            fts5_step_and_reset(host, stmt)
        })();
        self.remember(result)
    }

    pub fn data_remove_segment(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        segment: &Fts5StructureSegment,
    ) -> DbResult<()> {
        let id = segment.segment_id;
        self.status()?;
        self.remember(validate_segment_id(id))?;
        self.data_delete(
            host,
            config,
            fts5_segment_rowid(id, 0),
            fts5_segment_rowid(id + 1, 0) - 1,
        )?;
        if segment.tombstone_pages != 0 {
            self.data_delete(
                host,
                config,
                fts5_tombstone_rowid(id, 0)?,
                fts5_tombstone_rowid(id, segment.tombstone_pages - 1)?,
            )?;
        }
        let result = (|| {
            let stmt = prepare_cached(
                host,
                &mut self.statements.idx_deleter,
                b"DELETE FROM '%q'.'%q_idx' WHERE segid=?",
                &[Text(Some(&config.database)), Text(Some(&config.table))],
            )?;
            host.bind(stmt, 1, &Value::Integer(i64::from(id)))?;
            fts5_step_and_reset(host, stmt)
        })();
        self.remember(result)
    }

    pub fn data_version(&mut self, host: &mut dyn SqlHost, config: &Fts5Config) -> DbResult<i64> {
        self.status()?;
        let result = (|| {
            let stmt = prepare_cached(
                host,
                &mut self.statements.data_version,
                b"PRAGMA %Q.data_version",
                &[Text(Some(&config.database))],
            )?;
            let version = host.step(stmt).and_then(|step| match step {
                StepOutcome::Done => Ok(0),
                StepOutcome::Row => match host.column(stmt, 0)? {
                    Value::Integer(version) | Value::IntReal(version) => Ok(*version),
                    _ => Err(DbError::new(
                        ResultCode::INTERNAL,
                        "non-integer PRAGMA data_version",
                    )),
                },
            });
            host.reset(stmt).and(version)
        })();
        self.remember(result)
    }

    pub fn read_structure_uncached(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
    ) -> DbResult<Fts5StructureRef> {
        let data = self.data_read(host, config, FTS5_STRUCTURE_ROWID)?;
        let result = (|| {
            let (cookie, structure) = Fts5Structure::decode(data.as_bytes()).map_err(|error| {
                if error.code == FTS5_CORRUPT {
                    let error = corruption(
                        b"fts5: corrupt structure record for table \"%s\"",
                        &[Text(Some(&config.table))],
                    );
                    self.diagnostic = Some(error.clone());
                    error
                } else {
                    error
                }
            })?;
            if config.settings.page_size.is_none() || config.settings.cookie != cookie {
                config.load_with_diagnostic(host, cookie, encoding, &mut self.diagnostic)?;
            }
            Ok(Fts5StructureRef::new(structure))
        })();
        self.remember(result)
    }

    pub fn read_structure(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
    ) -> DbResult<Fts5StructureRef> {
        self.status()?;
        if let Some(structure) = &self.structure {
            return Ok(structure.clone());
        }
        self.structure_version = self.data_version(host, config)?;
        let structure = self.read_structure_uncached(host, config, encoding)?;
        self.structure = Some(structure.clone());
        Ok(structure)
    }

    pub fn invalidate_structure(&mut self) {
        self.structure = None;
    }

    pub fn structure_ref(&self) -> Option<Fts5StructureRef> {
        self.structure.clone()
    }

    pub(crate) fn update_tombstone_structure(&mut self, snapshot: Fts5StructureRef) {
        self.structure = Some(snapshot);
    }

    /// Test object identity, not equality or the database version.
    pub fn structure_test(&self, snapshot: &Fts5StructureRef) -> DbResult<()> {
        if self
            .structure
            .as_ref()
            .is_some_and(|cached| cached.same_structure(snapshot))
        {
            Ok(())
        } else {
            Err(DbError::new(
                ResultCode::ABORT,
                "FTS5 index structure has changed",
            ))
        }
    }

    pub fn write_structure(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        structure: &Fts5Structure,
    ) -> DbResult<()> {
        self.status()?;
        let result = structure
            .encode(config.settings.cookie)
            .and_then(|bytes| self.write_blob(host, config, FTS5_STRUCTURE_ROWID, bytes));
        self.remember(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::VariableNumber;
    use core::vdbemem::Mem;
    use std::collections::BTreeMap;

    fn segment(id: u32, pages: u32) -> Fts5StructureSegment {
        Fts5StructureSegment {
            segment_id: id,
            first_page: 1,
            last_page: pages,
            ..Fts5StructureSegment::default()
        }
    }

    #[test]
    fn structure_records_match_legacy_and_v2_wire_bytes() {
        let legacy = [0x12, 0x34, 0x56, 0x78, 1, 1, 0x81, 0, 0, 1, 7, 1, 2];
        let (cookie, structure) = Fts5Structure::decode(&legacy).unwrap();
        assert_eq!(cookie, 0x1234_5678);
        assert_eq!(structure.write_counter, 128);
        assert_eq!(structure.levels[0].segments, [segment(7, 2)]);
        assert_eq!(structure.encode(cookie).unwrap(), legacy);

        let v2 = [
            0, 0, 0, 0, 0xff, 0, 0, 1, // cookie and marker
            1, 1, 0x81, 0, // counts and writes
            0, 1, 7, 0, 2, // one segment with a trimmed first page
            126, 0x81, 0, 1, // origins and tombstone pages
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 3,
        ];
        let (_, structure) = Fts5Structure::decode(&v2).unwrap();
        assert_eq!(structure.next_origin, 129);
        assert_eq!(
            structure.levels[0].segments,
            [Fts5StructureSegment {
                segment_id: 7,
                first_page: 0,
                last_page: 2,
                first_origin: 126,
                last_origin: 128,
                tombstone_pages: 1,
                tombstone_entries: u64::MAX,
                entries: 3,
            }]
        );
        assert_eq!(structure.encode(-1).unwrap(), v2);
    }

    #[test]
    fn corrupt_structures_fail_but_started_fields_can_use_padding() {
        let bad: &[&[u8]] = &[
            &[0, 0, 0, 0, 0x8f, 0x51, 0, 0],             // 2001 levels
            &[0, 0, 0, 0, 1, 0, 0],                      // level does not begin in the record
            &[0, 0, 0, 0, 1, 1, 0, 0, 1],                // segment does not begin in the record
            &[0, 0, 0, 0, 1, 2, 0, 0, 1, 7, 1, 1],       // count mismatch
            &[0, 0, 0, 0, 1, 1, 0, 1, 1, 7, 1, 1],       // last level is merging
            &[0, 0, 0, 0, 2, 1, 0, 1, 1, 7, 1, 1, 0, 0], // no merge output
            &[0, 0, 0, 0, 1, 1, 0, 0, 1, 7, 2, 1],       // inverted leaf range
            &[0, 0, 0, 0, 1, 1, 0, 0, 1, 7, 1, 0x87, 0xff, 0xff, 0xfe, 1], // page greater than MAX_PGNO
        ];
        for bytes in bad {
            assert_eq!(Fts5Structure::decode(bytes).unwrap_err().code, FTS5_CORRUPT);
        }
        let (_, structure) = Fts5Structure::decode(&[0, 0, 0, 0, 1, 1, 0, 0, 1, 7]).unwrap();
        assert_eq!(
            structure.levels[0].segments,
            [Fts5StructureSegment {
                segment_id: 7,
                ..Fts5StructureSegment::default()
            }]
        );
    }

    #[test]
    fn structure_decode_reports_oversized_level_allocation_before_count_mismatch() {
        let max_count = SQLITE_MAX_ALLOCATION_SIZE as u64 / 56;
        for (merging, count, expected) in [
            (0, 1, FTS5_CORRUPT),
            (0, max_count, FTS5_CORRUPT),
            (0, max_count + 1, ResultCode::NOMEM),
            (1, max_count + 1, ResultCode::NOMEM),
            (max_count + 2, max_count + 1, FTS5_CORRUPT),
            (0, u64::from(u32::MAX), ResultCode::NOMEM),
            (1 << 31, max_count + 1, ResultCode::NOMEM),
        ] {
            let mut record = vec![0, 0, 0, 0, 1, 0, 0]; // One level, zero declared segments.
            let mut encoded = [0; 9];
            for value in [merging, count] {
                let width = usize::from(fts5_put_varint(&mut encoded, value).unwrap());
                record.extend_from_slice(&encoded[..width]);
            }
            record.extend_from_slice(&[7, 1, 1]);
            assert_eq!(
                Fts5Structure::decode(&record).unwrap_err().code,
                expected,
                "merge count {merging}, level count {count}"
            );
        }
    }

    #[test]
    fn structure_decode_masks_level_counts_before_validation() {
        let high_bit = [0x88, 0x80, 0x80, 0x80, 0];
        for merging in [&[0][..], &high_bit] {
            let mut record = vec![0, 0, 0, 0, 1, 0, 0]; // One level, zero declared segments.
            record.extend_from_slice(merging);
            record.extend_from_slice(&high_bit);
            let (_, structure) = Fts5Structure::decode(&record).unwrap();
            assert_eq!(structure.levels, [Fts5StructureLevel::default()]);
        }
    }

    #[test]
    fn both_structure_versions_decode_masked_segment_ids_but_writers_validate_them() {
        for v2 in [false, true] {
            let mut header = vec![0; 4];
            if v2 {
                header.extend_from_slice(&FTS5_STRUCTURE_V2);
            }
            header.extend_from_slice(&[1, 1, 0, 0, 1]);
            for (id, decoded) in [
                (0, 0),
                (1, 1),
                (2001, 2001),
                (65535, 65535),
                (65536, 65536),
                (1 << 31, 0),
                ((1 << 31) + 1, 1),
                ((1 << 32) + 1, 1),
            ] {
                let mut record = header.clone();
                let mut encoded = [0; 9];
                let width = usize::from(fts5_put_varint(&mut encoded, id).unwrap());
                record.extend_from_slice(&encoded[..width]);
                record.extend_from_slice(&[0, 0]);
                if v2 {
                    record.extend_from_slice(&[1, 1, 0, 0, 0]);
                }
                let structure = Fts5Structure::decode(&record).unwrap().1;
                let segment = &structure.levels[0].segments[0];
                assert_eq!(
                    (segment.segment_id, segment.first_page, segment.last_page),
                    (decoded, 0, 0)
                );
                if (1..=65535).contains(&decoded) {
                    assert!(structure.encode(0).is_ok());
                } else {
                    assert_eq!(structure.encode(0).unwrap_err().code, FTS5_CORRUPT);
                }
            }
        }
    }

    #[test]
    fn structure_decode_reports_later_allocation_error_after_exceeding_declared_total() {
        let mut record = vec![
            0, 0, 0, 0, 2, 0, 0, // Two levels, zero declared segments.
            0, 1, 7, 1, 1, // First level with one valid segment.
            0, // Second level, not merging.
        ];
        let mut encoded = [0; 9];
        let width = usize::from(fts5_put_varint(&mut encoded, 38_347_918).unwrap());
        record.extend_from_slice(&encoded[..width]);
        assert_eq!(
            Fts5Structure::decode(&record).unwrap_err().code,
            ResultCode::NOMEM
        );
    }

    #[test]
    fn reserved_append_uses_only_the_actual_varint_width() {
        let mut buffer = Fts5Buffer::default();
        buffer.grow(1).unwrap();
        let capacity = buffer.bytes.capacity();
        fts5_buffer_safe_append_blob(&mut buffer, &vec![0; capacity - 1]).unwrap();

        assert_eq!(
            fts5_buffer_safe_append_varint(&mut buffer, 128)
                .unwrap_err()
                .code,
            ResultCode::TOOBIG
        );
        assert_eq!(buffer.as_bytes().len(), capacity - 1);
        fts5_buffer_safe_append_varint(&mut buffer, 127).unwrap();
        assert_eq!(buffer.as_bytes()[capacity - 1], 127);
        assert_eq!(buffer.bytes.capacity(), capacity);
    }

    fn level(segments: &[(u32, u32)]) -> Fts5StructureLevel {
        Fts5StructureLevel {
            merging: 0,
            segments: segments
                .iter()
                .map(|&(id, pages)| segment(id, pages))
                .collect(),
        }
    }

    #[test]
    fn promotion_preserves_age_order_and_respects_merge_boundaries() {
        let original = Fts5StructureRef::new(Fts5Structure {
            levels: vec![
                level(&[(5, 6)]),
                level(&[]),
                level(&[(2, 8), (3, 5), (4, 6)]),
                level(&[(1, 1)]),
            ],
            ..Fts5Structure::default()
        });
        let mut snapshot = original.clone();
        let writable = Fts5Structure::make_writable(&mut snapshot).unwrap();
        writable.promote(2).unwrap();
        assert_eq!(writable.levels[0], level(&[(3, 5), (4, 6), (5, 6)]));
        assert_eq!(writable.levels[2], level(&[(2, 8)]));
        assert_eq!(writable.levels[3], level(&[(1, 1)]));
        assert_eq!(original.levels[0], level(&[(5, 6)]));

        writable.levels[3].merging = 1;
        writable.promote(2).unwrap();
        assert_eq!(writable.levels[2], level(&[(2, 8)]));
        writable.levels[3].merging = 0;
        writable.promote(2).unwrap();
        assert_eq!(writable.levels[2], level(&[(1, 1), (2, 8)]));
        assert_eq!(writable.segment_count(), original.segment_count());
        assert_eq!(
            Fts5Structure::add_level(&mut snapshot).unwrap(),
            &level(&[])
        );
    }

    #[test]
    fn leaf_footer_and_page_number_boundaries() {
        let mut bytes = vec![0; 135];
        fts5_put_u16(&mut bytes, 4).unwrap();
        fts5_put_u16(&mut bytes[2..], 133).unwrap();
        bytes[133..].copy_from_slice(&[0x81, 4]);
        let mut leaf = Fts5Data::from_bytes(&bytes).unwrap();
        leaf.init_leaf().unwrap();
        assert_eq!(leaf.leaf_size(), 133);
        assert!(!leaf.leaf_is_termless());
        assert_eq!(leaf.leaf_first_rowid_off(), Ok(4));
        assert_eq!(leaf.leaf_first_term_off(), Ok(132));
        assert_eq!(leaf.leaf_term_off(0), Ok(0x8104));
        assert_eq!(leaf.padded_bytes()[135..], [0; FTS5_DATA_PADDING]);
        let mut termless = Fts5Data::from_bytes(&[0, 0, 0, 4]).unwrap();
        termless.init_leaf().unwrap();
        assert!(termless.leaf_is_termless());

        assert_eq!(fts5_segment_rowid(3, 7), 0x60_0000_0007);
        assert_eq!(fts5_dlidx_rowid(3, 2, 7), 0x71_0000_0007);
        assert_eq!(fts5_tombstone_rowid(3, 7), Ok(0x20_0060_0000_0007));
        let max = FTS5_MAX_PGNO as i32;
        assert_eq!(fts5_add_pgno(max - 1, 1), max);
        assert_eq!(fts5_add_pgno(max, i32::MAX), max + 1);
    }

    #[test]
    fn shadow_record_allocation_limit_includes_header_and_padding() {
        let last = SQLITE_MAX_ALLOCATION_SIZE - 16 - 20;
        assert_eq!(Fts5Data::padded_len(last), Ok(last + 20));
        for len in [last + 1, usize::MAX] {
            assert_eq!(
                Fts5Data::padded_len(len).unwrap_err().code,
                ResultCode::NOMEM
            );
        }
    }

    #[derive(Debug, PartialEq)]
    enum Call {
        Prepare(Vec<u8>, PrepareFlags),
        Bind(StatementId, VariableNumber, Value),
        Step(StatementId),
        Reset(StatementId),
        Finalize(StatementId),
        Open(i64),
        Reopen(i64),
        Close,
    }

    struct Host {
        calls: Vec<Call>,
        sql: Vec<Vec<u8>>,
        blobs: BTreeMap<i64, Vec<u8>>,
        open_row: Option<i64>,
        version: Value,
        config_row: [Value; 2],
        blob_cell: Mem<'static>,
        config_consumed: bool,
        abort_reopen: bool,
        prepare_error: Option<DbError>,
        step_error: Option<DbError>,
        reset_error: Option<DbError>,
    }

    impl Default for Host {
        fn default() -> Self {
            Self {
                calls: Vec::new(),
                sql: Vec::new(),
                blobs: BTreeMap::new(),
                open_row: None,
                version: Value::Integer(3),
                config_row: [
                    Value::Text {
                        bytes: b"version".to_vec(),
                        encoding: Encoding::Utf8,
                    },
                    Value::Integer(4),
                ],
                blob_cell: Mem::default(),
                config_consumed: false,
                abort_reopen: false,
                prepare_error: None,
                step_error: None,
                reset_error: None,
            }
        }
    }

    impl SqlHost for Host {
        fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>> {
            self.calls.push(Call::Prepare(sql.to_vec(), flags));
            if let Some(error) = self.prepare_error.take() {
                return Err(error);
            }
            let id = StatementId(self.sql.len() as u32);
            self.sql.push(sql.to_vec());
            Ok(Some(id))
        }

        fn bind(&mut self, id: StatementId, param: VariableNumber, value: &Value) -> DbResult<()> {
            self.calls.push(Call::Bind(id, param, value.clone()));
            Ok(())
        }

        fn step(&mut self, id: StatementId) -> DbResult<StepOutcome> {
            self.calls.push(Call::Step(id));
            if let Some(error) = self.step_error.take() {
                self.reset_error = Some(error.clone());
                return Err(error);
            }
            let sql = &self.sql[id.0 as usize];
            if sql.starts_with(b"PRAGMA")
                || (sql.starts_with(b"SELECT")
                    && !std::mem::replace(&mut self.config_consumed, true))
            {
                Ok(StepOutcome::Row)
            } else {
                Ok(StepOutcome::Done)
            }
        }

        fn column(&self, id: StatementId, column: usize) -> DbResult<&Value> {
            if self.sql[id.0 as usize].starts_with(b"PRAGMA") {
                assert_eq!(column, 0);
                Ok(&self.version)
            } else {
                Ok(&self.config_row[column])
            }
        }

        fn column_blob(&mut self, id: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
            let value = self.column(id, column)?.clone();
            self.blob_cell = Mem::from_value(value, Default::default());
            self.blob_cell.value_blob()
        }

        fn reset(&mut self, id: StatementId) -> DbResult<()> {
            self.calls.push(Call::Reset(id));
            self.reset_error.take().map_or(Ok(()), Err)
        }

        fn finalize(&mut self, id: StatementId) -> DbResult<()> {
            self.calls.push(Call::Finalize(id));
            self.config_consumed = false;
            Ok(())
        }

        fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }

        fn changes(&self) -> i64 {
            unreachable!()
        }

        fn last_insert_rowid(&self) -> i64 {
            unreachable!()
        }

        fn set_last_insert_rowid(&mut self, _: i64) {
            unreachable!()
        }

        fn blob_open(
            &mut self,
            db: &[u8],
            table: &[u8],
            column: &[u8],
            rowid: i64,
            mode: BlobMode,
        ) -> DbResult<BlobId> {
            assert_eq!(
                (db, table, column, mode),
                (
                    &b"main"[..],
                    &b"d'oc_data"[..],
                    &b"block"[..],
                    BlobMode::ReadOnly
                )
            );
            assert!(self.open_row.is_none());
            self.calls.push(Call::Open(rowid));
            if !self.blobs.contains_key(&rowid) {
                return Err(DbError::new(ResultCode::ERROR, "missing row"));
            }
            self.open_row = Some(rowid);
            Ok(BlobId(0))
        }

        fn blob_reopen(&mut self, id: BlobId, rowid: i64) -> DbResult<()> {
            assert_eq!(id, BlobId(0));
            self.calls.push(Call::Reopen(rowid));
            if std::mem::take(&mut self.abort_reopen) {
                return Err(DbError::new(ResultCode::ABORT, "savepoint rollback"));
            }
            if !self.blobs.contains_key(&rowid) {
                return Err(DbError::new(ResultCode::ERROR, "missing row"));
            }
            self.open_row = Some(rowid);
            Ok(())
        }

        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            Ok(self.blobs[&self.open_row.unwrap()].len())
        }

        fn blob_read(&mut self, _: BlobId, offset: usize, output: &mut [u8]) -> DbResult<()> {
            assert_eq!(offset, 0);
            output.copy_from_slice(&self.blobs[&self.open_row.unwrap()]);
            Ok(())
        }

        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }

        fn blob_close(&mut self, id: BlobId) -> DbResult<()> {
            assert_eq!(id, BlobId(0));
            assert!(self.open_row.take().is_some());
            self.calls.push(Call::Close);
            Ok(())
        }
    }

    fn config() -> Fts5Config {
        Fts5Config::new(b"main".to_vec(), b"d'oc".to_vec())
    }

    #[test]
    fn aborted_blob_reopens_and_corruption_blocks_later_io() {
        let mut host = Host::default();
        host.blobs.insert(2, vec![0, 0, 0, 4]);
        host.blobs.insert(3, vec![0, 0, 0, 5]);
        let config = config();
        let mut index = Fts5Index::new(&config).unwrap();
        assert!(index
            .leaf_read(&mut host, &config, 2)
            .unwrap()
            .leaf_is_termless());
        host.abort_reopen = true;
        assert_eq!(index.data_read(&mut host, &config, 2).unwrap().len(), 4);
        let err = index.leaf_read(&mut host, &config, 3).unwrap_err();
        assert_eq!(err.code, FTS5_CORRUPT);
        assert_eq!(
            err.message_bytes(),
            b"fts5: corruption found reading blob 3 from table \"d'oc\""
        );
        assert_eq!(index.data_read(&mut host, &config, 2).unwrap_err(), err);
        assert_eq!(index.reads, 3);
        assert_eq!(index.close_reader(&mut host), Err(err));
        assert_eq!(
            host.calls,
            [
                Call::Open(2),
                Call::Reopen(2),
                Call::Close,
                Call::Open(2),
                Call::Reopen(3),
                Call::Close
            ]
        );
        index.error = None;
        assert_eq!(
            index.data_read(&mut host, &config, 99).unwrap_err().code,
            FTS5_CORRUPT
        );
    }

    #[test]
    fn removing_segment_deletes_all_shadow_ranges_and_reuses_statement() {
        let mut host = Host::default();
        let config = config();
        let mut index = Fts5Index::new(&config).unwrap();
        let mut segment = segment(65535, 8);
        segment.tombstone_pages = 2;
        index
            .data_remove_segment(&mut host, &config, &segment)
            .unwrap();
        let data = StatementId(0);
        let idx = StatementId(1);
        assert_eq!(
            host.calls,
            [
                Call::Prepare(
                    b"DELETE FROM 'main'.'d''oc_data' WHERE id>=? AND id<=?".to_vec(),
                    INDEX_PREPARE_FLAGS
                ),
                Call::Bind(data, 1, Value::Integer(0x1f_ffe0_0000_0000)),
                Call::Bind(data, 2, Value::Integer(0x1f_ffff_ffff_ffff)),
                Call::Step(data),
                Call::Reset(data),
                Call::Bind(data, 1, Value::Integer(0x3f_ffe0_0000_0000)),
                Call::Bind(data, 2, Value::Integer(0x3f_ffe0_0000_0001)),
                Call::Step(data),
                Call::Reset(data),
                Call::Prepare(
                    b"DELETE FROM 'main'.'d''oc_idx' WHERE segid=?".to_vec(),
                    INDEX_PREPARE_FLAGS
                ),
                Call::Bind(idx, 1, Value::Integer(65535)),
                Call::Step(idx),
                Call::Reset(idx),
            ]
        );
    }

    #[test]
    fn invalid_segment_addresses_do_not_reach_shadow_sql() {
        let mut host = Host::default();
        let config = config();
        let mut index = Fts5Index::new(&config).unwrap();
        let bad = segment(u32::MAX, 1);
        assert_eq!(
            fts5_tombstone_rowid(bad.segment_id, 0).unwrap_err().code,
            FTS5_CORRUPT
        );
        assert_eq!(
            index
                .data_remove_segment(&mut host, &config, &bad)
                .unwrap_err()
                .code,
            FTS5_CORRUPT
        );
        assert!(host.calls.is_empty());
    }

    #[test]
    fn shadow_write_resets_on_failure_and_unbinds_blob() {
        let config = config();
        let mut index = Fts5Index::new(&config).unwrap();
        let mut host = Host {
            step_error: Some(DbError::new(ResultCode(778), "write I/O error")),
            ..Host::default()
        };
        assert_eq!(
            index
                .data_write(&mut host, &config, 1, &[7])
                .unwrap_err()
                .code,
            ResultCode(778)
        );
        let id = StatementId(0);
        assert_eq!(
            host.calls,
            [
                Call::Prepare(
                    b"REPLACE INTO 'main'.'d''oc_data'(id, block) VALUES(?,?)".to_vec(),
                    INDEX_PREPARE_FLAGS
                ),
                Call::Bind(id, 1, Value::Integer(1)),
                Call::Bind(id, 2, Value::Blob(vec![7])),
                Call::Step(id),
                Call::Reset(id),
                Call::Bind(id, 2, Value::Null),
            ]
        );
        assert!(index.data_delete(&mut host, &config, 1, 2).is_err());
        assert_eq!(host.calls.len(), 6);
        index.error = None;
        host.prepare_error = Some(DbError::new(ResultCode::ERROR, "missing table"));
        assert_eq!(
            index
                .data_delete(&mut host, &config, 1, 2)
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
    }

    #[test]
    fn structure_cache_tracks_identity_and_reloads_config_after_invalidation() {
        let mut host = Host::default();
        host.blobs
            .insert(FTS5_STRUCTURE_ROWID, vec![0, 0, 0, 1, 0, 0, 0]);
        let mut config = config();
        let mut index = Fts5Index::new(&config).unwrap();
        let snapshot = index
            .read_structure(&mut host, &mut config, Encoding::Utf8)
            .unwrap();
        assert_eq!(index.structure_version, 3);
        assert_eq!(config.settings.cookie, 1);
        let io_before = host.calls.len();
        host.version = Value::Integer(4);
        host.blobs
            .insert(FTS5_STRUCTURE_ROWID, vec![0, 0, 0, 2, 0, 0, 0]);
        let cached = index
            .read_structure(&mut host, &mut config, Encoding::Utf8)
            .unwrap();
        assert!(snapshot.same_structure(&cached));
        assert_eq!(host.calls.len(), io_before);
        index.structure_test(&cached).unwrap();

        index.invalidate_structure();
        assert_eq!(
            index.structure_test(&cached).unwrap_err().code,
            ResultCode::ABORT
        );
        let fresh = index
            .read_structure(&mut host, &mut config, Encoding::Utf8)
            .unwrap();
        assert_eq!(index.structure_version, 4);
        assert_eq!(config.settings.cookie, 2);
        assert_eq!(snapshot, fresh);
        assert!(!snapshot.same_structure(&fresh));
        assert_eq!(index.reads, 2);
        index.write_structure(&mut host, &config, &fresh).unwrap();
        let writer = index.statements.writer.unwrap();
        assert!(host
            .calls
            .contains(&Call::Bind(writer, 1, Value::Integer(FTS5_STRUCTURE_ROWID))));
        assert!(host.calls.contains(&Call::Bind(
            writer,
            2,
            Value::Blob(vec![0, 0, 0, 2, 0, 0, 0])
        )));
        index.close_reader(&mut host).unwrap();
        assert!(host.open_row.is_none());
    }

    #[test]
    fn uncached_structure_loads_settings_only_when_cookie_or_page_size_requires_it() {
        let mut host = Host::default();
        host.blobs
            .insert(FTS5_STRUCTURE_ROWID, vec![0, 0, 0, 1, 0, 0, 0]);
        let mut config = config();
        config.settings.cookie = 1;
        config.settings.page_size = Some(1024);
        let mut index = Fts5Index::new(&config).unwrap();

        index
            .read_structure_uncached(&mut host, &mut config, Encoding::Utf8)
            .unwrap();
        assert_eq!(config.settings.page_size, Some(1024));
        assert_eq!(host.calls, [Call::Open(FTS5_STRUCTURE_ROWID)]);

        config.settings.page_size = None;
        index
            .read_structure_uncached(&mut host, &mut config, Encoding::Utf8)
            .unwrap();
        assert_eq!(config.settings.page_size, Some(4050));
        assert_eq!(config.settings.version, Some(4));
        assert!(host.calls.contains(&Call::Prepare(
            b"SELECT k, v FROM 'main'.'d''oc_config'".to_vec(),
            PrepareFlags::FROM_DDL,
        )));
        assert!(host.calls.contains(&Call::Finalize(StatementId(0))));
        index.close_reader(&mut host).unwrap();
    }

    #[test]
    fn config_load_error_does_not_publish_a_structure_snapshot() {
        let mut host = Host::default();
        host.blobs
            .insert(FTS5_STRUCTURE_ROWID, vec![0, 0, 0, 1, 0, 0, 0]);
        host.config_row[1] = Value::Integer(3);
        let mut config = config();
        let mut index = Fts5Index::new(&config).unwrap();

        let error = index
            .read_structure(&mut host, &mut config, Encoding::Utf8)
            .unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_ne!(config.settings.cookie, 1);
        assert!(index.structure_ref().is_none());
        assert!(host.calls.contains(&Call::Finalize(StatementId(1))));

        let calls_before = host.calls.len();
        assert_eq!(
            index.read_structure(&mut host, &mut config, Encoding::Utf8),
            Err(error)
        );
        assert_eq!(host.calls.len(), calls_before);
    }
}
