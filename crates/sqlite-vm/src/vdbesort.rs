//! Stable in-memory sorting and incremental external merging of VDBE records.

use std::{
    cmp::Ordering,
    mem::{size_of, take},
    num::NonZeroU16,
    ops::Range,
    sync::{
        atomic::{AtomicBool, AtomicU64, Ordering::Relaxed},
        Arc, Mutex, MutexGuard,
    },
};

use core::global::SQLITE_SORTER_PMASZ;
use core::malloc::heap_nearly_full;
use core::sqliteint::{
    DbError, DbResult, Encoding, KeyCollation, KeyInfo, ResultCode, SortFlags, UnpackedRecord,
    Value, SQLITE_DEFAULT_WORKER_THREADS, SQLITE_MAX_MMAP_SIZE, SQLITE_MAX_WORKER_THREADS,
};
use core::sqlitelimit::{
    SQLITE_DEFAULT_CACHE_SIZE, SQLITE_DEFAULT_PAGE_SIZE, SQLITE_MAX_PAGE_SIZE,
};
use core::threads::{thread_create, thread_join, WorkerThread, SQLITE_THREADS_IMPLEMENTED};
use core::util::{fault_sim, get_varint, get_varint32, put_varint, varint_len};
use core::vdbemem::{Mem, PayloadReader};
use vfs::os::{os_open_malloc, FileControl, OpenFlags, OsFile, Vfs, IOERR_ACCESS, IOERR_READ};

use crate::vdbeaux::part_02::{
    int_float_compare, record_compare_with_skip, serial_get, serial_type_len, EncodedText,
};
use crate::vdbeint::{IndexSorterCursor, SorterCursor};

const SQLITE_MAX_PMASZ: usize = 1 << 29;
const SORTER_MAX_MERGE_COUNT: usize = 16;
const SORTER_TYPE_INTEGER: u8 = 0x01;
const SORTER_TYPE_TEXT: u8 = 0x02;
const SORTER_TYPE_REAL: u8 = 0x04;
// Bound optional prefaulting; reader fetches follow the configured sorter limit.
const MAX_PMA_FETCH: u64 = SQLITE_MAX_PAGE_SIZE as u64;
// The source record header contains an int and a pointer-sized, pointer-aligned union.
const RECORD_OVERHEAD: usize = 2 * size_of::<usize>();

/// Connection settings sampled when the sorter cursor opens.
pub struct SorterConfig {
    pub page_size: u32,
    pub cache_size: i32,
    pub pma_pages: u32,
    pub temp_in_memory: bool,
    pub small_malloc: bool,
    pub core_mutex: bool,
    pub worker_threads: u32,
    pub mmap_limit: u64,
    /// Optional connection counter receiving this cursor's temp-file writes on close.
    pub spill_counter: Option<Arc<AtomicU64>>,
}

impl Default for SorterConfig {
    fn default() -> Self {
        Self {
            page_size: SQLITE_DEFAULT_PAGE_SIZE,
            cache_size: SQLITE_DEFAULT_CACHE_SIZE,
            pma_pages: SQLITE_SORTER_PMASZ,
            temp_in_memory: false,
            small_malloc: false,
            core_mutex: true,
            worker_threads: SQLITE_DEFAULT_WORKER_THREADS,
            mmap_limit: 0,
            spill_counter: None,
        }
    }
}

/// An owned resolver for named collations, callable from a sorter worker.
/// Intrinsic binary fields do not invoke it.
pub type SorterCollation =
    dyn Fn(&[u8], Encoding, EncodedText<'_>, EncodedText<'_>) -> DbResult<Ordering> + Send + Sync;

fn corrupt(message: &'static str) -> DbError {
    DbError::new(ResultCode::CORRUPT, message)
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn too_big() -> DbError {
    DbError::new(ResultCode::TOOBIG, "sorter size overflow")
}

fn add_size(a: u64, b: u64) -> DbResult<u64> {
    a.checked_add(b).ok_or_else(too_big)
}

fn pma_record_size(bytes: &[u8]) -> DbResult<u64> {
    let size = bytes.len() as u64;
    add_size(size, u64::from(varint_len(size)))
}

fn allocation_fault() -> DbResult<()> {
    if fault_sim(100) != ResultCode::OK {
        return Err(DbError::new(ResultCode::NOMEM, "sorter merge allocation"));
    }
    Ok(())
}

fn zeroed(size: usize) -> DbResult<Vec<u8>> {
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(size)?;
    bytes.resize(size, 0);
    Ok(bytes)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

struct PackedFields<'a> {
    serials: &'a [u8],
    payload: &'a [u8],
}

impl<'a> PackedFields<'a> {
    fn new(record: &'a [u8]) -> DbResult<Self> {
        let (header, first) = get_varint32(record)?;
        let first = usize::from(first);
        let (header, payload) = record
            .split_at_checked(header as usize)
            .ok_or_else(|| corrupt("sorter record header exceeds the record"))?;
        Ok(Self {
            serials: header
                .get(first..)
                .ok_or_else(|| corrupt("invalid sorter record header length"))?,
            payload,
        })
    }

    fn field(&mut self) -> DbResult<(u32, &'a [u8])> {
        let (serial, width) = get_varint32(self.serials)?;
        self.serials = &self.serials[usize::from(width)..];
        let (field, rest) = self
            .payload
            .split_at_checked(serial_type_len(serial) as usize)
            .ok_or_else(|| corrupt("truncated sorter record field"))?;
        self.payload = rest;
        Ok((serial, field))
    }
}

struct SortContext {
    key: Arc<KeyInfo>,
    encoding: Encoding,
    sort_fields: usize,
    collation: Option<Arc<SorterCollation>>,
    vfs: Arc<dyn Vfs>,
    mmap_limit: u64,
    page_size: usize,
    spill: AtomicU64,
}

impl SortContext {
    fn unpack(&self, bytes: &[u8], count: usize, dst: &mut Vec<Value>) -> DbResult<()> {
        let mut packed = PackedFields::new(bytes)?;
        dst.clear();
        dst.try_reserve_exact(count)?;
        for _ in 0..count {
            let (serial, data) = packed.field()?;
            dst.push(serial_get(serial, data, self.encoding)?);
        }
        Ok(())
    }

    fn compare(&self, left: &[u8], right: &[Value], skip_first: bool) -> DbResult<Ordering> {
        let mut unpacked = UnpackedRecord {
            info: &self.key,
            fields: right,
            cached_prefix: None,
            default_order: Ordering::Equal,
            less: Ordering::Less,
            greater: Ordering::Greater,
            error: None,
            equality_seen: false,
        };
        record_compare_with_skip(
            left,
            &mut unpacked,
            skip_first,
            &mut |name, enc, left, right| {
                let compare = self.collation.as_ref().ok_or_else(|| {
                    DbError::new(ResultCode::ERROR, "sorter cannot resolve named collation")
                })?;
                compare(name, enc, left, right)
            },
        )
    }
}

#[derive(Clone, Copy)]
enum SorterCompare {
    General,
    Integer,
    Text,
    Real,
}

impl SorterCompare {
    fn from_mask(mask: u8) -> Self {
        if mask & SORTER_TYPE_INTEGER != 0 {
            Self::Integer
        } else if mask & SORTER_TYPE_TEXT != 0 {
            Self::Text
        } else if mask & SORTER_TYPE_REAL != 0 {
            Self::Real
        } else {
            Self::General
        }
    }

    fn first(self, cx: &SortContext, left: &[u8], right: &[u8]) -> DbResult<Option<Ordering>> {
        if matches!(self, Self::General) || cx.sort_fields == 0 {
            return Ok(None);
        }
        let ((ls, left), (rs, right)) = (
            PackedFields::new(left)?.field()?,
            PackedFields::new(right)?.field()?,
        );
        let order = match self {
            Self::Text => left.cmp(right),
            Self::Integer | Self::Real => match (
                serial_get(ls, left, cx.encoding)?,
                serial_get(rs, right, cx.encoding)?,
            ) {
                (Value::Integer(l), Value::Integer(r)) => l.cmp(&r),
                (Value::Integer(l), Value::Real(r)) => int_float_compare(l, r),
                (Value::Real(l), Value::Integer(r)) => int_float_compare(r, l).reverse(),
                (Value::Real(l), Value::Real(r)) => l
                    .partial_cmp(&r)
                    .ok_or_else(|| corrupt("invalid real sorter key"))?,
                // Non-canonical floating-point NULLs must use the generic comparator.
                _ => return Ok(None),
            },
            Self::General => unreachable!(),
        };
        let KeyInfo::Index { fields, .. } = &*cx.key else {
            unreachable!()
        };
        Ok(Some(if fields[0].sort.contains(SortFlags::DESC) {
            order.reverse()
        } else {
            order
        }))
    }

    fn compare(
        self,
        cx: &SortContext,
        left: &[u8],
        right: &[u8],
        unpacked: &mut Vec<Value>,
        cached: &mut bool,
    ) -> DbResult<Ordering> {
        let first = self.first(cx, left, right)?;
        if let Some(order) = first {
            if order != Ordering::Equal || cx.sort_fields == 1 {
                return Ok(order);
            }
        }
        if !*cached {
            cx.unpack(right, cx.sort_fields, unpacked)?;
            *cached = true;
        }
        cx.compare(left, unpacked, first.is_some())
    }
}

enum SorterRecord {
    Bulk(Range<usize>),
    Separate(Vec<u8>),
}

impl SorterRecord {
    fn bytes<'a>(&'a self, arena: &'a [u8]) -> &'a [u8] {
        match self {
            Self::Bulk(span) => &arena[span.clone()],
            Self::Separate(bytes) => bytes,
        }
    }
}

#[derive(Default)]
struct SorterList {
    records: Vec<SorterRecord>,
    arena: Option<Vec<u8>>,
    pma_size: u64,
    memory_used: usize,
}

impl SorterList {
    fn new(arena_size: Option<usize>) -> DbResult<Self> {
        let mut list = Self::default();
        if let Some(size) = arena_size {
            let mut arena = Vec::new();
            arena.try_reserve_exact(size)?;
            list.arena = Some(arena);
        }
        Ok(list)
    }

    fn append(&mut self, bytes: &[u8], required: usize, on_disk: u64) -> DbResult<()> {
        let pma_size = add_size(self.pma_size, on_disk)?;
        self.records.try_reserve(1)?;
        let record = if let Some(arena) = &mut self.arena {
            let aligned = required.checked_add(7).ok_or_else(too_big)? & !7;
            let memory_used = self.memory_used.checked_add(aligned).ok_or_else(too_big)?;
            arena.try_reserve(bytes.len())?;
            let start = arena.len();
            arena.extend_from_slice(bytes);
            self.memory_used = memory_used;
            SorterRecord::Bulk(start..arena.len())
        } else {
            SorterRecord::Separate(copy_bytes(bytes)?)
        };
        self.records.push(record);
        self.pma_size = pma_size;
        Ok(())
    }

    fn clear(&mut self) {
        self.records.clear();
        if let Some(arena) = &mut self.arena {
            arena.clear();
        }
        self.pma_size = 0;
        self.memory_used = 0;
    }

    fn current(&self) -> Option<&[u8]> {
        self.records.last().map(|r| r.bytes(self.bytes()))
    }

    fn bytes(&self) -> &[u8] {
        self.arena.as_deref().unwrap_or_default()
    }

    fn sort(
        &mut self,
        cx: &SortContext,
        compare: SorterCompare,
        unpacked: &mut Vec<Value>,
    ) -> DbResult<()> {
        let len = self.records.len();
        if len < 2 {
            return Ok(());
        }
        // Sort indices fallibly before moving records. Older records win ties.
        let mut order = Vec::new();
        let mut scratch = Vec::new();
        order.try_reserve_exact(len)?;
        scratch.try_reserve_exact(len)?;
        order.extend(0..len);
        scratch.resize(len, 0);
        let mut width = 1;
        while width < len {
            for (input, output) in order.chunks(2 * width).zip(scratch.chunks_mut(2 * width)) {
                let (left, right) = input.split_at(width.min(input.len()));
                let (mut l, mut r) = (0, 0);
                let mut cached = false;
                for out in output {
                    if r == right.len()
                        || (l < left.len()
                            && compare.compare(
                                cx,
                                self.records[left[l]].bytes(self.bytes()),
                                self.records[right[r]].bytes(self.bytes()),
                                unpacked,
                                &mut cached,
                            )? != Ordering::Greater)
                    {
                        *out = left[l];
                        l += 1;
                    } else {
                        *out = right[r];
                        r += 1;
                        cached = false;
                    }
                }
            }
            std::mem::swap(&mut order, &mut scratch);
            width *= 2;
        }
        for (position, original) in order.into_iter().rev().enumerate() {
            scratch[original] = position;
        }
        for i in 0..len {
            while scratch[i] != i {
                let to = scratch[i];
                self.records.swap(i, to);
                scratch.swap(i, to);
            }
        }
        Ok(())
    }
}

#[derive(Clone)]
struct TempFile(Arc<Mutex<OsFile>>);

impl TempFile {
    fn open(cx: &SortContext, extend: u64) -> DbResult<Self> {
        if fault_sim(202) != ResultCode::OK {
            return Err(DbError::new(IOERR_ACCESS, "opening sorter temporary file"));
        }
        let flags = OpenFlags::TEMP_JOURNAL
            | OpenFlags::READ_WRITE
            | OpenFlags::CREATE
            | OpenFlags::EXCLUSIVE
            | OpenFlags::DELETE_ON_CLOSE;
        let (mut file, _) = os_open_malloc(cx.vfs.as_ref(), None, flags)?;
        let mut max = SQLITE_MAX_MMAP_SIZE;
        file.file_control_hint(FileControl::MmapSize(&mut max));
        if extend != 0 {
            Self::extend_file(&mut file, cx.mmap_limit, extend);
        }
        Ok(Self(Arc::new(Mutex::new(file))))
    }

    fn lock(&self) -> DbResult<MutexGuard<'_, OsFile>> {
        self.0
            .lock()
            .map_err(|_| DbError::new(ResultCode::IOERR, "sorter file lock poisoned"))
    }

    fn supports_fetch(file: &OsFile) -> bool {
        file.io_methods().is_some_and(|m| m.version >= 3)
    }

    fn extend_file(file: &mut OsFile, limit: u64, end: u64) {
        if end <= limit.min(MAX_PMA_FETCH) && Self::supports_fetch(file) {
            let mut chunk = 4 * 1024_i32;
            let mut size = end as i64;
            file.file_control_hint(FileControl::Custom {
                opcode: 6,
                argument: &mut chunk,
            });
            file.file_control_hint(FileControl::Custom {
                opcode: 5,
                argument: &mut size,
            });
            // Extension and prefault are hints, unlike a fetch made by a reader.
            if matches!(file.fetch(0, end as usize), Ok(Some(_))) {
                let _ = file.unfetch();
            }
        }
    }

    fn map(
        &self,
        limit: u64,
        start: u64,
        end: u64,
        snapshot: Option<&Arc<Vec<u8>>>,
    ) -> DbResult<Option<Arc<Vec<u8>>>> {
        if end > limit || end > i32::MAX as u64 {
            return Ok(None);
        }
        let mut file = self.lock()?;
        if !Self::supports_fetch(&file) {
            return Ok(None);
        }
        let len = end as usize;
        let Some(mapped) = file.fetch(0, len)? else {
            return Ok(None);
        };
        // Share the immutable snapshot only after this reader's fetch succeeds.
        let bytes = if mapped.len() != len {
            Err(DbError::new(IOERR_READ, "short sorter file mapping"))
        } else if let Some(snapshot) = snapshot {
            Ok(snapshot.clone())
        } else {
            copy_bytes(&mapped[start as usize..]).map(Arc::new)
        };
        // SQLite ignores xUnfetch errors when releasing a sorter mapping.
        let _ = file.unfetch();
        bytes.map(Some)
    }
}

struct PmaWriter<'a> {
    cx: &'a SortContext,
    file: &'a TempFile,
    page: Vec<u8>,
    offset: u64,
    begin: usize,
    end: usize,
    error: Option<DbError>,
}

impl<'a> PmaWriter<'a> {
    fn new(cx: &'a SortContext, file: &'a TempFile, start: u64) -> DbResult<Self> {
        let skip = (start % cx.page_size as u64) as usize;
        Ok(Self {
            cx,
            file,
            page: zeroed(cx.page_size)?,
            offset: start - skip as u64,
            begin: skip,
            end: skip,
            error: None,
        })
    }

    fn flush(&mut self) -> DbResult<()> {
        let offset = add_size(self.offset, self.begin as u64)?;
        let bytes = &self.page[self.begin..self.end];
        let mut file = self.file.lock()?;
        self.cx.spill.fetch_add(bytes.len() as u64, Relaxed);
        file.write(offset, bytes)
    }

    fn position(&self) -> DbResult<u64> {
        add_size(self.offset, self.end as u64)
    }

    fn write(&mut self, mut bytes: &[u8]) {
        while !bytes.is_empty() && self.error.is_none() {
            let n = (self.page.len() - self.end).min(bytes.len());
            self.page[self.end..self.end + n].copy_from_slice(&bytes[..n]);
            self.end += n;
            bytes = &bytes[n..];
            if self.end == self.page.len() {
                self.error = self.flush().err();
                match self.position() {
                    Ok(offset) => {
                        self.offset = offset;
                        self.begin = 0;
                        self.end = 0;
                    }
                    Err(error) => {
                        self.error.get_or_insert(error);
                    }
                }
            }
        }
    }

    fn varint(&mut self, value: u64) {
        let mut bytes = [0; 9];
        let n = put_varint(&mut bytes, value).expect("nine bytes hold a SQLite varint");
        self.write(&bytes[..usize::from(n)]);
    }

    fn record(&mut self, bytes: &[u8]) {
        self.varint(bytes.len() as u64);
        self.write(bytes);
    }

    fn finish(mut self) -> DbResult<u64> {
        if let Some(error) = self.error {
            return Err(error);
        }
        if self.end != self.begin {
            self.flush()?;
        }
        self.position()
    }
}

enum KeyLocation {
    Mapped(Range<usize>),
    InPage(Range<usize>),
    Assembled,
}

type Snapshot = (u64, Arc<Vec<u8>>);

struct PmaReader {
    file: TempFile,
    offset: u64,
    end: u64,
    mapping: Option<Snapshot>,
    page: Vec<u8>,
    page_size: usize,
    page_start: u64,
    page_valid: usize,
    assembled: Vec<u8>,
    key: Option<KeyLocation>,
}

impl PmaReader {
    fn seek(
        cx: &SortContext,
        file: TempFile,
        start: u64,
        end: u64,
        previous: Option<Self>,
        map: impl FnOnce(&TempFile) -> DbResult<Option<Snapshot>>,
    ) -> DbResult<Self> {
        if fault_sim(201) != ResultCode::OK {
            return Err(DbError::new(IOERR_READ, "seeking sorter temporary file"));
        }
        if start > end {
            return Err(corrupt("invalid PMA range"));
        }
        let mapping = map(&file)?;
        let (mut page, mut assembled) = previous
            .map(|reader| (reader.page, reader.assembled))
            .unwrap_or_default();
        if mapping.is_none() && page.is_empty() {
            page = zeroed(cx.page_size)?;
        }
        assembled.clear();
        Ok(Self {
            file,
            offset: start,
            end,
            mapping,
            page,
            page_size: cx.page_size,
            page_start: start,
            page_valid: 0,
            assembled,
            key: None,
        })
    }

    fn run(
        cx: &SortContext,
        file: &SorterFile,
        start: &mut u64,
        snapshot: &mut Option<Arc<Vec<u8>>>,
    ) -> DbResult<Self> {
        let mut reader = Self::seek(cx, file.handle.clone(), *start, file.end, None, |handle| {
            let mapped = handle.map(cx.mmap_limit, 0, file.end, snapshot.as_ref())?;
            if snapshot.is_none() {
                snapshot.clone_from(&mapped);
            }
            Ok(mapped.map(|bytes| (0, bytes)))
        })?;
        let size = reader.varint()?;
        if size == 0 || size > file.end - reader.offset {
            return Err(corrupt("invalid level-0 PMA length"));
        }
        let end = reader.offset + size;
        *start = end;
        reader.end = end;
        reader.advance()?;
        Ok(reader)
    }

    fn load_page(&mut self) -> DbResult<usize> {
        if let Some(i) = self.offset.checked_sub(self.page_start) {
            if i < self.page_valid as u64 {
                return Ok(i as usize);
            }
        }
        let in_page = (self.offset % self.page_size as u64) as usize;
        let count = (self.end - self.offset).min((self.page_size - in_page) as u64) as usize;
        if count == 0 {
            return Err(corrupt("read past the end of a PMA"));
        }
        self.file
            .lock()?
            .read(self.offset, &mut self.page[..count])?;
        self.page_start = self.offset;
        self.page_valid = count;
        Ok(0)
    }

    fn varint(&mut self) -> DbResult<u64> {
        let mut bytes = [0; 9];
        for (i, byte) in bytes.iter_mut().enumerate() {
            if self.offset >= self.end {
                return Err(corrupt("truncated PMA varint"));
            }
            *byte = if let Some((base, bytes)) = &self.mapping {
                bytes[(self.offset - base) as usize]
            } else {
                let at = self.load_page()?;
                self.page[at]
            };
            self.offset += 1;
            if *byte < 0x80 || i == 8 {
                return get_varint(&bytes[..=i]).map(|(value, _)| value);
            }
        }
        unreachable!()
    }

    fn current(&self) -> Option<&[u8]> {
        match self.key.as_ref()? {
            KeyLocation::Mapped(range) => Some(&self.mapping.as_ref()?.1[range.clone()]),
            KeyLocation::InPage(range) => Some(&self.page[range.clone()]),
            KeyLocation::Assembled => Some(&self.assembled),
        }
    }

    fn advance(&mut self) -> DbResult<()> {
        self.key = None;
        if self.offset == self.end {
            return Ok(());
        }
        let n = self.varint()?;
        if n == 0 || n > self.end - self.offset {
            return Err(corrupt("invalid PMA record length"));
        }
        let len = usize::try_from(n).map_err(|_| too_big())?;
        if let Some((base, _)) = &self.mapping {
            let pos = (self.offset - base) as usize;
            self.key = Some(KeyLocation::Mapped(pos..pos + len));
            self.offset += n;
        } else {
            let at = self.load_page()?;
            if len <= self.page_valid - at {
                self.key = Some(KeyLocation::InPage(at..at + len));
                self.offset += n;
            } else {
                self.assembled.clear();
                self.assembled.try_reserve_exact(len)?;
                while self.assembled.len() < len {
                    let at = self.load_page()?;
                    let n = (len - self.assembled.len()).min(self.page_valid - at);
                    self.assembled.extend_from_slice(&self.page[at..at + n]);
                    self.offset += n as u64;
                }
                self.key = Some(KeyLocation::Assembled);
            }
        }
        Ok(())
    }
}

struct SorterFile {
    handle: TempFile,
    end: u64,
}

#[derive(Default)]
struct SortSubtask {
    file: Option<SorterFile>,
    runs: usize,
    unpacked: Vec<Value>,
}

impl SortSubtask {
    fn spill(
        &mut self,
        cx: &SortContext,
        list: &mut SorterList,
        compare: SorterCompare,
    ) -> DbResult<()> {
        let file = match &mut self.file {
            Some(file) => file,
            slot @ None => slot.insert(SorterFile {
                handle: TempFile::open(cx, 0)?,
                end: 0,
            }),
        };
        let extend = add_size(add_size(file.end, list.pma_size)?, 9)?;
        TempFile::extend_file(&mut *file.handle.lock()?, cx.mmap_limit, extend);
        list.sort(cx, compare, &mut self.unpacked)?;
        let mut writer = PmaWriter::new(cx, &file.handle, file.end)?;
        writer.varint(list.pma_size);
        while let Some(record) = list.records.pop() {
            writer.record(record.bytes(list.bytes()));
        }
        list.clear();
        file.end = writer.finish()?;
        self.runs += 1;
        Ok(())
    }
}

struct Worker<T: Send + 'static> {
    thread: Option<WorkerThread<T>>,
    done: Arc<AtomicBool>,
}

impl<T: Send + 'static> Worker<T> {
    fn launch(task: impl FnOnce() -> T + Send + 'static) -> DbResult<Self> {
        struct Completion(Arc<AtomicBool>);

        impl Drop for Completion {
            fn drop(&mut self) {
                self.0.store(true, Relaxed);
            }
        }

        let done = Arc::new(AtomicBool::new(false));
        let completion = Completion(done.clone());
        let thread = thread_create(
            move |task| {
                let _completion = completion;
                task()
            },
            task,
        )?;
        Ok(Self {
            thread: Some(thread),
            done,
        })
    }

    fn finished(&self) -> bool {
        self.done.load(Relaxed)
    }

    fn join(mut self) -> DbResult<T> {
        thread_join(self.thread.take())
    }
}

impl<T: Send + 'static> Drop for Worker<T> {
    fn drop(&mut self) {
        if let Some(thread) = self.thread.take() {
            // Reset and close do not return errors from outstanding sorter work.
            let _ = thread_join(Some(thread));
        }
    }
}

struct FlushResult {
    task: SortSubtask,
    list: SorterList,
    result: DbResult<()>,
}

#[derive(Default)]
struct SortSlot {
    task: SortSubtask,
    recycled: SorterList,
    worker: Option<Worker<FlushResult>>,
}

impl SortSlot {
    fn join(&mut self) -> DbResult<()> {
        if let Some(worker) = self.worker.take() {
            let output = worker.join()?;
            self.task = output.task;
            self.recycled = output.list;
            output.result?;
        }
        Ok(())
    }
}

enum MergeInput {
    Pma(PmaReader),
    Pending(Box<MergeEngine>),
    Incremental(Box<IncrMerger>),
}

impl MergeInput {
    fn current(&self) -> Option<&[u8]> {
        match self {
            Self::Pma(reader) => reader.current(),
            Self::Incremental(merger) => merger.current(),
            Self::Pending(_) => unreachable!("subtask merge has not been initialized"),
        }
    }

    fn advance(&mut self) -> DbResult<()> {
        match self {
            Self::Pma(reader) => reader.advance(),
            Self::Incremental(merger) => merger.advance(),
            Self::Pending(_) => unreachable!("subtask merge has not been initialized"),
        }
    }
}

struct MergeEngine {
    cx: Arc<SortContext>,
    compare: SorterCompare,
    unpacked: Vec<Value>,
    inputs: Vec<Option<MergeInput>>,
    tree: [usize; SORTER_MAX_MERGE_COUNT * 2],
    leaves: usize,
}

impl MergeEngine {
    fn new(cx: &Arc<SortContext>, compare: SorterCompare, count: usize) -> DbResult<Self> {
        allocation_fault()?;
        debug_assert!((1..=SORTER_MAX_MERGE_COUNT).contains(&count));
        let leaves = count.next_power_of_two().max(2);
        let mut inputs = Vec::new();
        inputs.try_reserve_exact(leaves)?;
        inputs.resize_with(leaves, || None);
        let mut tree = [0; SORTER_MAX_MERGE_COUNT * 2];
        for (index, slot) in tree[leaves..2 * leaves].iter_mut().enumerate() {
            *slot = index;
        }
        Ok(Self {
            cx: cx.clone(),
            compare,
            unpacked: Vec::new(),
            inputs,
            tree,
            leaves,
        })
    }

    fn choose(&mut self, node: usize) -> DbResult<()> {
        let left = self.tree[node * 2];
        let right = self.tree[node * 2 + 1];
        self.tree[node] = match (
            self.inputs[left].as_ref().and_then(MergeInput::current),
            self.inputs[right].as_ref().and_then(MergeInput::current),
        ) {
            (None, _) => right,
            (Some(_), None) => left,
            (Some(l), Some(r)) => {
                if self
                    .compare
                    .compare(&self.cx, l, r, &mut self.unpacked, &mut false)?
                    == Ordering::Greater
                {
                    right
                } else {
                    left
                }
            }
        };
        Ok(())
    }

    fn initialize(&mut self) -> DbResult<()> {
        for node in (1..self.leaves).rev() {
            self.choose(node)?;
        }
        Ok(())
    }

    fn initialize_subtask(&mut self, scratch: &mut MergeScratch) -> DbResult<()> {
        for slot in &mut self.inputs {
            *slot = match slot.take() {
                Some(MergeInput::Pending(mut engine)) => {
                    engine.initialize_subtask(scratch)?;
                    let mut reader = scratch.incremental(engine)?;
                    reader.advance()?;
                    Some(MergeInput::Incremental(Box::new(reader)))
                }
                input => input,
            };
        }
        self.initialize()
    }

    fn current(&self) -> Option<&[u8]> {
        self.inputs[self.tree[1]].as_ref()?.current()
    }

    fn advance(&mut self) -> DbResult<()> {
        let index = self.tree[1];
        if let Some(input) = &mut self.inputs[index] {
            input.advance()?;
            if input.current().is_none() {
                self.inputs[index] = None;
            }
        }
        let mut node = (self.leaves + index) / 2;
        while node > 0 {
            self.choose(node)?;
            node /= 2;
        }
        Ok(())
    }
}

struct Chunk {
    file: TempFile,
    start: u64,
    end: u64,
}

struct ChunkWork {
    engine: Box<MergeEngine>,
    limit: u64,
}

impl ChunkWork {
    fn populate(&mut self, file: TempFile, start: u64) -> DbResult<Chunk> {
        let cx = self.engine.cx.clone();
        let mut writer = PmaWriter::new(&cx, &file, start)?;
        let end = add_size(start, self.limit)?;
        let merged = (|| -> DbResult<()> {
            while let Some(bytes) = self.engine.current() {
                let position = writer.position()?;
                if pma_record_size(bytes)? > end - position {
                    // An empty chunk means EOF to the caller. A key that
                    // cannot fit even in an empty chunk indicates a bad PMA.
                    if position == start {
                        return Err(corrupt("PMA record exceeds incremental merge chunk size"));
                    }
                    break;
                }
                writer.record(bytes);
                self.engine.advance()?;
            }
            Ok(())
        })();
        let written = writer.finish();
        merged?;
        Ok(Chunk {
            file,
            start,
            end: written?,
        })
    }
}

struct Populated {
    work: ChunkWork,
    chunk: Chunk,
    spare: Option<TempFile>,
}

enum Population {
    Ready(Populated),
    Worker(Worker<DbResult<Populated>>),
}

enum ChunkSource {
    Exhausted,
    Inline {
        work: ChunkWork,
        file: TempFile,
        start: u64,
    },
    Threaded(Population),
}

struct IncrMerger {
    cx: Arc<SortContext>,
    reader: Option<PmaReader>,
    source: ChunkSource,
}

impl IncrMerger {
    fn inline(work: ChunkWork, file: TempFile, start: u64) -> Self {
        Self {
            cx: work.engine.cx.clone(),
            reader: None,
            source: ChunkSource::Inline { work, file, start },
        }
    }

    fn threaded(
        cx: &Arc<SortContext>,
        initialize: impl FnOnce() -> DbResult<ChunkWork> + Send + 'static,
        background: bool,
    ) -> DbResult<Self> {
        let populate = move || {
            let mut work = initialize()?;
            let cx = &work.engine.cx;
            let spare = TempFile::open(cx, work.limit)?;
            let output = TempFile::open(cx, work.limit)?;
            let chunk = work.populate(output, 0)?;
            Ok(Populated {
                work,
                chunk,
                spare: Some(spare),
            })
        };
        let first = if background {
            Population::Worker(Worker::launch(populate)?)
        } else {
            Population::Ready(populate()?)
        };
        Ok(Self {
            cx: cx.clone(),
            reader: None,
            source: ChunkSource::Threaded(first),
        })
    }

    fn current(&self) -> Option<&[u8]> {
        self.reader.as_ref()?.current()
    }

    fn advance(&mut self) -> DbResult<()> {
        if let Some(reader) = &mut self.reader {
            reader.advance()?;
            if reader.current().is_some() {
                return Ok(());
            }
        }
        let previous = self.reader.take();
        let chunk = match std::mem::replace(&mut self.source, ChunkSource::Exhausted) {
            ChunkSource::Exhausted => return Ok(()),
            ChunkSource::Inline {
                mut work,
                file,
                start,
            } => {
                let chunk = work.populate(file.clone(), start)?;
                if chunk.start != chunk.end {
                    self.source = ChunkSource::Inline { work, file, start };
                }
                chunk
            }
            ChunkSource::Threaded(pending) => {
                let Populated {
                    mut work,
                    chunk,
                    spare,
                } = match pending {
                    Population::Ready(chunk) => chunk,
                    Population::Worker(thread) => thread.join()??,
                };
                if chunk.start != chunk.end {
                    // The last reader is exhausted before its file becomes writable again.
                    let file = previous
                        .as_ref()
                        .map(|reader| reader.file.clone())
                        .or(spare)
                        .expect("threaded PMA has two buffers");
                    self.source =
                        ChunkSource::Threaded(Population::Worker(Worker::launch(move || {
                            let chunk = work.populate(file, 0)?;
                            Ok(Populated {
                                work,
                                chunk,
                                spare: None,
                            })
                        })?));
                }
                chunk
            }
        };
        if chunk.start != chunk.end {
            let mut reader = PmaReader::seek(
                &self.cx,
                chunk.file,
                chunk.start,
                chunk.end,
                previous,
                |file| {
                    Ok(file
                        .map(self.cx.mmap_limit, chunk.start, chunk.end, None)?
                        .map(|bytes| (chunk.start, bytes)))
                },
            )?;
            reader.advance()?;
            self.reader = Some(reader);
        }
        Ok(())
    }
}

struct MergeBuild {
    cx: Arc<SortContext>,
    compare: SorterCompare,
    file: SorterFile,
    mapping: Option<Arc<Vec<u8>>>,
    offset: u64,
}

impl MergeBuild {
    fn subtask(
        cx: Arc<SortContext>,
        compare: SorterCompare,
        task: SortSubtask,
        chunk_size: u64,
        extra_region: bool,
    ) -> DbResult<(MergeEngine, MergeScratch)> {
        let file = task.file.expect("PMA runs have a temporary file");
        let mut group = 1;
        let mut runs = task.runs;
        let mut regions = u64::from(extra_region);
        while runs > SORTER_MAX_MERGE_COUNT {
            runs = runs.div_ceil(SORTER_MAX_MERGE_COUNT);
            regions = add_size(regions, runs as u64)?;
            group *= SORTER_MAX_MERGE_COUNT;
        }
        let mut build = Self {
            cx,
            compare,
            file,
            mapping: None,
            offset: 0,
        };
        let engine = build.prime(task.runs, group)?;
        let scratch = MergeScratch {
            file: None,
            size: regions.checked_mul(chunk_size).ok_or_else(too_big)?,
            offset: 0,
            chunk_size,
        };
        Ok((engine, scratch))
    }

    fn prime(&mut self, runs: usize, group: usize) -> DbResult<MergeEngine> {
        let count = runs.div_ceil(group);
        let mut merge = MergeEngine::new(&self.cx, self.compare, count)?;
        for (index, slot) in merge.inputs.iter_mut().take(count).enumerate() {
            let input = if group == 1 {
                MergeInput::Pma(PmaReader::run(
                    &self.cx,
                    &self.file,
                    &mut self.offset,
                    &mut self.mapping,
                )?)
            } else {
                let engine = self.prime(
                    group.min(runs - index * group),
                    group / SORTER_MAX_MERGE_COUNT,
                )?;
                allocation_fault()?;
                MergeInput::Pending(Box::new(engine))
            };
            *slot = Some(input);
        }
        Ok(merge)
    }
}

struct MergeScratch {
    file: Option<TempFile>,
    size: u64,
    offset: u64,
    chunk_size: u64,
}

impl MergeScratch {
    fn incremental(&mut self, engine: Box<MergeEngine>) -> DbResult<IncrMerger> {
        let file = match &mut self.file {
            Some(file) => file,
            slot @ None => slot.insert(TempFile::open(&engine.cx, self.size)?),
        };
        let start = self.offset;
        self.offset = add_size(start, self.chunk_size)?;
        Ok(IncrMerger::inline(
            ChunkWork {
                engine,
                limit: self.chunk_size,
            },
            file.clone(),
            start,
        ))
    }
}

enum SortPhase {
    Writing,
    InMemory,
    OnDisk(Box<MergeEngine>),
    Threaded(Box<IncrMerger>),
    Failed,
}

/// Sorter cursor for packed `MakeRecord` keys and complete row payloads.
pub struct VdbeSorter {
    cx: Arc<SortContext>,
    list: SorterList,
    tasks: Vec<SortSlot>,
    min_pma: u64,
    max_pma: u64,
    largest_key: u64,
    worker_count: usize,
    previous_worker: usize,
    spilled: bool,
    type_mask: u8,
    unique_key: Vec<Value>,
    phase: SortPhase,
    spill_counter: Option<Arc<AtomicU64>>,
}

impl VdbeSorter {
    /// Open a sorter using the connection's VFS for any temporary spill files.
    pub fn new(
        key: Arc<KeyInfo>,
        stable_prefix: Option<NonZeroU16>,
        config: SorterConfig,
        vfs: Arc<dyn Vfs>,
        collation: Option<Arc<SorterCollation>>,
    ) -> DbResult<Self> {
        let KeyInfo::Index {
            encoding,
            key_fields,
            fields,
        } = key.as_ref()
        else {
            return Err(misuse("sorter requires index key metadata"));
        };
        if !(512..=SQLITE_MAX_PAGE_SIZE).contains(&config.page_size)
            || !config.page_size.is_power_of_two()
        {
            return Err(misuse("invalid sorter page size"));
        }
        let worker_count =
            if SQLITE_THREADS_IMPLEMENTED && config.core_mutex && !config.temp_in_memory {
                (config.worker_threads.min(SQLITE_MAX_WORKER_THREADS) as usize)
                    .min(SORTER_MAX_MERGE_COUNT - 1)
            } else {
                0
            };
        let key_fields = usize::from(*key_fields);
        let sort_fields = if worker_count == 0 {
            stable_prefix.map_or(key_fields, |n| usize::from(n.get()))
        } else {
            key_fields
        };
        if key_fields > fields.len() || sort_fields > fields.len() {
            return Err(misuse("sorter key prefix exceeds index key metadata"));
        }
        let type_mask = if sort_fields > 0
            && fields.len() < 13
            && fields.first().is_some_and(|field| {
                field.collation == KeyCollation::IntrinsicBinary
                    && !field.sort.contains(SortFlags::BIG_NULL)
            }) {
            SORTER_TYPE_INTEGER | SORTER_TYPE_TEXT | SORTER_TYPE_REAL
        } else {
            0
        };
        let page_size = u64::from(config.page_size);
        let (min_pma, max_pma) = if config.temp_in_memory {
            (0, 0)
        } else {
            let min = u64::from(config.pma_pages) * page_size;
            let cache_size = if config.cache_size < 0 {
                u64::from(config.cache_size.unsigned_abs()) * 1024
            } else {
                config.cache_size as u64 * page_size
            };
            (min, min.max(cache_size.min(SQLITE_MAX_PMASZ as u64)))
        };
        let mut tasks = Vec::new();
        tasks.try_reserve_exact(worker_count + 1)?;
        tasks.resize_with(worker_count + 1, SortSlot::default);
        let encoding = *encoding;
        Ok(Self {
            cx: Arc::new(SortContext {
                key,
                encoding,
                sort_fields,
                collation,
                vfs,
                mmap_limit: config.mmap_limit,
                page_size: page_size as usize,
                spill: AtomicU64::new(0),
            }),
            list: SorterList::new(
                (!config.temp_in_memory && !config.small_malloc).then_some(page_size as usize),
            )?,
            tasks,
            min_pma,
            max_pma,
            largest_key: 0,
            worker_count,
            previous_worker: worker_count.saturating_sub(1),
            spilled: false,
            type_mask,
            unique_key: Vec::new(),
            phase: SortPhase::Writing,
            spill_counter: config.spill_counter,
        })
    }

    fn flush_pma(&mut self) -> DbResult<()> {
        self.spilled = true;
        let compare = SorterCompare::from_mask(self.type_mask);
        for offset in 0..self.worker_count {
            let index = (self.previous_worker + 1 + offset) % self.worker_count;
            let slot = &mut self.tasks[index];
            if let Some(worker) = &slot.worker {
                if !worker.finished() {
                    continue;
                }
                slot.join()?;
            }
            let mut replacement = take(&mut slot.recycled);
            if replacement.arena.is_none() {
                replacement = SorterList::new(self.list.arena.as_ref().map(Vec::capacity))?;
            }
            let mut list = std::mem::replace(&mut self.list, replacement);
            let mut task = take(&mut slot.task);
            let cx = self.cx.clone();
            slot.worker = Some(Worker::launch(move || {
                let result = task.spill(&cx, &mut list, compare);
                FlushResult { task, list, result }
            })?);
            self.previous_worker = index;
            return Ok(());
        }
        self.tasks[self.worker_count]
            .task
            .spill(&self.cx, &mut self.list, compare)
    }

    fn finish_flushes(&mut self, mut result: DbResult<()>) -> DbResult<()> {
        for slot in self.tasks.iter_mut().rev() {
            let joined = slot.join();
            result = result.and(joined);
        }
        result
    }

    fn make_merge(&mut self) -> DbResult<SortPhase> {
        let compare = SorterCompare::from_mask(self.type_mask);
        let chunk_size = add_size(self.largest_key, 9)?.max(self.max_pma / 2);
        if self.worker_count == 0 {
            let task = take(&mut self.tasks[0].task);
            let (mut engine, mut scratch) =
                MergeBuild::subtask(self.cx.clone(), compare, task, chunk_size, false)?;
            engine.initialize_subtask(&mut scratch)?;
            return Ok(SortPhase::OnDisk(Box::new(engine)));
        }

        let mut root = MergeEngine::new(&self.cx, compare, self.tasks.len())?;
        let mut subtasks: [_; SORTER_MAX_MERGE_COUNT] = std::array::from_fn(|_| None);
        // Prime every level-0 reader on the caller before scratch I/O or merge workers.
        for (index, (slot, prepared)) in self.tasks.iter_mut().zip(&mut subtasks).enumerate() {
            let task = take(&mut slot.task);
            if task.runs == 0 {
                continue;
            }
            let main = index == self.worker_count;
            *prepared = Some(MergeBuild::subtask(
                self.cx.clone(),
                compare,
                task,
                chunk_size,
                main,
            )?);
            allocation_fault()?;
        }
        allocation_fault()?;
        for (index, (prepared, input)) in subtasks.into_iter().zip(&mut root.inputs).enumerate() {
            let Some((mut engine, mut scratch)) = prepared else {
                continue;
            };
            let reader = if index < self.worker_count {
                IncrMerger::threaded(
                    &self.cx,
                    move || {
                        engine.initialize_subtask(&mut scratch)?;
                        Ok(ChunkWork {
                            engine: Box::new(engine),
                            limit: chunk_size,
                        })
                    },
                    true,
                )?
            } else {
                engine.initialize_subtask(&mut scratch)?;
                scratch.incremental(Box::new(engine))?
            };
            *input = Some(MergeInput::Incremental(Box::new(reader)));
        }
        for reader in root.inputs.iter_mut().rev().flatten() {
            reader.advance()?;
        }
        root.initialize()?;
        let mut output = IncrMerger::threaded(
            &self.cx,
            move || {
                Ok(ChunkWork {
                    engine: Box::new(root),
                    limit: chunk_size,
                })
            },
            false,
        )?;
        output.advance()?;
        Ok(SortPhase::Threaded(Box::new(output)))
    }

    fn current(&self) -> Option<&[u8]> {
        match &self.phase {
            SortPhase::InMemory => self.list.current(),
            SortPhase::OnDisk(merge) => merge.current(),
            SortPhase::Threaded(merger) => merger.current(),
            SortPhase::Writing | SortPhase::Failed => None,
        }
    }

    fn clear(&mut self) {
        self.phase = SortPhase::Writing;
        for slot in self.tasks.iter_mut().rev() {
            *slot = SortSlot::default();
        }
        self.list.clear();
        self.unique_key = Vec::new();
        self.spilled = false;
        self.largest_key = 0;
    }
}

fn packed_blob<'a>(record: &'a Mem<'_>) -> DbResult<&'a [u8]> {
    record
        .callback_value()
        .borrowed_blob()
        .ok_or_else(|| misuse("sorter expects a materialized packed record"))
}

struct PackedRow<'a>(&'a [u8]);

impl PayloadReader for PackedRow<'_> {
    fn max_record_size(&self) -> u64 {
        self.0.len() as u64
    }

    fn local_payload(&self) -> &[u8] {
        self.0
    }

    fn read_payload(&self, offset: u32, output: &mut [u8]) -> DbResult<()> {
        let bytes = self
            .0
            .get(offset as usize..)
            .and_then(|bytes| bytes.get(..output.len()))
            .ok_or_else(|| corrupt("sorter payload read out of bounds"))?;
        output.copy_from_slice(bytes);
        Ok(())
    }
}

impl SorterCursor for VdbeSorter {
    fn write(&mut self, record: &Mem<'_>) -> DbResult<()> {
        if !matches!(self.phase, SortPhase::Writing) {
            return Err(misuse("sorter must be reset before writing again"));
        }
        let bytes = packed_blob(record)?;
        let mut packed = PackedFields::new(bytes)?;
        if self.cx.sort_fields > 0 {
            let (serial, _) = packed.field()?;
            self.type_mask &= match serial {
                7 => SORTER_TYPE_REAL,
                1..=6 | 8 | 9 => SORTER_TYPE_INTEGER | SORTER_TYPE_REAL,
                t if t >= 13 && t & 1 != 0 => SORTER_TYPE_TEXT,
                _ => 0,
            };
        }
        let required = bytes
            .len()
            .checked_add(RECORD_OVERHEAD)
            .ok_or_else(too_big)?;
        let on_disk = pma_record_size(bytes)?;
        let flush = self.max_pma != 0
            && if self.list.arena.is_some() {
                !self.list.records.is_empty()
                    && add_size(self.list.memory_used as u64, required as u64)? > self.max_pma
            } else {
                self.list.pma_size > self.max_pma
                    || (self.list.pma_size > self.min_pma && heap_nearly_full())
            };
        if flush {
            if let Err(error) = self.flush_pma() {
                self.phase = SortPhase::Failed;
                return Err(error);
            }
        }
        self.list
            .append(bytes, required, on_disk)
            .inspect_err(|_| self.phase = SortPhase::Failed)?;
        self.largest_key = self.largest_key.max(on_disk);
        Ok(())
    }

    /// `true` means positioned on a row, `false` means EOF.
    fn rewind(&mut self) -> DbResult<bool> {
        if !matches!(self.phase, SortPhase::Writing) {
            return Err(misuse("sorter must be reset before rewinding again"));
        }
        self.phase = SortPhase::Failed;
        self.phase = if self.spilled {
            let result = self.flush_pma();
            self.finish_flushes(result)?;
            self.make_merge()?
        } else {
            self.list.sort(
                &self.cx,
                SorterCompare::from_mask(self.type_mask),
                &mut self.tasks[0].task.unpacked,
            )?;
            SortPhase::InMemory
        };
        Ok(self.current().is_some())
    }

    fn next(&mut self) -> DbResult<bool> {
        let result = match &mut self.phase {
            SortPhase::InMemory => {
                self.list.records.pop();
                Ok(())
            }
            SortPhase::OnDisk(merge) => merge.advance(),
            SortPhase::Threaded(merger) => merger.advance(),
            SortPhase::Writing | SortPhase::Failed => {
                return Err(misuse("sorter is not ready for iteration"));
            }
        };
        if let Err(error) = result {
            self.phase = SortPhase::Failed;
            return Err(error);
        }
        Ok(self.current().is_some())
    }

    fn row_key(&mut self, destination: &mut Mem<'_>) -> DbResult<()> {
        let bytes = self
            .current()
            .ok_or_else(|| misuse("sorter is not positioned on a row"))?;
        let amount = u32::try_from(bytes.len()).map_err(|_| too_big())?;
        // Copy an existing record without applying the current SQL length limit.
        destination.from_btree(&PackedRow(bytes), 0, amount)
    }

    fn reset(&mut self) {
        self.clear();
        self.cx.spill.store(0, Relaxed);
    }

    fn close(self: Box<Self>) -> DbResult<()> {
        drop(self);
        Ok(())
    }
}

impl IndexSorterCursor for VdbeSorter {
    fn compare_prefix(&mut self, probe: &Mem<'_>, fields: NonZeroU16) -> DbResult<Ordering> {
        let KeyInfo::Index { fields: key, .. } = &*self.cx.key else {
            unreachable!()
        };
        let fields = usize::from(fields.get());
        if fields > key.len() {
            return Err(misuse("unique index prefix exceeds key metadata"));
        }
        let mut unpacked = take(&mut self.unique_key);
        let result = (|| {
            let current = self
                .current()
                .ok_or_else(|| misuse("sorter is not positioned on a row"))?;
            self.cx.unpack(current, fields, &mut unpacked)?;
            if unpacked
                .iter()
                .any(|value| matches!(value, Value::Null | Value::NoChange))
            {
                return Ok(Ordering::Less);
            }
            self.cx.compare(packed_blob(probe)?, &unpacked, false)
        })();
        self.unique_key = unpacked;
        result
    }
}

impl Drop for VdbeSorter {
    fn drop(&mut self) {
        self.clear();
        if let Some(counter) = &self.spill_counter {
            counter.fetch_add(self.cx.spill.load(Relaxed), Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{path::Path, time::Duration};

    use core::sqliteint::{FileName, KeyField};
    use core::vdbemem::{ValueLengthLimit, ValueSettings};
    use vfs::os::{Access, FullPath, IoMethods, LockLevel, SyncFlags, VfsFile, IOERR_SHORT_READ};
    use vfs::os_common::{FaultState, Faults};
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    fn binary() -> KeyField {
        KeyField {
            collation: KeyCollation::IntrinsicBinary,
            sort: SortFlags::default(),
        }
    }

    fn key_info(fields: Vec<KeyField>, key_fields: u16) -> Arc<KeyInfo> {
        Arc::new(KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields,
            fields,
        })
    }

    fn config() -> SorterConfig {
        SorterConfig {
            page_size: 512,
            cache_size: 1,
            pma_pages: 1,
            ..SorterConfig::default()
        }
    }

    fn vfs(faults: Arc<Faults>) -> Arc<dyn Vfs> {
        Arc::new(UnixVfs::new(b"sorter-test", LockingStyle::None).with_faults(faults))
    }

    #[derive(Default)]
    struct VfsStats {
        opens: AtomicU64,
        read_failure_thread: Mutex<Option<std::thread::ThreadId>>,
        reader_fetches: AtomicU64,
        max_request: AtomicU64,
        releases: AtomicU64,
    }

    #[derive(Clone, Copy, Default)]
    struct VfsFailures {
        open: Option<u64>,
        read_at: Option<u64>,
        second_reader_fetch: Option<(usize, FetchOverride)>,
        unfetch: bool,
        later_scratch_fetch: bool,
    }

    #[derive(Clone, Copy)]
    enum FetchOverride {
        Error,
        Unmapped,
    }

    struct RecordingVfs {
        inner: Arc<dyn Vfs>,
        stats: Arc<VfsStats>,
        failures: VfsFailures,
    }

    impl Vfs for RecordingVfs {
        fn name(&self) -> &[u8] {
            self.inner.name()
        }

        fn max_pathname(&self) -> usize {
            self.inner.max_pathname()
        }

        fn open(
            &self,
            path: Option<&FileName>,
            flags: OpenFlags,
        ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
            let attempt = self.stats.opens.fetch_add(1, Relaxed) + 1;
            if self.failures.open == Some(attempt) {
                return Err(DbError::new(
                    ResultCode::CANTOPEN,
                    "test sorter scratch open",
                ));
            }
            let (inner, actual) = self.inner.open(path, flags)?;
            Ok((
                Box::new(RecordingFile {
                    inner,
                    stats: self.stats.clone(),
                    failures: self.failures,
                    scratch: attempt == 2,
                    written: false,
                    first_scratch_end: None,
                }),
                actual,
            ))
        }

        fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
            self.inner.access(path, mode)
        }

        fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
            self.inner.full_pathname(path, capacity)
        }

        fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
            self.inner.randomness(output)
        }

        fn sleep(&self, duration: Duration) -> Duration {
            self.inner.sleep(duration)
        }

        fn current_time(&self) -> DbResult<f64> {
            self.inner.current_time()
        }
    }

    struct RecordingFile {
        inner: Box<dyn VfsFile>,
        stats: Arc<VfsStats>,
        failures: VfsFailures,
        scratch: bool,
        written: bool,
        first_scratch_end: Option<usize>,
    }

    impl VfsFile for RecordingFile {
        fn close(self: Box<Self>) -> DbResult<()> {
            self.inner.close()
        }

        fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
            if self.failures.read_at == Some(offset) {
                *self.stats.read_failure_thread.lock().unwrap() = Some(std::thread::current().id());
                return Err(DbError::new(IOERR_READ, "test later level-0 PMA read"));
            }
            self.inner.read(offset, output)
        }

        fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()> {
            self.written = true;
            self.inner.write(offset, input)
        }

        fn truncate(&mut self, size: u64) -> DbResult<()> {
            self.inner.truncate(size)
        }

        fn sync(&mut self, flags: SyncFlags) -> DbResult<()> {
            self.inner.sync(flags)
        }

        fn file_size(&mut self) -> DbResult<u64> {
            self.inner.file_size()
        }

        fn lock(&mut self, level: LockLevel) -> DbResult<()> {
            self.inner.lock(level)
        }

        fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
            self.inner.unlock(level)
        }

        fn check_reserved_lock(&mut self) -> DbResult<bool> {
            self.inner.check_reserved_lock()
        }

        fn io_methods(&self) -> IoMethods {
            self.inner.io_methods()
        }

        fn file_control(&mut self, control: FileControl<'_>) -> DbResult<()> {
            self.inner.file_control(control)
        }

        fn fetch(&mut self, offset: u64, len: usize) -> DbResult<Option<&[u8]>> {
            self.stats.max_request.fetch_max(len as u64, Relaxed);
            if self.failures.later_scratch_fetch && self.scratch && self.written && offset == 0 {
                let first = *self.first_scratch_end.get_or_insert(len);
                if len > first {
                    return Err(DbError::new(IOERR_READ, "later scratch region fetch"));
                }
            }
            if let Some((size, outcome)) = self.failures.second_reader_fetch {
                if offset == 0 && len == size {
                    if self.stats.reader_fetches.fetch_add(1, Relaxed) == 1 {
                        return match outcome {
                            FetchOverride::Error => Err(DbError::new(
                                ResultCode::IOERR_NOMEM,
                                "test second PMA fetch",
                            )),
                            FetchOverride::Unmapped => Ok(None),
                        };
                    }
                    let mapping = self.inner.fetch(offset, len)?;
                    assert!(mapping.is_some(), "first PMA fetch must yield a mapping");
                    return Ok(mapping);
                }
            }
            self.inner.fetch(offset, len)
        }

        fn unfetch(&mut self) -> DbResult<()> {
            self.stats.releases.fetch_add(1, Relaxed);
            self.inner.unfetch()?;
            if self.failures.unfetch {
                return Err(DbError::new(ResultCode::IOERR, "test sorter unfetch error"));
            }
            Ok(())
        }
    }

    fn recording_vfs(failures: VfsFailures) -> (Arc<dyn Vfs>, Arc<VfsStats>) {
        let stats = Arc::<VfsStats>::default();
        let vfs = Arc::new(RecordingVfs {
            inner: vfs(Arc::default()),
            stats: stats.clone(),
            failures,
        });
        (vfs, stats)
    }

    fn packed(fields: &[(u32, &[u8])]) -> Mem<'static> {
        let header_len = 1 + fields
            .iter()
            .map(|(serial, _)| varint_len(u64::from(*serial)))
            .sum::<u8>();
        assert!(header_len < 128);
        let mut bytes = vec![header_len];
        for &(serial, _) in fields {
            let mut varint = [0; 9];
            let len = put_varint(&mut varint, u64::from(serial)).unwrap();
            bytes.extend_from_slice(&varint[..usize::from(len)]);
        }
        for &(serial, data) in fields {
            assert_eq!(data.len(), serial_type_len(serial) as usize);
            bytes.extend_from_slice(data);
        }
        Mem::from_value(Value::Blob(bytes), ValueSettings::default())
    }

    fn sample(key: i8, tag: i8, padding: &[u8]) -> Mem<'static> {
        packed(&[
            (1, &[key as u8]),
            (1, &[tag as u8]),
            (12 + 2 * padding.len() as u32, padding),
        ])
    }

    fn read_all(sorter: &mut VdbeSorter) -> Vec<Vec<u8>> {
        let mut output = Vec::new();
        let mut row = Mem::default();
        let mut more = sorter.rewind().unwrap();
        while more {
            sorter.row_key(&mut row).unwrap();
            output.push(packed_blob(&row).unwrap().to_vec());
            more = sorter.next().unwrap();
        }
        output
    }

    #[test]
    fn empty_then_stable_prefix_and_reset_in_memory() {
        let config = SorterConfig {
            temp_in_memory: true,
            worker_threads: 2,
            ..config()
        };
        let mut sorter = VdbeSorter::new(
            key_info(vec![binary(), binary(), binary()], 2),
            NonZeroU16::new(1),
            config,
            vfs(Arc::default()),
            None,
        )
        .unwrap();
        assert!(!sorter.rewind().unwrap());
        assert!(!sorter.next().unwrap());
        assert_eq!(
            sorter.row_key(&mut Mem::default()).unwrap_err().code,
            ResultCode::MISUSE
        );
        sorter.reset();
        let rows = [
            sample(1, 2, b"first"),
            sample(-1, 4, b"negative"),
            sample(1, 1, b"last"),
        ];
        for row in &rows {
            sorter.write(row).unwrap();
        }
        let expected = [1, 0, 2].map(|i| packed_blob(&rows[i]).unwrap().to_vec());
        assert_eq!(read_all(&mut sorter), expected);
        sorter.reset();
        sorter.write(&rows[0]).unwrap();
        assert_eq!(read_all(&mut sorter), [packed_blob(&rows[0]).unwrap()]);
    }

    #[test]
    fn row_key_copies_existing_record_after_live_length_limit_drops() {
        let mut sorter = VdbeSorter::new(
            key_info(vec![binary(), binary(), binary()], 1),
            None,
            config(),
            vfs(Arc::default()),
            None,
        )
        .unwrap();
        let record = sample(-3, 10, b"blob\0bytes");
        let bytes = packed_blob(&record).unwrap();
        let limit = ValueLengthLimit::new(bytes.len());
        let mut out = Mem::with_connection_length_limit(
            ValueSettings::default(),
            Encoding::Utf8,
            limit.clone(),
        );
        sorter.write(&record).unwrap();
        assert!(sorter.rewind().unwrap());

        limit.set(bytes.len() - 1);
        sorter.row_key(&mut out).unwrap();
        assert_eq!(packed_blob(&out).unwrap(), bytes);
        assert!(out.too_big());
        limit.set(bytes.len());
        assert!(!out.too_big());
    }

    #[test]
    fn numeric_precision_and_unique_comparison_ignore_only_requested_suffix() {
        let mut sorter = VdbeSorter::new(
            key_info(vec![binary(), binary()], 2),
            None,
            config(),
            vfs(Arc::default()),
            None,
        )
        .unwrap();
        let null = packed(&[(0, &[]), (9, &[])]);
        let real = packed(&[(7, &9_007_199_254_740_992_f64.to_be_bytes()), (8, &[])]);
        let int = packed(&[(6, &9_007_199_254_740_993_i64.to_be_bytes()), (9, &[])]);
        let int_other_rowid = packed(&[(6, &9_007_199_254_740_993_i64.to_be_bytes()), (8, &[])]);
        for row in [&int, &real] {
            sorter.write(row).unwrap();
        }
        assert!(sorter.rewind().unwrap());
        assert_eq!(
            sorter.compare_prefix(&int, NonZeroU16::MIN).unwrap(),
            Ordering::Greater
        );
        assert!(sorter.next().unwrap());
        assert_eq!(
            sorter
                .compare_prefix(&int_other_rowid, NonZeroU16::MIN)
                .unwrap(),
            Ordering::Equal
        );
        assert_eq!(
            sorter
                .compare_prefix(&int_other_rowid, NonZeroU16::new(2).unwrap())
                .unwrap(),
            Ordering::Less
        );
        sorter.reset();
        for row in [&int, &null, &real] {
            sorter.write(row).unwrap();
        }
        assert!(sorter.rewind().unwrap());
        assert_eq!(
            sorter.compare_prefix(&null, NonZeroU16::MIN).unwrap(),
            Ordering::Less
        );
    }

    #[test]
    fn named_collation_and_null_placement() {
        let key = key_info(
            vec![KeyField {
                collation: KeyCollation::Named(Box::from(&b"length"[..])),
                sort: SortFlags::BIG_NULL,
            }],
            1,
        );
        let compare: Arc<SorterCollation> = Arc::new(|name, encoding, a, b| {
            assert_eq!(name, b"length");
            assert_eq!(encoding, Encoding::Utf8);
            Ok(a.bytes.len().cmp(&b.bytes.len()))
        });
        let mut sorter =
            VdbeSorter::new(key, None, config(), vfs(Arc::default()), Some(compare)).unwrap();
        let rows = [
            packed(&[(17, b"aa")]),
            packed(&[(0, &[])]),
            packed(&[(15, b"z")]),
        ];
        for row in &rows {
            sorter.write(row).unwrap();
        }
        let expected = [2, 0, 1].map(|i| packed_blob(&rows[i]).unwrap().to_vec());
        assert_eq!(read_all(&mut sorter), expected);
    }

    #[test]
    fn collation_error_during_pma_merge_can_be_reset() {
        let faults = Arc::<Faults>::default();
        let key = key_info(
            vec![KeyField {
                collation: KeyCollation::Named(Box::from(&b"fail"[..])),
                sort: SortFlags::default(),
            }],
            1,
        );
        let compare: Arc<SorterCollation> = Arc::new(|_, _, _, _| {
            Err(DbError::new(ResultCode::INTERRUPT, "collation interrupted"))
        });
        let mut sorter =
            VdbeSorter::new(key, None, config(), vfs(faults.clone()), Some(compare)).unwrap();
        let padding = [0; 700];
        let first = packed(&[(15, b"a"), (1412, &padding)]);
        let second = packed(&[(15, b"b"), (1412, &padding)]);
        // Each key goes into its own PMA, so the first comparison is during rewind.
        sorter.write(&first).unwrap();
        sorter.write(&second).unwrap();
        assert_eq!(sorter.rewind().unwrap_err().code, ResultCode::INTERRUPT);

        sorter.reset();
        assert_eq!(faults.snapshot().open_files, 0);
        sorter.write(&second).unwrap();
        assert_eq!(read_all(&mut sorter), [packed_blob(&second).unwrap()]);
    }

    #[test]
    fn stable_multi_level_merge_preserves_whole_records_and_counts_spills() {
        let faults = Arc::<Faults>::default();
        let spill = Arc::new(AtomicU64::new(0));
        let config = SorterConfig {
            spill_counter: Some(spill.clone()),
            ..config()
        };
        let mut sorter = VdbeSorter::new(
            key_info(vec![binary(), binary(), binary()], 2),
            NonZeroU16::new(1),
            config,
            vfs(faults.clone()),
            None,
        )
        .unwrap();
        let padding = [0x9e; 523];
        let mut expected = Vec::new();
        let mut level_zero_bytes = 0;
        for sequence in 0..270 {
            let key = (sequence * 3 % 7) as i8 - 3;
            let row = sample(key, sequence as i8, &padding[..523 - sequence / 128]);
            let bytes = packed_blob(&row).unwrap();
            let body = bytes.len() as u64 + u64::from(varint_len(bytes.len() as u64));
            level_zero_bytes += body + u64::from(varint_len(body));
            expected.push((key, bytes.to_vec()));
            sorter.write(&row).unwrap();
        }
        expected.sort_by_key(|(key, _)| *key);
        assert_eq!(
            read_all(&mut sorter),
            expected.into_iter().map(|(_, row)| row).collect::<Vec<_>>()
        );
        assert_eq!(spill.load(Relaxed), 0);
        Box::new(sorter).close().unwrap();
        assert!(spill.load(Relaxed) > level_zero_bytes);
        assert_eq!(faults.snapshot().open_files, 0);
    }

    #[test]
    fn threaded_merge_uses_full_key_and_reset_joins_prefetch() {
        let faults = Arc::<Faults>::default();
        let config = SorterConfig {
            worker_threads: 2,
            ..config()
        };
        let mut sorter = VdbeSorter::new(
            key_info(vec![binary(), binary(), binary()], 2),
            NonZeroU16::new(1),
            config,
            vfs(faults.clone()),
            None,
        )
        .unwrap();
        let padding = [0xfe; 809];
        let rows: Vec<_> = (0..83).rev().map(|i| sample(1, i, &padding)).collect();
        for row in &rows {
            sorter.write(row).unwrap();
        }
        let expected = rows
            .iter()
            .rev()
            .map(|row| packed_blob(row).unwrap().to_vec())
            .collect::<Vec<_>>();
        assert_eq!(read_all(&mut sorter), expected);
        sorter.reset();
        for row in &rows {
            sorter.write(row).unwrap();
        }
        assert!(sorter.rewind().unwrap());
        assert!(matches!(sorter.phase, SortPhase::Threaded(_)));
        sorter.reset();
        assert_eq!(faults.snapshot().open_files, 0);
        assert!(!sorter.rewind().unwrap());
    }

    #[test]
    fn pma_varints_cross_pages_and_truncation_is_not_eof() {
        let sorter = VdbeSorter::new(
            key_info(vec![binary()], 1),
            None,
            config(),
            vfs(Arc::default()),
            None,
        )
        .unwrap();
        let file = TempFile::open(&sorter.cx, 0).unwrap();
        let mut writer = PmaWriter::new(&sorter.cx, &file, 511).unwrap();
        writer.varint(u64::MAX);
        writer.varint(20);
        writer.write(b"short");
        let end = writer.finish().unwrap();
        let mut reader = PmaReader::seek(&sorter.cx, file, 511, end, None, |_| Ok(None)).unwrap();
        assert_eq!(reader.varint().unwrap(), u64::MAX);
        assert_eq!(reader.advance().unwrap_err().code, ResultCode::CORRUPT);
        assert!(reader.current().is_none());
    }

    #[test]
    fn pma_reader_preserves_vfs_short_read_error() {
        let faults = Arc::<Faults>::default();
        let sorter = VdbeSorter::new(
            key_info(vec![binary()], 1),
            None,
            config(),
            vfs(faults.clone()),
            None,
        )
        .unwrap();
        let file = TempFile::open(&sorter.cx, 0).unwrap();
        let mut writer = PmaWriter::new(&sorter.cx, &file, 0).unwrap();
        writer.record(&[0x5a; 512]);
        let end = writer.finish().unwrap();
        file.lock().unwrap().truncate(end - 1).unwrap();

        let mut reader = PmaReader::seek(&sorter.cx, file, 0, end, None, |_| Ok(None)).unwrap();
        assert_eq!(reader.advance().unwrap_err().code, IOERR_SHORT_READ);
        assert!(reader.current().is_none());
        drop(reader);
        assert_eq!(faults.snapshot().open_files, 0);
    }

    #[test]
    fn later_level_zero_read_fails_before_scratch_open_on_rewind() {
        let row = sample(1, 2, &[0; 600]);
        let body = pma_record_size(packed_blob(&row).unwrap()).unwrap();
        let run_size = body + u64::from(varint_len(body));
        for (worker_threads, file_count) in [(0, 1), (1, 1), (1, 2)] {
            let (vfs, stats) = recording_vfs(VfsFailures {
                open: Some(file_count + 1),
                read_at: Some(SORTER_MAX_MERGE_COUNT as u64 * run_size),
                ..VfsFailures::default()
            });
            let mut sorter = VdbeSorter::new(
                key_info(vec![binary()], 1),
                None,
                SorterConfig {
                    worker_threads,
                    mmap_limit: 0,
                    ..config()
                },
                vfs,
                None,
            )
            .unwrap();
            if file_count == 2 {
                // Prime an earlier subtask too, so a merge worker could start
                // before the later subtask's read fails.
                sorter.write(&row).unwrap();
                sorter.flush_pma().unwrap();
                sorter.finish_flushes(Ok(())).unwrap();
            }
            for _ in 0..=SORTER_MAX_MERGE_COUNT {
                sorter.write(&row).unwrap();
                if file_count == 2 {
                    let compare = SorterCompare::from_mask(sorter.type_mask);
                    sorter.tasks[1]
                        .task
                        .spill(&sorter.cx, &mut sorter.list, compare)
                        .unwrap();
                } else {
                    // Keep every run in the same subtask even with a flush worker.
                    sorter.finish_flushes(Ok(())).unwrap();
                }
            }
            if file_count == 2 {
                sorter.write(&row).unwrap();
            }

            assert_eq!(
                sorter.rewind().unwrap_err(),
                DbError::new(IOERR_READ, "test later level-0 PMA read")
            );
            assert_eq!(stats.opens.load(Relaxed), file_count);
            assert_eq!(
                *stats.read_failure_thread.lock().unwrap(),
                Some(std::thread::current().id())
            );
        }
    }

    #[test]
    fn incremental_merge_does_not_treat_an_oversized_key_as_eof() {
        let sorter = VdbeSorter::new(
            key_info(vec![binary()], 1),
            None,
            config(),
            vfs(Arc::default()),
            None,
        )
        .unwrap();
        let cx = &sorter.cx;
        let first = packed(&[(1026, &[0; 507])]);
        let oversized = packed(&[(1212, &[0; 600])]);
        let first = packed_blob(&first).unwrap();
        let source = TempFile::open(cx, 0).unwrap();
        let mut writer = PmaWriter::new(cx, &source, 0).unwrap();
        writer.record(first);
        writer.record(packed_blob(&oversized).unwrap());
        let end = writer.finish().unwrap();
        let mut reader = PmaReader::seek(cx, source, 0, end, None, |_| Ok(None)).unwrap();
        reader.advance().unwrap();
        let mut engine = MergeEngine::new(cx, SorterCompare::General, 1).unwrap();
        engine.inputs[0] = Some(MergeInput::Pma(reader));
        engine.initialize().unwrap();
        let mut merge = IncrMerger::inline(
            ChunkWork {
                engine: Box::new(engine),
                limit: cx.page_size as u64,
            },
            TempFile::open(cx, 0).unwrap(),
            0,
        );

        merge.advance().unwrap();
        assert_eq!(merge.current(), Some(first));
        assert_eq!(merge.advance().unwrap_err().code, ResultCode::CORRUPT);
    }

    #[test]
    fn sorter_spill_preserves_temp_open_allocation_errors() {
        for (malloc_pending, expected) in [(1, ResultCode::NOMEM), (2, ResultCode::IOERR_NOMEM)] {
            let faults = Arc::new(Faults::new(FaultState {
                malloc_pending,
                ..FaultState::default()
            }));
            let config = SorterConfig {
                worker_threads: 0,
                ..config()
            };
            let mut sorter = VdbeSorter::new(
                key_info(vec![binary()], 1),
                None,
                config,
                vfs(faults.clone()),
                None,
            )
            .unwrap();
            let row = packed(&[(1412, &[0; 700])]);
            sorter.write(&row).unwrap();
            assert_eq!(sorter.write(&row).unwrap_err().code, expected);
            assert_eq!(faults.snapshot().open_files, 0);

            sorter.reset();
            sorter.write(&row).unwrap();
            sorter.write(&row).unwrap();
            assert_eq!(read_all(&mut sorter), [packed_blob(&row).unwrap(); 2]);
            drop(sorter);
            assert_eq!(faults.snapshot().open_files, 0);
        }
    }

    #[test]
    fn second_level_zero_fetch_can_fail_or_fall_back_despite_a_snapshot() {
        let row = sample(1, 2, &[0; 600]);
        let body = pma_record_size(packed_blob(&row).unwrap()).unwrap();
        let run_size = body + u64::from(varint_len(body));
        // Spill hints reserve nine bytes for the length, so only reader fetches
        // request exactly the final file length.
        for (outcome, read_at, expected) in [
            (
                FetchOverride::Error,
                None,
                DbError::new(ResultCode::IOERR_NOMEM, "test second PMA fetch"),
            ),
            (
                FetchOverride::Unmapped,
                Some(run_size),
                DbError::new(IOERR_READ, "test later level-0 PMA read"),
            ),
        ] {
            let (vfs, stats) = recording_vfs(VfsFailures {
                second_reader_fetch: Some((2 * run_size as usize, outcome)),
                read_at,
                ..VfsFailures::default()
            });
            let mut sorter = VdbeSorter::new(
                key_info(vec![binary()], 1),
                None,
                SorterConfig {
                    mmap_limit: 1 << 20,
                    ..config()
                },
                vfs,
                None,
            )
            .unwrap();
            sorter.write(&row).unwrap();
            sorter.write(&row).unwrap();

            assert_eq!(sorter.rewind().unwrap_err(), expected);
            assert_eq!(stats.reader_fetches.load(Relaxed), 2);
        }
    }

    #[test]
    fn mapped_runs_ignore_unfetch_errors_without_extra_spill_writes() {
        let spill = Arc::new(AtomicU64::new(0));
        let (vfs, fetches) = recording_vfs(VfsFailures {
            unfetch: true,
            ..VfsFailures::default()
        });
        let config = SorterConfig {
            small_malloc: true,
            mmap_limit: 1 << 20,
            spill_counter: Some(spill.clone()),
            ..config()
        };
        let mut sorter = VdbeSorter::new(
            key_info(vec![binary(), binary(), binary()], 2),
            None,
            config,
            vfs,
            None,
        )
        .unwrap();
        let padding = [0xfe; 600];
        let rows = [
            sample(1, 2, &padding),
            sample(-1, 1, &padding),
            sample(1, 0, &padding),
        ];
        let mut written = 0;
        for row in &rows {
            sorter.write(row).unwrap();
            let len = packed_blob(row).unwrap().len() as u64;
            let body = len + u64::from(varint_len(len));
            written += body + u64::from(varint_len(body));
        }
        assert!(sorter.rewind().unwrap());
        assert!(fetches.releases.load(Relaxed) > 0);
        let SortPhase::OnDisk(engine) = &sorter.phase else {
            panic!("oversized rows should have produced three PMAs");
        };
        let snapshots: Vec<_> = engine
            .inputs
            .iter()
            .flatten()
            .map(|reader| match reader {
                MergeInput::Pma(reader) => &reader.mapping.as_ref().unwrap().1,
                _ => panic!("three PMAs should not require an incremental merge"),
            })
            .collect();
        assert_eq!(snapshots.len(), 3);
        assert!(snapshots[1..]
            .iter()
            .all(|map| Arc::ptr_eq(snapshots[0], map)));

        let mut out = Mem::default();
        for i in [1, 2, 0] {
            sorter.row_key(&mut out).unwrap();
            assert_eq!(packed_blob(&out).unwrap(), packed_blob(&rows[i]).unwrap());
            assert_eq!(sorter.next().unwrap(), i != 0);
        }
        Box::new(sorter).close().unwrap();
        assert_eq!(spill.load(Relaxed), written);
    }

    #[test]
    fn multi_level_merge_fetches_later_scratch_regions_from_offset_zero() {
        let (vfs, _) = recording_vfs(VfsFailures {
            later_scratch_fetch: true,
            ..Default::default()
        });
        let mut sorter = VdbeSorter::new(
            key_info(vec![binary(), binary(), binary()], 1),
            None,
            SorterConfig {
                small_malloc: true,
                mmap_limit: 1 << 20,
                ..config()
            },
            vfs,
            None,
        )
        .unwrap();
        let padding = [0x6a; 600];
        for key in (0..35).rev() {
            sorter.write(&sample(key, 0, &padding)).unwrap();
        }
        assert!(sorter.tasks[0].task.runs > SORTER_MAX_MERGE_COUNT);
        assert_eq!(
            sorter.rewind(),
            Err(DbError::new(IOERR_READ, "later scratch region fetch"))
        );
    }

    #[test]
    fn large_mmap_limit_bounds_prefetch_but_not_reader_fetch() {
        let (vfs, fetches) = recording_vfs(VfsFailures::default());
        let config = SorterConfig {
            mmap_limit: 1 << 30,
            ..config()
        };
        let mut sorter = VdbeSorter::new(
            key_info(vec![binary(), binary(), binary()], 1),
            None,
            config,
            vfs,
            None,
        )
        .unwrap();
        let padding = [0x5a; 8192];
        let rows: Vec<_> = (0..12).map(|key| sample(key, 0, &padding)).collect();
        for row in rows.iter().rev() {
            sorter.write(row).unwrap();
        }
        let task = &sorter.tasks[0].task;
        assert!(task.runs > 1 && task.file.as_ref().unwrap().end > MAX_PMA_FETCH);
        let prefetch = fetches.max_request.load(Relaxed);
        assert!((1..=MAX_PMA_FETCH).contains(&prefetch));
        let expected = rows
            .iter()
            .map(|row| packed_blob(row).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(read_all(&mut sorter), expected);
        assert!(fetches.max_request.load(Relaxed) > MAX_PMA_FETCH);
    }

    #[test]
    fn propagates_disk_full_from_level_zero_and_can_reset() {
        for worker_threads in [0, 1] {
            let faults = Arc::new(Faults::new(FaultState {
                disk_full_pending: 1,
                ..FaultState::default()
            }));
            let config = SorterConfig {
                worker_threads,
                ..config()
            };
            let mut sorter = VdbeSorter::new(
                key_info(vec![binary()], 1),
                None,
                config,
                vfs(faults.clone()),
                None,
            )
            .unwrap();
            let padding = [0; 700];
            let row = packed(&[(1412, &padding)]);
            sorter.write(&row).unwrap();
            let error = sorter
                .write(&row)
                .and_then(|()| sorter.rewind())
                .unwrap_err();
            assert_eq!(error.code, ResultCode::FULL);
            sorter.reset();
            assert_eq!(faults.snapshot().open_files, 0);
            sorter.write(&row).unwrap();
            assert_eq!(read_all(&mut sorter), [packed_blob(&row).unwrap()]);
        }
    }
}
