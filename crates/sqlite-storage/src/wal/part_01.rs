//! On-disk WAL and native-endian WAL-index implementation.

use super::{
    checkpoint_sync_flags, wal_sync_flags, ExclusiveMode, Wal, WalCloseMode, WalFrame,
    WalSavepoint, WalUndoPage,
};
use crate::pager::{lock_database_file, Pgno};
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::random::sqlite3_randomness;
use core::sqliteint::{
    BusyHandler, CheckpointFrames, CheckpointMode, CheckpointOutcome, DbError, DbResult, FileName,
    InterruptFlag, ResultCode,
};
use std::ffi::OsStr;
use std::num::NonZeroU32;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::Duration;
use vfs::os::{
    os_delete, os_open, os_open_with_pager_names, FileControl, LockLevel, OpenFlags, OsFile, PagerOpenNames, ShmLock, ShmMapping, SyncFlags,
    Vfs, VfsEntropy, IOERR_LOCK, IOERR_SHMMAP, IOERR_SHORT_READ, WAL_LOCK_COUNT,
};
use vfs::os_unix::part_02::READONLY_CANTINIT;

const WAL_MAX_VERSION: u32 = 3_007_000;
const WALINDEX_MAX_VERSION: u32 = 3_007_000;
const WAL_MAGIC: u32 = 0x377f_0682;
const WAL_HDRSIZE: usize = 32;
const WAL_FRAME_HDRSIZE: usize = 24;
const INDEX_HEADER_COPY: usize = 48;
const INDEX_INITIALIZED: usize = 12;
const BACKFILL: usize = INDEX_HEADER_COPY * 2;
const READ_MARKS: usize = BACKFILL + 4;
const WAL_WRITE_LOCK: usize = 0;
const WAL_CKPT_LOCK: usize = 1;
const WAL_RECOVER_LOCK: usize = 2;
const WAL_ALL_BUT_WRITE: usize = WAL_CKPT_LOCK;
const WAL_NREADER: usize = WAL_LOCK_COUNT - read_lock(0);
const WALINDEX_LOCK_OFFSET: usize = READ_MARKS + WAL_NREADER * 4;
const BACKFILL_ATTEMPTED: usize = WALINDEX_LOCK_OFFSET + WAL_LOCK_COUNT;
const WALINDEX_HDR_SIZE: usize = BACKFILL_ATTEMPTED + 8;
const HASHTABLE_NPAGE: usize = 4096;
const HASHTABLE_NPAGE_ONE: usize = HASHTABLE_NPAGE - WALINDEX_HDR_SIZE / 4;
const HASHTABLE_NSLOT: usize = HASHTABLE_NPAGE * 2;
const HASHTABLE_HASH_1: u32 = 383;
const HASH_OFFSET: usize = HASHTABLE_NPAGE * 4;
const WALINDEX_PGSZ: usize = HASH_OFFSET + HASHTABLE_NSLOT * 2;
const READMARK_NOT_USED: u32 = u32::MAX;
const WAL_RETRY_PROTOCOL_LIMIT: u64 = 100;
const READONLY_RECOVERY: ResultCode = ResultCode(8 | (1 << 8));
const BUSY_RECOVERY: ResultCode = ResultCode(5 | (1 << 8));
const BUSY_SNAPSHOT: ResultCode = ResultCode(5 | (2 << 8));
const NOTICE_RECOVER_WAL: ResultCode = ResultCode(27 | (1 << 8));
const IOCAP_SEQUENTIAL: u32 = 0x400;
const IOCAP_POWERSAFE_OVERWRITE: u32 = 0x1000;
const FCNTL_SIZE_HINT: i32 = 5;
const FCNTL_PERSIST_WAL: i32 = 10;
const FCNTL_CKPT_DONE: i32 = 37;
const FCNTL_CKPT_START: i32 = 39;

const fn read_lock(reader: usize) -> usize {
    3 + reader
}

fn frame_offset(frame: u32, page_size: usize) -> u64 {
    WAL_HDRSIZE as u64 + u64::from(frame - 1) * (page_size + WAL_FRAME_HDRSIZE) as u64
}

fn next_frame(frame: u32) -> DbResult<u32> {
    // The all-ones value is reserved for an unused reader mark.
    frame
        .checked_add(1)
        .filter(|&next| next != READMARK_NOT_USED)
        .ok_or_else(|| DbError::new(ResultCode::FULL, "WAL frame limit reached"))
}

fn valid_page_size(size: usize) -> bool {
    (512..=65_536).contains(&size) && size.is_power_of_two()
}

fn encode_page_size(size: usize) -> u16 {
    ((size & 0xff00) | (size >> 16)) as u16
}

fn be_word(bytes: &[u8], offset: usize) -> u32 {
    u32::from_be_bytes(bytes[offset..offset + 4].try_into().expect("WAL word"))
}

fn ne_word(bytes: &[u8], offset: usize) -> u32 {
    u32::from_ne_bytes(
        bytes[offset..offset + 4]
            .try_into()
            .expect("WAL-index word"),
    )
}

fn put_word(bytes: &mut [u8], offset: usize, word: [u8; 4]) {
    bytes[offset..offset + 4].copy_from_slice(&word);
}

fn checksum(bytes: &[u8], big_endian: bool, [mut a, mut b]: [u32; 2]) -> [u32; 2] {
    debug_assert!(!bytes.is_empty() && bytes.len().is_multiple_of(8));
    let word = if big_endian {
        u32::from_be_bytes
    } else {
        u32::from_le_bytes
    };
    for [a0, a1, a2, a3, b0, b1, b2, b3] in bytes.as_chunks::<8>().0 {
        a = a.wrapping_add(word([*a0, *a1, *a2, *a3])).wrapping_add(b);
        b = b.wrapping_add(word([*b0, *b1, *b2, *b3])).wrapping_add(a);
    }
    [a, b]
}

const NATIVE_BIG_ENDIAN: bool = cfg!(target_endian = "big");

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct WalIndexHdr {
    version: u32,
    unused: u32,
    change: u32,
    initialized: u8,
    big_endian: u8,
    size: u16,
    max_frame: u32,
    pages: Pgno,
    frame_checksum: [u32; 2],
    salt: [u8; 8],
    checksum: [u32; 2],
}

impl WalIndexHdr {
    fn page_size(self) -> usize {
        usize::from(self.size & 0xfe00) + (usize::from(self.size & 1) << 16)
    }

    fn encode(self) -> [u8; INDEX_HEADER_COPY] {
        let mut bytes = [0; INDEX_HEADER_COPY];
        put_word(&mut bytes, 0, self.version.to_ne_bytes());
        put_word(&mut bytes, 4, self.unused.to_ne_bytes());
        put_word(&mut bytes, 8, self.change.to_ne_bytes());
        bytes[12] = self.initialized;
        bytes[13] = self.big_endian;
        bytes[14..16].copy_from_slice(&self.size.to_ne_bytes());
        put_word(&mut bytes, 16, self.max_frame.to_ne_bytes());
        put_word(&mut bytes, 20, self.pages.to_ne_bytes());
        put_word(&mut bytes, 24, self.frame_checksum[0].to_ne_bytes());
        put_word(&mut bytes, 28, self.frame_checksum[1].to_ne_bytes());
        bytes[32..40].copy_from_slice(&self.salt);
        put_word(&mut bytes, 40, self.checksum[0].to_ne_bytes());
        put_word(&mut bytes, 44, self.checksum[1].to_ne_bytes());
        bytes
    }

    fn decode(bytes: [u8; INDEX_HEADER_COPY]) -> Self {
        Self {
            version: ne_word(&bytes, 0),
            unused: ne_word(&bytes, 4),
            change: ne_word(&bytes, 8),
            initialized: bytes[12],
            big_endian: bytes[13],
            size: u16::from_ne_bytes([bytes[14], bytes[15]]),
            max_frame: ne_word(&bytes, 16),
            pages: ne_word(&bytes, 20),
            frame_checksum: [ne_word(&bytes, 24), ne_word(&bytes, 28)],
            salt: bytes[32..40].try_into().expect("WAL salt"),
            checksum: [ne_word(&bytes, 40), ne_word(&bytes, 44)],
        }
    }

    fn frame_checksum(self, header: &[u8], data: &[u8]) -> [u32; 2] {
        let big_endian = self.big_endian != 0;
        let start = checksum(&header[..8], big_endian, self.frame_checksum);
        checksum(data, big_endian, start)
    }

    fn encode_frame(
        &mut self,
        page: Pgno,
        pages: Pgno,
        data: &[u8],
        defer_checksum: bool,
    ) -> [u8; WAL_FRAME_HDRSIZE] {
        let mut bytes = [0; WAL_FRAME_HDRSIZE];
        put_word(&mut bytes, 0, page.to_be_bytes());
        put_word(&mut bytes, 4, pages.to_be_bytes());
        if !defer_checksum {
            bytes[8..16].copy_from_slice(&self.salt);
            self.frame_checksum = self.frame_checksum(&bytes, data);
            put_word(&mut bytes, 16, self.frame_checksum[0].to_be_bytes());
            put_word(&mut bytes, 20, self.frame_checksum[1].to_be_bytes());
        }
        bytes
    }

    fn decode_frame(&mut self, bytes: &[u8]) -> Option<(Pgno, Pgno)> {
        let page = be_word(bytes, 0);
        let data = &bytes[WAL_FRAME_HDRSIZE..];
        if bytes[8..16] != self.salt || page == 0 || data.is_empty() {
            return None;
        }
        self.frame_checksum = self.frame_checksum(bytes, data);
        (self.frame_checksum == [be_word(bytes, 16), be_word(bytes, 20)])
            .then(|| (page, be_word(bytes, 4)))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Locking {
    Normal,
    Exclusive,
    Heap,
}

enum IndexPage<'a> {
    Heap(&'a mut [u8]),
    Shared(ShmMapping<'a>),
}

impl IndexPage<'_> {
    fn read(&self, offset: usize, bytes: &mut [u8]) -> DbResult<()> {
        match self {
            Self::Heap(page) => bytes.copy_from_slice(&page[offset..offset + bytes.len()]),
            Self::Shared(ShmMapping::ReadOnly(region)) => return region.read(offset, bytes),
            Self::Shared(ShmMapping::ReadWrite(region)) => return region.read(offset, bytes),
            Self::Shared(_) => return Err(missing_index()),
        }
        Ok(())
    }

    fn write(&mut self, offset: usize, bytes: &[u8]) -> DbResult<()> {
        match self {
            Self::Heap(page) => page[offset..offset + bytes.len()].copy_from_slice(bytes),
            Self::Shared(ShmMapping::ReadWrite(region)) => return region.write(offset, bytes),
            Self::Shared(ShmMapping::ReadOnly(_)) => return Err(readonly_wal()),
            Self::Shared(_) => return Err(missing_index()),
        }
        Ok(())
    }

    fn word(&self, offset: usize) -> DbResult<u32> {
        let mut bytes = [0; 4];
        self.read(offset, &mut bytes)?;
        Ok(u32::from_ne_bytes(bytes))
    }

    fn slot(&self, key: usize) -> DbResult<u16> {
        let mut bytes = [0; 2];
        self.read(HASH_OFFSET + key * 2, &mut bytes)?;
        Ok(u16::from_ne_bytes(bytes))
    }
}

struct WalHashLoc {
    zero: u32,
    pages_offset: usize,
    capacity: usize,
}

impl WalHashLoc {
    fn number(frame: u32) -> u32 {
        let frame = frame.saturating_sub(1) as usize;
        ((frame + HASHTABLE_NPAGE - HASHTABLE_NPAGE_ONE) / HASHTABLE_NPAGE) as u32
    }

    fn new(block: u32) -> Self {
        if block == 0 {
            Self {
                zero: 0,
                pages_offset: WALINDEX_HDR_SIZE,
                capacity: HASHTABLE_NPAGE_ONE,
            }
        } else {
            Self {
                zero: HASHTABLE_NPAGE_ONE as u32 + (block - 1) * HASHTABLE_NPAGE as u32,
                pages_offset: 0,
                capacity: HASHTABLE_NPAGE,
            }
        }
    }

    fn page_offset(&self, slot: usize) -> usize {
        self.pages_offset + (slot - 1) * 4
    }

    fn append(&self, index: &mut IndexPage<'_>, slot: usize, page: Pgno) -> DbResult<()> {
        let mut key = wal_hash(page);
        for _ in 0..=slot {
            if index.slot(key)? == 0 {
                index.write(self.page_offset(slot), &page.to_ne_bytes())?;
                return index.write(HASH_OFFSET + 2 * key, &(slot as u16).to_ne_bytes());
            }
            key = wal_next_hash(key);
        }
        Err(DbError::new(
            ResultCode::CORRUPT,
            "WAL-index hash table has no free slot",
        ))
    }
}

fn wal_hash(page: Pgno) -> usize {
    (page.wrapping_mul(HASHTABLE_HASH_1) as usize) & (HASHTABLE_NSLOT - 1)
}

fn wal_next_hash(key: usize) -> usize {
    (key + 1) & (HASHTABLE_NSLOT - 1)
}

fn zeroed<T: Copy + Default>(size: usize) -> DbResult<Vec<T>> {
    let mut values = Vec::new();
    values.try_reserve_exact(size)?;
    values.resize(size, T::default());
    Ok(values)
}

fn missing_index() -> DbError {
    DbError::new(IOERR_SHMMAP, "required WAL-index region is missing")
}

fn readonly_wal() -> DbError {
    DbError::new(ResultCode::READONLY, "WAL or WAL-index is read-only")
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn db_file(db: &Mutex<OsFile>) -> DbResult<MutexGuard<'_, OsFile>> {
    lock_database_file(db).map_err(|error| {
        if error.code == IOERR_LOCK {
            DbError::new(ResultCode::IOERR, "WAL database file lock is poisoned")
        } else {
            error
        }
    })
}

enum ReadAttempt {
    Ready,
    Retry,
}

/// A WAL connection over an already open, locked database file.
///
/// `Wal::open` receives the WAL filename, including the `-wal` suffix.
pub struct WriteAheadLog {
    vfs: Arc<dyn Vfs>,
    db: Arc<Mutex<OsFile>>,
    file: OsFile,
    name: Box<[u8]>,
    header: WalIndexHdr,
    rollback_header: Option<WalIndexHdr>,
    unpublished_commit: bool,
    private_index: Vec<Vec<u8>>,
    locking: Locking,
    reader: Option<usize>,
    writer: bool,
    checkpointer: bool,
    pending_unlocks: [Option<(usize, ShmLock)>; WAL_LOCK_COUNT],
    file_readonly: bool,
    shm_readonly: bool,
    unreliable: bool,
    shared_index_mapped: bool,
    index_closed: bool,
    sync_header: bool,
    pad_to_sector: bool,
    truncate_on_commit: bool,
    journal_size_limit: i64,
    page_size: usize,
    min_frame: u32,
    rewrite_from: Option<u32>,
    sequence: u32,
    on_commit: u32,
}

impl WriteAheadLog {
    fn with_index<T>(
        &mut self,
        block: u32,
        extend: bool,
        f: impl FnOnce(&mut IndexPage<'_>) -> DbResult<T>,
    ) -> DbResult<Option<T>> {
        if self.locking == Locking::Heap || self.unreliable {
            let block = block as usize;
            if block >= self.private_index.len() {
                if !extend {
                    return Ok(None);
                }
                self.private_index
                    .try_reserve(block + 1 - self.private_index.len())?;
                self.private_index.resize_with(block + 1, Vec::new);
            }
            let page = &mut self.private_index[block];
            if page.is_empty() {
                if !extend {
                    return Ok(None);
                }
                *page = zeroed(WALINDEX_PGSZ)?;
            }
            return f(&mut IndexPage::Heap(page)).map(Some);
        }
        let mut db = db_file(&self.db)?;
        let mapping = db.shm_map(block, WALINDEX_PGSZ, extend);
        match mapping {
            Err(error) => {
                if error.code == READONLY_CANTINIT {
                    self.shm_readonly = true;
                }
                Err(error)
            }
            Ok(ShmMapping::Unmapped) => Ok(None),
            Ok(ShmMapping::ReadOnlyUnmapped) => {
                self.shm_readonly = true;
                Ok(None)
            }
            Ok(mapping) => {
                if matches!(mapping, ShmMapping::ReadOnly(_)) {
                    self.shm_readonly = true;
                }
                if block == 0 {
                    self.shared_index_mapped = true;
                }
                f(&mut IndexPage::Shared(mapping)).map(Some)
            }
        }
    }

    fn index_read<const N: usize>(&mut self, block: u32, offset: usize) -> DbResult<[u8; N]> {
        self.with_index(block, false, |page| {
            let mut bytes = [0; N];
            page.read(offset, &mut bytes)?;
            Ok(bytes)
        })?
        .ok_or_else(missing_index)
    }

    fn index_write(&mut self, block: u32, offset: usize, bytes: &[u8]) -> DbResult<()> {
        let extend = self.writer;
        self.with_index(block, extend, |page| page.write(offset, bytes))?
            .ok_or_else(missing_index)
    }

    fn index_word(&mut self, offset: usize) -> DbResult<u32> {
        self.index_read(0, offset).map(u32::from_ne_bytes)
    }

    fn put_index_word(&mut self, offset: usize, value: u32) -> DbResult<()> {
        self.index_write(0, offset, &value.to_ne_bytes())
    }

    fn read_mark(&mut self, reader: usize) -> DbResult<u32> {
        self.index_word(READ_MARKS + 4 * reader)
    }

    fn set_read_mark(&mut self, reader: usize, mark: u32) -> DbResult<()> {
        self.put_index_word(READ_MARKS + 4 * reader, mark)
    }

    fn barrier(&self) -> DbResult<()> {
        if self.locking != Locking::Heap && !self.unreliable {
            db_file(&self.db)?.shm_barrier()?;
        }
        Ok(())
    }

    fn lock(&self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
        if self.locking == Locking::Normal {
            db_file(&self.db)?.shm_lock(slot, count, lock)?;
        }
        Ok(())
    }

    fn lock_exclusive(&self, slot: usize, count: usize) -> DbResult<()> {
        self.lock(slot, count, ShmLock::LockExclusive)
    }

    fn unlock_exclusive(&mut self, slot: usize, count: usize) -> DbResult<()> {
        self.release_lock(slot, count, ShmLock::UnlockExclusive)
    }

    fn lock_shared(&self, slot: usize) -> DbResult<()> {
        self.lock(slot, 1, ShmLock::LockShared)
    }

    fn unlock_shared(&mut self, slot: usize) -> DbResult<()> {
        self.release_lock(slot, 1, ShmLock::UnlockShared)
    }

    fn release_lock(&mut self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
        debug_assert!(self.pending_unlocks[slot].is_none());
        let result = self.lock(slot, count, lock);
        if result.is_err() {
            // A failed VFS unlock leaves the slot owned by this attachment.
            self.pending_unlocks[slot] = Some((count, lock));
        }
        result
    }

    fn retry_unlocks(&mut self) -> DbResult<()> {
        let mut result = Ok(());
        for slot in 0..WAL_LOCK_COUNT {
            if let Some((count, lock)) = self.pending_unlocks[slot] {
                let release = self.lock(slot, count, lock);
                if release.is_ok() {
                    self.pending_unlocks[slot] = None;
                }
                result = result.and(release);
            }
        }
        result
    }

    fn invalidate_index_header(&mut self) -> DbResult<()> {
        // Metadata and hash writes can fail; keep copy 0 invalid until they finish.
        self.index_write(0, INDEX_INITIALIZED, &[0])?;
        self.barrier()
    }

    fn write_index_header(
        &mut self,
        mut header: WalIndexHdr,
        new_generation: bool,
    ) -> DbResult<()> {
        debug_assert!(self.writer);
        header.initialized = 1;
        header.version = WALINDEX_MAX_VERSION;
        let mut bytes = header.encode();
        header.checksum = checksum(&bytes[..40], NATIVE_BIG_ENDIAN, [0; 2]);
        put_word(&mut bytes, 40, header.checksum[0].to_ne_bytes());
        put_word(&mut bytes, 44, header.checksum[1].to_ne_bytes());
        // Readers load copy 0 before copy 1, with a barrier in between.
        self.index_write(0, INDEX_HEADER_COPY, &bytes)?;
        self.barrier()?;
        if new_generation {
            // Even a partial write of copy 0 must not make it live.
            bytes[INDEX_INITIALIZED] = 0;
            self.index_write(0, 0, &bytes)?;
            self.barrier()?;
            self.index_write(0, INDEX_INITIALIZED, &[1])?;
        } else {
            self.index_write(0, 0, &bytes)?;
        }
        self.header = header;
        if let Some(rollback) = &mut self.rollback_header {
            *rollback = header;
        }
        Ok(())
    }

    fn try_index_header(&mut self, changed: &mut bool) -> DbResult<bool> {
        let Some(first) = self.with_index(0, self.writer, |page| {
            let mut bytes = [0; INDEX_HEADER_COPY];
            page.read(0, &mut bytes)?;
            Ok(bytes)
        })?
        else {
            return Ok(false);
        };
        self.barrier()?;
        let second = self.index_read(0, INDEX_HEADER_COPY)?;
        if first != second || first[INDEX_INITIALIZED] == 0 {
            return Ok(false);
        }
        let header = WalIndexHdr::decode(first);
        if header.checksum != checksum(&first[..40], NATIVE_BIG_ENDIAN, [0; 2]) {
            return Ok(false);
        }
        if header.version != WALINDEX_MAX_VERSION {
            return Err(DbError::new(
                ResultCode::CANTOPEN,
                "unsupported WAL-index version",
            ));
        }
        if header.max_frame != 0
            && (!valid_page_size(header.page_size()) || header.max_frame == READMARK_NOT_USED)
        {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "invalid WAL-index header",
            ));
        }
        if self.header != header {
            self.header = header;
            self.page_size = header.page_size();
            *changed = true;
        }
        Ok(true)
    }

    fn live_header(&mut self) -> DbResult<WalIndexHdr> {
        self.index_read(0, 0).map(WalIndexHdr::decode)
    }

    fn append_index(&mut self, frame: u32, page: Pgno) -> DbResult<()> {
        let block = WalHashLoc::number(frame);
        let loc = WalHashLoc::new(block);
        let slot = (frame - loc.zero) as usize;
        if slot == 1 {
            let empty = [0; WALINDEX_PGSZ];
            self.index_write(block, loc.pages_offset, &empty[loc.pages_offset..])?;
        } else if u32::from_ne_bytes(self.index_read(block, loc.page_offset(slot))?) != 0 {
            self.cleanup_hash()?;
        }
        self.with_index(block, true, |index| loc.append(index, slot, page))?
            .ok_or_else(missing_index)
    }

    fn cleanup_hash(&mut self) -> DbResult<()> {
        let frame = self.header.max_frame;
        if frame == 0 {
            return Ok(());
        }
        let block = WalHashLoc::number(frame);
        let loc = WalHashLoc::new(block);
        let limit = (frame - loc.zero) as usize;
        self.with_index(block, false, |index| {
            let mut slots = [0; HASHTABLE_NSLOT * 2];
            index.read(HASH_OFFSET, &mut slots)?;
            for (key, slot) in slots.as_chunks::<2>().0.iter().enumerate() {
                if usize::from(u16::from_ne_bytes(*slot)) > limit {
                    index.write(HASH_OFFSET + key * 2, &[0; 2])?;
                }
            }
            let tail = (loc.capacity - limit) * 4;
            if tail != 0 {
                index.write(loc.page_offset(limit + 1), &[0; HASH_OFFSET][..tail])?;
            }
            Ok(())
        })?
        .ok_or_else(missing_index)
    }

    fn frame_page(&mut self, frame: u32) -> DbResult<Pgno> {
        let block = WalHashLoc::number(frame);
        let loc = WalHashLoc::new(block);
        self.index_read(block, loc.page_offset((frame - loc.zero) as usize))
            .map(u32::from_ne_bytes)
    }

    fn recover_contents(&mut self) -> DbResult<()> {
        self.invalidate_index_header()?;
        self.header = WalIndexHdr::default();
        let mut committed_checksum = [0; 2];
        let length = self.file.file_size()?;
        if length > WAL_HDRSIZE as u64 {
            let mut bytes = [0; WAL_HDRSIZE];
            self.file.read(0, &mut bytes)?;
            let magic = be_word(&bytes, 0);
            let page_size = be_word(&bytes, 8) as usize;
            if magic & !1 == WAL_MAGIC && valid_page_size(page_size) {
                self.page_size = page_size;
                self.sequence = be_word(&bytes, 12);
                self.header.big_endian = (magic & 1) as u8;
                self.header.salt.copy_from_slice(&bytes[16..24]);
                let sum = checksum(&bytes[..24], magic & 1 != 0, [0; 2]);
                if sum == [be_word(&bytes, 24), be_word(&bytes, 28)] {
                    if be_word(&bytes, 4) != WAL_MAX_VERSION {
                        return Err(DbError::new(
                            ResultCode::CANTOPEN,
                            "unsupported WAL version",
                        ));
                    }
                    committed_checksum = sum;
                    self.header.frame_checksum = sum;
                    let frame_size = page_size + WAL_FRAME_HDRSIZE;
                    let last = ((length - WAL_HDRSIZE as u64) / frame_size as u64)
                        .min(u64::from(READMARK_NOT_USED - 1))
                        as u32;
                    let mut frame_bytes = zeroed(frame_size)?;
                    let mut native_page = zeroed(WALINDEX_PGSZ)?;
                    for block in 0..=WalHashLoc::number(last) {
                        let loc = WalHashLoc::new(block);
                        let mut complete = true;
                        for number in
                            loc.zero + 1..=last.min(loc.zero.saturating_add(loc.capacity as u32))
                        {
                            self.file
                                .read(frame_offset(number, page_size), &mut frame_bytes)?;
                            let Some((page, pages)) = self.header.decode_frame(&frame_bytes) else {
                                complete = false;
                                break;
                            };
                            loc.append(
                                &mut IndexPage::Heap(&mut native_page),
                                (number - loc.zero) as usize,
                                page,
                            )?;
                            if pages != 0 {
                                self.header.max_frame = number;
                                self.header.pages = pages;
                                self.header.size = encode_page_size(page_size);
                                committed_checksum = self.header.frame_checksum;
                            }
                        }
                        self.index_write(
                            block,
                            loc.pages_offset,
                            &native_page[loc.pages_offset..],
                        )?;
                        if !complete {
                            break;
                        }
                        native_page.fill(0);
                    }
                }
            }
        }
        self.header.frame_checksum = committed_checksum;
        self.put_index_word(BACKFILL, 0)?;
        self.put_index_word(BACKFILL_ATTEMPTED, self.header.max_frame)?;
        self.set_read_mark(0, 0)?;
        for reader in 1..WAL_NREADER {
            let mark = if reader == 1 && self.header.max_frame != 0 {
                self.header.max_frame
            } else {
                READMARK_NOT_USED
            };
            if self.unreliable {
                self.set_read_mark(reader, mark)?;
            } else {
                match self.lock_exclusive(read_lock(reader), 1) {
                    Ok(()) => {
                        let result = self.set_read_mark(reader, mark);
                        result.and(self.unlock_exclusive(read_lock(reader), 1))?;
                    }
                    Err(error) if error.code == ResultCode::BUSY => {}
                    Err(error) => return Err(error),
                }
            }
        }
        self.write_index_header(self.header, true)?;
        if self.header.pages != 0 {
            log(
                NOTICE_RECOVER_WAL,
                b"recovered %d frames from WAL file %s",
                &[
                    PrintfArg::Integer(self.header.max_frame.into()),
                    PrintfArg::Text(Some(&self.name)),
                ],
            );
        }
        Ok(())
    }

    fn recover_index(&mut self) -> DbResult<()> {
        if self.unreliable {
            return self.recover_contents();
        }
        let first = WAL_ALL_BUT_WRITE + usize::from(self.checkpointer);
        let count = read_lock(0) - first;
        self.lock_exclusive(first, count)?;
        let result = self.recover_contents();
        result.and(self.unlock_exclusive(first, count))
    }

    fn read_index_header(&mut self, changed: &mut bool) -> DbResult<ReadAttempt> {
        match self.try_index_header(changed) {
            Ok(true) => return Ok(ReadAttempt::Ready),
            Ok(false) => {}
            Err(error) if error.code == READONLY_CANTINIT => self.unreliable = true,
            Err(error) => return Err(error),
        }
        if self.shm_readonly && !self.unreliable {
            self.lock_shared(WAL_WRITE_LOCK)?;
            let result = self.try_index_header(changed).and_then(|valid| {
                if valid {
                    Ok(())
                } else {
                    Err(DbError::new(
                        READONLY_RECOVERY,
                        "read-only WAL-index needs recovery",
                    ))
                }
            });
            return result
                .and(self.unlock_shared(WAL_WRITE_LOCK))
                .map(|()| ReadAttempt::Ready);
        }
        let temporary_writer = !self.writer;
        if temporary_writer {
            if !self.unreliable {
                self.lock_exclusive(WAL_WRITE_LOCK, 1)?;
            }
            self.writer = true;
        }
        let result = self.try_index_header(changed).and_then(|valid| {
            if valid {
                Ok(())
            } else {
                *changed = true;
                self.recover_index()
            }
        });
        let release = if temporary_writer {
            self.writer = false;
            if self.unreliable {
                Ok(())
            } else {
                self.unlock_exclusive(WAL_WRITE_LOCK, 1)
            }
        } else {
            Ok(())
        };
        if let (true, Err(error)) = (self.unreliable, &result) {
            self.private_index.clear();
            self.unreliable = false;
            self.shared_index_mapped = false;
            *changed = true;
            let unmap = db_file(&self.db).and_then(|mut db| db.shm_unmap(false));
            // Private recovery can race a writer truncating the WAL.
            if error.code == IOERR_SHORT_READ {
                return unmap.map(|()| ReadAttempt::Retry);
            }
            return result.and(unmap).map(|()| ReadAttempt::Ready);
        }
        result.and(release).map(|()| ReadAttempt::Ready)
    }

    fn try_unreliable_read(&mut self, changed: &mut bool) -> DbResult<ReadAttempt> {
        match self.lock_shared(read_lock(0)) {
            Ok(()) => self.reader = Some(0),
            Err(error) if error.code == ResultCode::BUSY => return Ok(ReadAttempt::Retry),
            Err(error) => return Err(error),
        }
        let result = self.check_unreliable_read(changed);
        if !matches!(result, Ok(ReadAttempt::Ready)) {
            let release = self.finish_read();
            return result.and(release.map(|()| ReadAttempt::Retry));
        }
        Ok(ReadAttempt::Ready)
    }

    fn check_unreliable_read(&mut self, changed: &mut bool) -> DbResult<ReadAttempt> {
        // Slot zero prevents checkpoint writes while we verify the private index.
        {
            let mut db = db_file(&self.db)?;
            match db.shm_map(0, WALINDEX_PGSZ, false) {
                Err(error) if error.code == READONLY_CANTINIT => {}
                Err(error) => return Err(error),
                Ok(_) => return Ok(ReadAttempt::Retry),
            }
        }
        let length = self.file.file_size()?;
        if length < WAL_HDRSIZE as u64 {
            *changed = true;
            return Ok(if self.header.max_frame == 0 {
                ReadAttempt::Ready
            } else {
                ReadAttempt::Retry
            });
        }
        let mut bytes = [0; WAL_HDRSIZE];
        self.file.read(0, &mut bytes)?;
        if bytes[16..24] != self.header.salt {
            return Ok(ReadAttempt::Retry);
        }
        if self.page_size != 0 {
            let mut header = self.header;
            let mut frame = zeroed(self.page_size + WAL_FRAME_HDRSIZE)?;
            let mut offset = frame_offset(self.header.max_frame + 1, self.page_size);
            while offset + frame.len() as u64 <= length {
                self.file.read(offset, &mut frame)?;
                match header.decode_frame(&frame) {
                    Some((_, 0)) => offset += frame.len() as u64,
                    Some(_) => return Ok(ReadAttempt::Retry),
                    None => break,
                }
            }
        }
        Ok(ReadAttempt::Ready)
    }

    fn try_read(&mut self, changed: &mut bool, use_wal: bool) -> DbResult<ReadAttempt> {
        if !use_wal {
            if !self.unreliable {
                match self.read_index_header(changed) {
                    Ok(ReadAttempt::Ready) => {}
                    Ok(ReadAttempt::Retry) => return Ok(ReadAttempt::Retry),
                    Err(error)
                        if error.code == ResultCode::BUSY
                            && self.pending_unlocks.iter().all(Option::is_none) =>
                    {
                        if self.shared_index_mapped {
                            match self.lock_shared(WAL_RECOVER_LOCK) {
                                Ok(()) => self.unlock_shared(WAL_RECOVER_LOCK)?,
                                Err(error) if error.code == ResultCode::BUSY => {
                                    return Err(DbError::new(
                                        BUSY_RECOVERY,
                                        "WAL recovery is in progress",
                                    ));
                                }
                                Err(error) => return Err(error),
                            }
                        }
                        return Ok(ReadAttempt::Retry);
                    }
                    Err(error) => return Err(error),
                }
            }
            if self.unreliable {
                let result = self.try_unreliable_read(changed);
                if !matches!(result, Ok(ReadAttempt::Ready)) {
                    self.private_index.clear();
                    self.unreliable = false;
                    *changed = true;
                } else {
                    self.min_frame = 1;
                }
                return result;
            }
        }
        let max_frame = self.header.max_frame;
        if !use_wal && self.index_word(BACKFILL)? == max_frame {
            match self.lock_shared(read_lock(0)) {
                Ok(()) => {
                    let valid = self
                        .barrier()
                        .and_then(|()| Ok(self.live_header()? == self.header));
                    return self.finish_reader_lock(0, valid);
                }
                Err(error) if error.code == ResultCode::BUSY => {}
                Err(error) => return Err(error),
            }
        }
        let mut best = None;
        let mut best_mark = 0;
        for reader in 1..WAL_NREADER {
            let mark = self.read_mark(reader)?;
            if best_mark <= mark && mark <= max_frame {
                best = Some(reader);
                best_mark = mark;
            }
        }
        if !self.shm_readonly && (best.is_none() || best_mark < max_frame) {
            for reader in 1..WAL_NREADER {
                match self.lock_exclusive(read_lock(reader), 1) {
                    Ok(()) => {
                        let result = self.set_read_mark(reader, max_frame);
                        result.and(self.unlock_exclusive(read_lock(reader), 1))?;
                        best = Some(reader);
                        best_mark = max_frame;
                        break;
                    }
                    Err(error) if error.code == ResultCode::BUSY => {}
                    Err(error) => return Err(error),
                }
            }
        }
        let Some(reader) = best else {
            if self.shm_readonly {
                self.barrier()?;
                if self.live_header()? == self.header {
                    return Err(DbError::new(
                        READONLY_CANTINIT,
                        "read-only WAL-index has no usable reader mark",
                    ));
                }
            }
            return Ok(ReadAttempt::Retry);
        };
        match self.lock_shared(read_lock(reader)) {
            Ok(()) => {
                let valid = (|| {
                    self.min_frame = self.index_word(BACKFILL)?.saturating_add(1);
                    self.barrier()?;
                    Ok(self.read_mark(reader)? == best_mark && self.live_header()? == self.header)
                })();
                self.finish_reader_lock(reader, valid)
            }
            Err(error) if error.code.primary() == ResultCode::BUSY => Ok(ReadAttempt::Retry),
            Err(error) => Err(error),
        }
    }

    fn finish_reader_lock(
        &mut self,
        reader: usize,
        valid: DbResult<bool>,
    ) -> DbResult<ReadAttempt> {
        if matches!(valid, Ok(true)) {
            self.reader = Some(reader);
            Ok(ReadAttempt::Ready)
        } else {
            valid.and(self.unlock_shared(read_lock(reader)))?;
            Ok(ReadAttempt::Retry)
        }
    }

    fn begin_read_inner(&mut self, use_wal: bool) -> DbResult<bool> {
        self.retry_unlocks()?;
        let mut changed = false;
        for attempt in 1..=WAL_RETRY_PROTOCOL_LIMIT {
            if attempt > 5 {
                let delay = if attempt < 10 {
                    1
                } else {
                    (attempt - 9).pow(2) * 39
                };
                self.vfs.sleep(Duration::from_micros(delay));
            }
            match self.try_read(&mut changed, use_wal) {
                Ok(ReadAttempt::Ready) => return Ok(changed),
                Ok(ReadAttempt::Retry) => {}
                Err(error) => {
                    if changed {
                        self.header = WalIndexHdr::default();
                    }
                    return Err(error);
                }
            }
        }
        if changed {
            self.header = WalIndexHdr::default();
        }
        Err(DbError::new(
            ResultCode::PROTOCOL,
            "WAL read lock retry limit reached",
        ))
    }

    fn finish_read(&mut self) -> DbResult<()> {
        let write = self.end_write();
        write.and(self.end_reader())
    }

    fn end_reader(&mut self) -> DbResult<()> {
        self.reader
            .take()
            .map_or(Ok(()), |reader| self.unlock_shared(read_lock(reader)))
    }

    fn restart_header(&mut self, new_salt: [u8; 4]) -> DbResult<()> {
        self.invalidate_index_header()?;
        self.put_index_word(BACKFILL, 0)?;
        self.put_index_word(BACKFILL_ATTEMPTED, 0)?;
        self.set_read_mark(1, 0)?;
        for reader in 2..WAL_NREADER {
            self.set_read_mark(reader, READMARK_NOT_USED)?;
        }
        let mut header = self.header;
        let salt = be_word(&header.salt, 0).wrapping_add(1).to_be_bytes();
        header.max_frame = 0;
        header.salt[..4].copy_from_slice(&salt);
        header.salt[4..].copy_from_slice(&new_salt);
        self.write_index_header(header, true)?;
        self.sequence = self.sequence.wrapping_add(1);
        Ok(())
    }

    fn restart_log(&mut self) -> DbResult<()> {
        if self.reader != Some(0) {
            return Ok(());
        }
        if self.index_word(BACKFILL)? != 0 {
            let salt = self.random_salt()?;
            match self.lock_exclusive(read_lock(1), WAL_NREADER - 1) {
                Ok(()) => {
                    let restart = self.restart_header(salt);
                    restart.and(self.unlock_exclusive(read_lock(1), WAL_NREADER - 1))?;
                }
                Err(error) if error.code == ResultCode::BUSY => {}
                Err(error) => return Err(error),
            }
        }
        // Until the unlock succeeds, rollback still reads through slot zero.
        self.lock(read_lock(0), 1, ShmLock::UnlockShared)?;
        self.reader = None;
        self.begin_read_inner(true)?;
        Ok(())
    }

    fn discard_unpublished_commit(&mut self) -> DbResult<()> {
        let committed = self
            .rollback_header
            .expect("unpublished WAL commit has a writer");
        // Recovery scans the WAL, not just the published index. Remove the
        // commit record before making the old index header live again.
        self.file
            .truncate(frame_offset(committed.max_frame + 1, self.page_size))?;
        self.header = committed;
        self.cleanup_hash()?;
        self.write_index_header(committed, false)?;
        self.unpublished_commit = false;
        Ok(())
    }

    fn random_salt<const N: usize>(&self) -> DbResult<[u8; N]> {
        let mut bytes = [0; N];
        sqlite3_randomness(Some(&VfsEntropy(self.vfs.as_ref())), Some(&mut bytes))?;
        Ok(bytes)
    }

    fn write_file_header(&mut self, page_size: usize, sync: SyncFlags) -> DbResult<()> {
        let mut bytes = [0; WAL_HDRSIZE];
        let magic = WAL_MAGIC | u32::from(NATIVE_BIG_ENDIAN);
        put_word(&mut bytes, 0, magic.to_be_bytes());
        put_word(&mut bytes, 4, WAL_MAX_VERSION.to_be_bytes());
        put_word(&mut bytes, 8, (page_size as u32).to_be_bytes());
        put_word(&mut bytes, 12, self.sequence.to_be_bytes());
        if self.sequence == 0 {
            self.header.salt = self.random_salt()?;
        }
        bytes[16..24].copy_from_slice(&self.header.salt);
        let sum = checksum(&bytes[..24], NATIVE_BIG_ENDIAN, [0; 2]);
        put_word(&mut bytes, 24, sum[0].to_be_bytes());
        put_word(&mut bytes, 28, sum[1].to_be_bytes());
        self.page_size = page_size;
        self.header.big_endian = u8::from(NATIVE_BIG_ENDIAN);
        self.header.frame_checksum = sum;
        self.truncate_on_commit = true;
        self.file.write(0, &bytes)?;
        if self.sync_header {
            self.file.sync(sync)?;
        }
        Ok(())
    }

    fn rewrite_checksums(&mut self, first: u32, last: u32) -> DbResult<()> {
        let mut bytes = zeroed(self.page_size + WAL_FRAME_HDRSIZE)?;
        let offset = if first == 1 {
            24
        } else {
            frame_offset(first - 1, self.page_size) + 16
        };
        self.file.read(offset, &mut bytes[..8])?;
        self.header.frame_checksum = [be_word(&bytes, 0), be_word(&bytes, 4)];
        for frame in first..=last {
            let offset = frame_offset(frame, self.page_size);
            self.file.read(offset, &mut bytes)?;
            let header = self.header.encode_frame(
                be_word(&bytes, 0),
                be_word(&bytes, 4),
                &bytes[WAL_FRAME_HDRSIZE..],
                false,
            );
            self.file.write(offset, &header)?;
        }
        self.rewrite_from = None;
        Ok(())
    }

    fn write_frame(
        &mut self,
        frame: &WalFrame<'_>,
        pages: Pgno,
        number: u32,
        writer: WalWriter,
    ) -> DbResult<()> {
        let header =
            self.header
                .encode_frame(frame.page, pages, frame.data, self.rewrite_from.is_some());
        writer.write_frame(
            &mut self.file,
            &header,
            frame.data,
            frame_offset(number, self.page_size),
        )
    }

    fn limit_size(&mut self, limit: u64) {
        let result = self.file.file_size().and_then(|size| {
            if size > limit {
                self.file.truncate(limit)
            } else {
                Ok(())
            }
        });
        if let Err(error) = result {
            log(
                error.code,
                b"cannot limit WAL size: %s",
                &[PrintfArg::Text(Some(&self.name))],
            );
        }
    }

    fn lock_busy(
        &self,
        slot: usize,
        count: usize,
        busy: &mut Option<&mut BusyHandler>,
    ) -> DbResult<()> {
        loop {
            match self.lock_exclusive(slot, count) {
                Err(error)
                    if error.code == ResultCode::BUSY
                        && busy.as_deref_mut().is_some_and(BusyHandler::invoke) => {}
                result => return result,
            }
        }
    }

    fn backfill(
        &mut self,
        safe: u32,
        iter: WalIterator,
        interrupt: &InterruptFlag,
        sync: SyncFlags,
        scratch: &mut [u8],
    ) -> DbResult<()> {
        let backfilled = self.index_word(BACKFILL)?;
        let live = self.live_header()?;
        if live.initialized == 0 || live.salt != self.header.salt {
            return Ok(());
        }
        self.put_index_word(BACKFILL_ATTEMPTED, safe)?;
        let requested = u64::from(self.header.pages) * self.page_size as u64;
        let result = (|| {
            self.file.sync(sync)?;
            let mut db = db_file(&self.db)?;
            db.file_control_hint(FileControl::Custom {
                opcode: FCNTL_CKPT_START,
                argument: &mut (),
            });
            let length = db.file_size()?;
            if length < requested {
                let max_grow = u64::from(self.header.max_frame) * self.page_size as u64 + 65_536;
                if length.saturating_add(max_grow) < requested {
                    return Err(DbError::new(
                        ResultCode::CORRUPT,
                        "WAL checkpoint database size exceeds the WAL contents",
                    ));
                }
                db.file_control_hint(FileControl::Custom {
                    opcode: FCNTL_SIZE_HINT,
                    argument: &mut (requested as i64),
                });
            }
            drop(db);
            for (page, frame) in iter {
                if interrupt.load() {
                    return Err(DbError::new(
                        ResultCode::INTERRUPT,
                        "WAL checkpoint interrupted",
                    ));
                }
                if frame <= backfilled || frame > safe || page > self.header.pages {
                    continue;
                }
                self.file.read(
                    frame_offset(frame, self.page_size) + WAL_FRAME_HDRSIZE as u64,
                    scratch,
                )?;
                db_file(&self.db)?.write(u64::from(page - 1) * self.page_size as u64, scratch)?;
            }
            Ok(())
        })();
        let done = db_file(&self.db).map(|mut db| {
            db.file_control_hint(FileControl::Custom {
                opcode: FCNTL_CKPT_DONE,
                argument: &mut (),
            });
        });
        result.and(done)?;
        if safe == self.live_header()?.max_frame {
            let mut db = db_file(&self.db)?;
            db.truncate(requested)?;
            db.sync(sync)?;
        }
        self.put_index_word(BACKFILL, safe)
    }

    fn checkpoint_pages(
        &mut self,
        mode: CheckpointMode,
        mut busy: Option<&mut BusyHandler>,
        interrupt: &InterruptFlag,
        sync: SyncFlags,
        scratch: &mut [u8],
    ) -> DbResult<bool> {
        let backfilled = self.index_word(BACKFILL)?;
        let mut safe = self.header.max_frame;
        if backfilled < safe {
            for reader in 1..WAL_NREADER {
                let mark = self.read_mark(reader)?;
                if mark < safe {
                    match self.lock_busy(read_lock(reader), 1, &mut busy) {
                        Ok(()) => {
                            let new_mark = if reader == 1 { safe } else { READMARK_NOT_USED };
                            let result = self.set_read_mark(reader, new_mark);
                            result.and(self.unlock_exclusive(read_lock(reader), 1))?;
                        }
                        Err(error) if error.code == ResultCode::BUSY => {
                            safe = mark;
                            busy = None;
                        }
                        Err(error) => return Err(error),
                    }
                }
            }
            if backfilled < safe {
                let iter = WalIterator::new(self, backfilled)?;
                match self.lock_busy(read_lock(0), 1, &mut busy) {
                    Ok(()) => {
                        let result = self.backfill(safe, iter, interrupt, sync, scratch);
                        result.and(self.unlock_exclusive(read_lock(0), 1))?;
                    }
                    Err(error) if error.code == ResultCode::BUSY => {}
                    Err(error) => return Err(error),
                }
            }
        }
        if mode == CheckpointMode::Passive {
            return Ok(false);
        }
        if self.index_word(BACKFILL)? < self.header.max_frame {
            return Ok(true);
        }
        if matches!(mode, CheckpointMode::Restart | CheckpointMode::Truncate) {
            let salt = self.random_salt()?;
            match self.lock_busy(read_lock(1), WAL_NREADER - 1, &mut busy) {
                Ok(()) => {
                    let result = if mode == CheckpointMode::Truncate {
                        self.restart_header(salt)
                            .and_then(|()| self.file.truncate(0))
                    } else {
                        Ok(())
                    };
                    result.and(self.unlock_exclusive(read_lock(1), WAL_NREADER - 1))?;
                }
                Err(error) if error.code == ResultCode::BUSY => return Ok(true),
                Err(error) => return Err(error),
            }
        }
        Ok(false)
    }

    fn checkpoint_inner(
        &mut self,
        mode: CheckpointMode,
        mut busy: Option<&mut BusyHandler>,
        interrupt: &InterruptFlag,
        sync: SyncFlags,
        scratch: &mut [u8],
    ) -> DbResult<CheckpointOutcome> {
        self.retry_unlocks()?;
        if self.writer || self.checkpointer {
            return Err(misuse(
                "WAL checkpoint already holds a writer or checkpoint lock",
            ));
        }
        if self.file_readonly || self.shm_readonly {
            return Err(readonly_wal());
        }
        // VFS backends may attach shared memory lazily, on the first map.
        if let Err(error) = self.with_index(0, false, |_| Ok(())) {
            if error.code == READONLY_CANTINIT {
                return Err(readonly_wal());
            }
            if error.code == ResultCode::BUSY {
                return Ok(CheckpointOutcome::Busy(None));
            }
            return Err(error);
        }
        if self.shm_readonly {
            return Err(readonly_wal());
        }
        if matches!(mode, CheckpointMode::Noop | CheckpointMode::Passive) {
            busy = None;
        }
        if mode != CheckpointMode::Noop {
            match self.lock_exclusive(WAL_CKPT_LOCK, 1) {
                Ok(()) => self.checkpointer = true,
                Err(error) if error.code == ResultCode::BUSY => {
                    return Ok(CheckpointOutcome::Busy(None))
                }
                Err(error) => return Err(error),
            }
        }
        let mut changed = false;
        let result = (|| {
            let mut effective = mode;
            if !matches!(mode, CheckpointMode::Passive | CheckpointMode::Noop) {
                match self.lock_busy(WAL_WRITE_LOCK, 1, &mut busy) {
                    Ok(()) => self.writer = true,
                    Err(error) if error.code == ResultCode::BUSY => {
                        effective = CheckpointMode::Passive;
                        busy = None;
                    }
                    Err(error) => return Err(error),
                }
            }
            match self.read_index_header(&mut changed) {
                Ok(ReadAttempt::Ready) => {}
                Ok(ReadAttempt::Retry) => return Ok(CheckpointOutcome::Busy(None)),
                Err(error)
                    if error.code == ResultCode::BUSY
                        && self.pending_unlocks.iter().all(Option::is_none) =>
                {
                    return Ok(CheckpointOutcome::Busy(None))
                }
                Err(error) => return Err(error),
            }
            if changed {
                let mut db = db_file(&self.db)?;
                if db.io_methods().is_some_and(|methods| methods.version >= 3) {
                    // SQLite treats checkpoint mapping invalidation as best effort.
                    let _ = db.unfetch();
                }
            }
            core::util::fault_sim(660);
            if self.header.max_frame != 0 && self.page_size != scratch.len() {
                return Err(DbError::new(
                    ResultCode::CORRUPT,
                    "checkpoint buffer does not match WAL page size",
                ));
            }
            let blocked = effective != CheckpointMode::Noop
                && self.checkpoint_pages(effective, busy, interrupt, sync, scratch)?;
            let frames = CheckpointFrames {
                log: self.header.max_frame as i32,
                backfilled: self.index_word(BACKFILL)? as i32,
            };
            Ok(CheckpointOutcome::after_backfill(
                mode, effective, blocked, frames,
            ))
        })();
        if changed {
            self.header = WalIndexHdr::default();
        }
        let write = self.end_write();
        let checkpoint = if std::mem::take(&mut self.checkpointer) {
            self.unlock_exclusive(WAL_CKPT_LOCK, 1)
        } else {
            Ok(())
        };
        result.and_then(|value| write.and(checkpoint).map(|()| value))
    }

    fn close_index(&mut self, delete: bool) -> DbResult<()> {
        self.private_index.clear();
        if self.locking != Locking::Heap {
            db_file(&self.db)?.shm_unmap(delete)?;
        }
        self.shared_index_mapped = false;
        self.pending_unlocks.fill(None);
        self.index_closed = true;
        Ok(())
    }
}

impl WriteAheadLog {
    pub(crate) fn open_pager(
        vfs: Arc<dyn Vfs>,
        db: Arc<Mutex<OsFile>>,
        names: PagerOpenNames<'_>,
        no_shm: bool,
        journal_size_limit: i64,
    ) -> DbResult<Self> {
        Self::open_with(vfs, db, names.active_name(), no_shm, journal_size_limit, |vfs, flags| {
            os_open_with_pager_names(vfs, names, flags)
        })
    }

    fn open_with(
        vfs: Arc<dyn Vfs>,
        db: Arc<Mutex<OsFile>>,
        filename: &FileName,
        no_shm: bool,
        journal_size_limit: i64,
        open: impl FnOnce(&dyn Vfs, OpenFlags) -> DbResult<(OsFile, OpenFlags)>,
    ) -> DbResult<Self> {
        if filename.path.is_empty() {
            return Err(misuse("empty WAL filename"));
        }
        let mut name = Vec::new();
        name.try_reserve_exact(filename.path.len())?;
        name.extend_from_slice(&filename.path);
        let characteristics = db_file(&db)?.device_characteristics();
        let (file, flags) = open(vfs.as_ref(), OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::WAL)?;
        Ok(Self {
            vfs,
            db,
            file,
            name: name.into_boxed_slice(),
            header: WalIndexHdr::default(),
            rollback_header: None,
            unpublished_commit: false,
            private_index: Vec::new(),
            locking: if no_shm {
                Locking::Heap
            } else {
                Locking::Normal
            },
            reader: None,
            writer: false,
            checkpointer: false,
            pending_unlocks: [None; WAL_LOCK_COUNT],
            file_readonly: flags.contains(OpenFlags::READ_ONLY),
            shm_readonly: false,
            unreliable: false,
            shared_index_mapped: false,
            index_closed: false,
            sync_header: characteristics & IOCAP_SEQUENTIAL == 0,
            pad_to_sector: characteristics & IOCAP_POWERSAFE_OVERWRITE == 0,
            truncate_on_commit: false,
            journal_size_limit,
            page_size: 0,
            min_frame: 1,
            rewrite_from: None,
            sequence: 0,
            on_commit: 0,
        })
    }

}

impl Wal for WriteAheadLog {
    fn open(
        vfs: Arc<dyn Vfs>,
        db: Arc<Mutex<OsFile>>,
        filename: &FileName,
        no_shm: bool,
        journal_size_limit: i64,
    ) -> DbResult<Self> {
        Self::open_with(vfs, db, filename, no_shm, journal_size_limit, |vfs, flags| {
            os_open(vfs, Some(filename), flags)
        })
    }

    fn close(
        mut self: Box<Self>,
        interrupt: &InterruptFlag,
        sync: SyncFlags,
        mode: WalCloseMode<'_>,
    ) -> DbResult<()> {
        let mut delete = false;
        let checkpoint = self.finish_read().and_then(|()| {
            if let WalCloseMode::Checkpoint(scratch) = mode {
                db_file(&self.db)?.lock(LockLevel::Exclusive)?;
                if self.locking == Locking::Normal {
                    self.locking = Locking::Exclusive;
                }
                let outcome =
                    self.checkpoint_inner(CheckpointMode::Passive, None, interrupt, sync, scratch)?;
                if outcome.status() == ResultCode::BUSY {
                    return Err(DbError::new(
                        ResultCode::BUSY,
                        "WAL close checkpoint is busy",
                    ));
                }
                let mut persist = -1_i32;
                db_file(&self.db)?.file_control_hint(FileControl::Custom {
                    opcode: FCNTL_PERSIST_WAL,
                    argument: &mut persist,
                });
                if persist != 1 {
                    delete = true;
                } else if self.journal_size_limit >= 0 {
                    self.limit_size(0);
                }
            }
            Ok(())
        });
        let unmap = self.close_index(delete);
        self.file.close();
        if delete {
            let path = Path::new(OsStr::from_bytes(&self.name));
            if let Err(error) = os_delete(self.vfs.as_ref(), path, false) {
                log(
                    error.code,
                    b"cannot delete WAL file: %s",
                    &[PrintfArg::Text(Some(&self.name))],
                );
            }
        }
        checkpoint.and(unmap)
    }

    fn limit(&mut self, bytes: i64) {
        self.journal_size_limit = bytes;
    }

    fn begin_read(&mut self) -> DbResult<bool> {
        if self.reader.is_some() {
            return Err(misuse("WAL read transaction is already open"));
        }
        self.begin_read_inner(false)
    }

    fn end_read(&mut self) {
        if let Err(error) = self.finish_read() {
            log(
                error.code,
                b"cannot end WAL read: %s",
                &[PrintfArg::Text(Some(error.message_bytes()))],
            );
            if let Err(error) = self.retry_unlocks() {
                log(
                    error.code,
                    b"cannot release WAL locks after ending read: %s",
                    &[PrintfArg::Text(Some(error.message_bytes()))],
                );
            }
        }
    }

    fn find_frame(&mut self, page: Pgno) -> DbResult<Option<NonZeroU32>> {
        if self.reader.is_none() || page == 0 {
            return Err(misuse(
                "WAL frame lookup requires an active reader and nonzero page",
            ));
        }
        let last = self.header.max_frame;
        if last == 0 || (self.reader == Some(0) && !self.unreliable) || last < self.min_frame {
            return Ok(None);
        }
        let min = self.min_frame;
        for block in (WalHashLoc::number(min)..=WalHashLoc::number(last)).rev() {
            let loc = WalHashLoc::new(block);
            let found = self
                .with_index(block, false, |index| {
                    let mut key = wal_hash(page);
                    let mut latest = 0;
                    for _ in 0..HASHTABLE_NSLOT {
                        let slot = usize::from(index.slot(key)?);
                        if slot == 0 {
                            return Ok(NonZeroU32::new(latest));
                        }
                        if slot > loc.capacity {
                            return Err(DbError::new(
                                ResultCode::CORRUPT,
                                "WAL-index hash slot out of bounds",
                            ));
                        }
                        let frame = loc.zero.checked_add(slot as u32).ok_or_else(|| {
                            DbError::new(ResultCode::CORRUPT, "WAL-index frame number overflow")
                        })?;
                        if (min..=last).contains(&frame)
                            && index.word(loc.page_offset(slot))? == page
                        {
                            latest = latest.max(frame);
                        }
                        key = wal_next_hash(key);
                    }
                    Err(DbError::new(
                        ResultCode::CORRUPT,
                        "unterminated WAL-index hash probe",
                    ))
                })?
                .ok_or_else(missing_index)?;
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    fn read_frame(&mut self, frame: NonZeroU32, buffer: &mut [u8]) -> DbResult<()> {
        let size = self.header.page_size();
        let (page, rest) = buffer.split_at_mut(buffer.len().min(size));
        rest.fill(0);
        self.file.read(
            frame_offset(frame.get(), size) + WAL_FRAME_HDRSIZE as u64,
            page,
        )
    }

    fn database_size(&self) -> Pgno {
        if self.reader.is_some() {
            self.header.pages
        } else {
            0
        }
    }

    fn begin_write(&mut self) -> DbResult<()> {
        self.retry_unlocks()?;
        if self.reader.is_none() || self.writer {
            return Err(misuse(
                "WAL write transaction requires an active reader and no writer",
            ));
        }
        if self.file_readonly || self.shm_readonly {
            return Err(readonly_wal());
        }
        self.lock_exclusive(WAL_WRITE_LOCK, 1)?;
        let result = self.live_header().and_then(|header| {
            if header.initialized == 0 || header != self.header {
                Err(DbError::new(
                    BUSY_SNAPSHOT,
                    "WAL snapshot is no longer current",
                ))
            } else {
                Ok(())
            }
        });
        if result.is_ok() {
            self.writer = true;
            self.rollback_header = Some(self.header);
            Ok(())
        } else {
            result.and(self.unlock_exclusive(WAL_WRITE_LOCK, 1))
        }
    }

    fn end_write(&mut self) -> DbResult<()> {
        let pending = self.retry_unlocks();
        let rollback = if self.unpublished_commit {
            self.discard_unpublished_commit()
        } else {
            Ok(())
        };
        let write = if std::mem::take(&mut self.writer) {
            self.rollback_header = None;
            self.unpublished_commit = false;
            self.rewrite_from = None;
            self.truncate_on_commit = false;
            self.unlock_exclusive(WAL_WRITE_LOCK, 1)
        } else {
            Ok(())
        };
        pending.and(rollback).and(write)
    }

    fn undo_with_reader(&mut self, undo_page: &mut WalUndoPage<'_>) -> DbResult<()> {
        let Some(committed) = self.rollback_header else {
            return Err(misuse("WAL rollback requires a writer"));
        };
        let last = self.header.max_frame;
        // A failed restart can leave copy 0 containing an unpublished generation.
        self.header = committed;
        self.rewrite_from = None;
        let result = (|| {
            for frame in self.header.max_frame + 1..=last {
                let page = self.frame_page(frame)?;
                undo_page(page, &mut |buffer| self.read_page(page, buffer))?;
            }
            Ok(())
        })();
        if self.unpublished_commit {
            result.and(self.discard_unpublished_commit())
        } else if last != self.header.max_frame {
            result.and(self.cleanup_hash())
        } else {
            result
        }
    }

    fn savepoint(&self) -> WalSavepoint {
        debug_assert!(self.writer);
        WalSavepoint {
            frame: self.header.max_frame,
            checksum: self.header.frame_checksum,
            checkpoint_sequence: self.sequence,
        }
    }

    fn undo_savepoint(&mut self, savepoint: &mut WalSavepoint) -> DbResult<()> {
        if !self.writer
            || (savepoint.checkpoint_sequence == self.sequence
                && savepoint.frame > self.header.max_frame)
        {
            return Err(misuse("invalid WAL savepoint rollback"));
        }
        if savepoint.checkpoint_sequence != self.sequence {
            savepoint.frame = 0;
            savepoint.checkpoint_sequence = self.sequence;
        }
        if savepoint.frame < self.header.max_frame {
            self.header.max_frame = savepoint.frame;
            self.header.frame_checksum = savepoint.checksum;
            if self
                .rewrite_from
                .is_some_and(|frame| frame > savepoint.frame)
            {
                self.rewrite_from = None;
            }
            self.cleanup_hash()?;
        }
        Ok(())
    }

    fn write_frames(
        &mut self,
        page_size: NonZeroU32,
        frames: &mut dyn Iterator<Item = WalFrame<'_>>,
        truncate_to: Pgno,
        is_commit: bool,
        sync_flags: u8,
    ) -> DbResult<()> {
        self.retry_unlocks()?;
        let page_size = page_size.get() as usize;
        let mut frames = frames.peekable();
        if !self.writer || frames.peek().is_none() || is_commit != (truncate_to != 0) {
            return Err(misuse("invalid WAL write transaction or commit frame list"));
        }
        if self.unpublished_commit {
            return Err(DbError::new(
                ResultCode::ABORT,
                "failed WAL commit requires rollback",
            ));
        }
        if !valid_page_size(page_size) {
            return Err(DbError::new(ResultCode::CORRUPT, "invalid WAL page size"));
        }
        let live = self.live_header()?;
        if live.initialized == 0 {
            return Err(DbError::new(
                BUSY_SNAPSHOT,
                "WAL-index generation requires recovery",
            ));
        }
        let first_overwrite = (self.header != live).then_some(live.max_frame + 1);
        self.restart_log()?;
        if self.header.max_frame == 0 {
            self.write_file_header(page_size, checkpoint_sync_flags(sync_flags))?;
        }
        if self.page_size != page_size {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "WAL page size changed during commit",
            ));
        }
        let mut number = self.header.max_frame;
        let mut appended = Vec::new();
        let mut writer = WalWriter {
            sync_point: 0,
            sync: wal_sync_flags(sync_flags),
        };
        let mut last = None;
        while let Some(frame) = frames.next() {
            if frame.page == 0 || frame.data.len() != page_size {
                return Err(misuse("invalid WAL page number or frame size"));
            }
            let commit_frame = is_commit && frames.peek().is_none();
            if let Some(first) = first_overwrite.filter(|_| !commit_frame) {
                if let Some(overwrite) = self
                    .find_frame(frame.page)?
                    .map(NonZeroU32::get)
                    .filter(|&at| at >= first)
                {
                    self.rewrite_from = Some(
                        self.rewrite_from
                            .map_or(overwrite, |prior| prior.min(overwrite)),
                    );
                    self.file.write(
                        frame_offset(overwrite, page_size) + WAL_FRAME_HDRSIZE as u64,
                        frame.data,
                    )?;
                    continue;
                }
            }
            appended.try_reserve(1)?;
            number = next_frame(number)?;
            self.unpublished_commit |= commit_frame;
            self.write_frame(
                &frame,
                if commit_frame { truncate_to } else { 0 },
                number,
                writer,
            )?;
            appended.push(frame.page);
            last = Some(frame);
        }
        if is_commit {
            if let Some(first) = self.rewrite_from {
                self.rewrite_checksums(first, number)?;
            }
            if writer.sync.bits() != 0 {
                let end = frame_offset(number + 1, page_size);
                if self.pad_to_sector {
                    let sector = u64::from(self.file.sector_size());
                    if sector == 0 {
                        return Err(DbError::new(
                            ResultCode::IOERR,
                            "WAL VFS reported a zero sector size",
                        ));
                    }
                    writer.sync_point = end.div_ceil(sector) * sector;
                }
                if writer.sync_point > end {
                    let last = last.as_ref().expect("commit frame was appended");
                    while frame_offset(number + 1, page_size) < writer.sync_point {
                        appended.try_reserve(1)?;
                        number = next_frame(number)?;
                        self.write_frame(last, truncate_to, number, writer)?;
                        appended.push(last.page);
                    }
                } else {
                    self.file.sync(writer.sync)?;
                }
            }
            if self.truncate_on_commit && self.journal_size_limit >= 0 {
                self.limit_size(
                    (self.journal_size_limit as u64).max(frame_offset(number + 1, page_size)),
                );
                self.truncate_on_commit = false;
            }
        }
        let mut indexed = self.header.max_frame;
        for page in appended {
            indexed += 1;
            self.append_index(indexed, page)?;
        }
        debug_assert_eq!(number, indexed);
        self.header.size = encode_page_size(page_size);
        self.header.max_frame = number;
        if is_commit {
            self.header.change = self.header.change.wrapping_add(1);
            self.header.pages = truncate_to;
            self.write_index_header(self.header, false)?;
            self.unpublished_commit = false;
            self.on_commit = number;
        }
        Ok(())
    }

    fn checkpoint(
        &mut self,
        mode: CheckpointMode,
        busy: Option<&mut BusyHandler>,
        interrupt: &InterruptFlag,
        sync_flags: u8,
        scratch: &mut [u8],
    ) -> DbResult<CheckpointOutcome> {
        self.checkpoint_inner(
            mode,
            busy,
            interrupt,
            checkpoint_sync_flags(sync_flags),
            scratch,
        )
    }

    fn callback(&mut self) -> u32 {
        std::mem::take(&mut self.on_commit)
    }

    fn exclusive_mode(&mut self, mode: ExclusiveMode) -> bool {
        if self.writer || self.locking == Locking::Heap || self.unreliable {
            return false;
        }
        match (mode, self.locking, self.reader) {
            (ExclusiveMode::CanEnter, Locking::Normal, _) => true,
            (ExclusiveMode::Enter, Locking::Normal, Some(reader)) => {
                if let Err(error) = self
                    .retry_unlocks()
                    .and_then(|()| self.lock(read_lock(reader), 1, ShmLock::UnlockShared))
                {
                    log(
                        error.code,
                        b"cannot release WAL reader for exclusive mode: %s",
                        &[PrintfArg::Text(Some(error.message_bytes()))],
                    );
                    return false;
                }
                self.locking = Locking::Exclusive;
                true
            }
            (ExclusiveMode::Leave, Locking::Exclusive, Some(reader)) => {
                self.locking = Locking::Normal;
                if self.lock_shared(read_lock(reader)).is_err() {
                    self.locking = Locking::Exclusive;
                    return false;
                }
                true
            }
            _ => false,
        }
    }

    fn uses_heap_memory(&self) -> bool {
        self.locking == Locking::Heap
    }

    fn file(&mut self) -> &mut OsFile {
        &mut self.file
    }
}

impl Drop for WriteAheadLog {
    fn drop(&mut self) {
        self.end_read();
        if !self.index_closed {
            if let Err(error) = self.close_index(false) {
                log(
                    error.code,
                    b"cannot unmap WAL index: %s",
                    &[PrintfArg::Text(Some(error.message_bytes()))],
                );
            }
        }
    }
}

#[derive(Clone, Copy)]
struct WalWriter {
    sync_point: u64,
    sync: SyncFlags,
}

impl WalWriter {
    fn write(self, file: &mut OsFile, offset: u64, bytes: &[u8]) -> DbResult<()> {
        let end = offset + bytes.len() as u64;
        if offset < self.sync_point && self.sync_point <= end {
            let (first, rest) = bytes.split_at((self.sync_point - offset) as usize);
            file.write(offset, first)?;
            file.sync(self.sync)?;
            if !rest.is_empty() {
                file.write(self.sync_point, rest)?;
            }
        } else {
            file.write(offset, bytes)?;
        }
        Ok(())
    }

    fn write_frame(
        self,
        file: &mut OsFile,
        header: &[u8; WAL_FRAME_HDRSIZE],
        data: &[u8],
        offset: u64,
    ) -> DbResult<()> {
        let body = offset + WAL_FRAME_HDRSIZE as u64;
        // Publish the checksum after the data, except when this frame crosses
        // the sync boundary and its byte order relative to fsync matters.
        if offset < self.sync_point && self.sync_point <= body + data.len() as u64 {
            self.write(file, offset, header)?;
            self.write(file, body, data)
        } else {
            self.write(file, body, data)?;
            self.write(file, offset, header)
        }
    }
}

struct WalSegment {
    zero: u32,
    pages: Vec<Pgno>,
    order: Vec<u16>,
    position: usize,
}

enum WalIterator {
    PageMap {
        frames: Vec<u32>,
        next_page: usize,
    },
    Segments {
        segments: Vec<WalSegment>,
        prior: Pgno,
    },
}

impl WalIterator {
    fn new(wal: &mut WriteAheadLog, backfill: u32) -> DbResult<Self> {
        let last = wal.header.max_frame;
        let first_block = WalHashLoc::number(backfill + 1);
        let last_block = WalHashLoc::number(last);
        let page_count = wal.header.pages as usize;
        let first_zero = WalHashLoc::new(first_block).zero;
        if u64::from(last - first_zero) * 2 > u64::from(wal.header.pages) * 4 {
            let mut frames = zeroed(page_count + 1)?;
            for block in first_block..=last_block {
                let loc = WalHashLoc::new(block);
                Self::read_pages(wal, block, &loc, last, |offset, page| {
                    if (1..Pgno::MAX).contains(&page) && (page as usize) <= page_count {
                        frames[page as usize] = loc.zero + offset as u32 + 1;
                    }
                })?;
            }
            Ok(Self::PageMap {
                frames,
                next_page: 1,
            })
        } else {
            let mut segments = Vec::new();
            segments.try_reserve_exact((last_block - first_block + 1) as usize)?;
            for block in first_block..=last_block {
                let loc = WalHashLoc::new(block);
                let count = ((last - loc.zero) as usize).min(loc.capacity);
                let mut pages = Vec::new();
                pages.try_reserve_exact(count)?;
                let mut order = Vec::new();
                order.try_reserve_exact(count)?;
                Self::read_pages(wal, block, &loc, last, |offset, page| {
                    pages.push(page);
                    if (1..Pgno::MAX).contains(&page) {
                        order.push(offset as u16);
                    }
                })?;
                order.sort_unstable_by_key(|&slot| {
                    (pages[usize::from(slot)], std::cmp::Reverse(slot))
                });
                order.dedup_by_key(|slot| pages[usize::from(*slot)]);
                segments.push(WalSegment {
                    zero: loc.zero,
                    pages,
                    order,
                    position: 0,
                });
            }
            Ok(Self::Segments { segments, prior: 0 })
        }
    }

    fn read_pages(
        wal: &mut WriteAheadLog,
        block: u32,
        loc: &WalHashLoc,
        last: u32,
        mut entry: impl FnMut(usize, Pgno),
    ) -> DbResult<()> {
        let count = ((last - loc.zero) as usize).min(loc.capacity);
        let mut buf = [0; HASH_OFFSET];
        wal.with_index(block, false, |index| {
            index.read(loc.pages_offset, &mut buf[..count * 4])
        })?
        .ok_or_else(missing_index)?;
        for (offset, word) in buf[..count * 4].as_chunks::<4>().0.iter().enumerate() {
            entry(offset, u32::from_ne_bytes(*word));
        }
        Ok(())
    }
}

impl Iterator for WalIterator {
    type Item = (Pgno, u32);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::PageMap { frames, next_page } => {
                while let Some(&frame) = frames.get(*next_page) {
                    let page = *next_page;
                    *next_page += 1;
                    if frame != 0 {
                        return Some((page as Pgno, frame));
                    }
                }
                None
            }
            Self::Segments { segments, prior } => {
                let mut best = None;
                for segment in segments.iter_mut().rev() {
                    while let Some(&slot) = segment.order.get(segment.position) {
                        let page = segment.pages[usize::from(slot)];
                        if page > *prior {
                            if best.is_none_or(|(other, _)| page < other) {
                                best = Some((page, segment.zero + u32::from(slot) + 1));
                            }
                            break;
                        }
                        segment.position += 1;
                    }
                }
                if let Some((page, _)) = best {
                    *prior = page;
                }
                best
            }
        }
    }
}

fn log(code: ResultCode, format: &[u8], args: &[PrintfArg<'_>]) {
    // SQLite's log callback does not change the result of the storage operation.
    let _ = sqlite3_log(code, format, args, &mut PrintfContext::default());
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::global::SQLITE3_CONFIG;
    use core::sqliteint::LogSink;
    use std::collections::VecDeque;
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU32, Ordering};
    use vfs::os::{
        Access, FullPath, IoMethods, ShmRegion, VfsFile, IOERR_FSYNC, IOERR_MMAP, IOERR_SHMLOCK,
    };
    use vfs::os_unix::part_02::{
        LockingStyle, UnixShmAttachment, UnixShmBacking, UnixShmNode, UnixVfs, UNIX_SHM_BASE,
    };

    struct Fixture {
        dir: PathBuf,
        vfs: Arc<dyn Vfs>,
    }

    impl Fixture {
        fn new() -> Self {
            Self::with_vfs(UnixVfs::default())
        }

        fn exclusive() -> Self {
            Self::with_vfs(UnixVfs::new(b"unix-excl", LockingStyle::Exclusive))
        }

        fn with_vfs(vfs: impl Vfs + 'static) -> Self {
            static NEXT: AtomicU32 = AtomicU32::new(0);
            loop {
                let id = NEXT.fetch_add(1, Ordering::Relaxed);
                let dir =
                    std::env::temp_dir().join(format!("sqlite-wal-{}-{id}", std::process::id()));
                match fs::create_dir(&dir) {
                    Ok(()) => {
                        return Self {
                            dir,
                            vfs: Arc::new(vfs),
                        }
                    }
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                    Err(error) => panic!("cannot create WAL fixture: {error}"),
                }
            }
        }

        fn recording() -> (Self, Arc<Mutex<Recording>>) {
            let recording = Arc::new(Mutex::new(Recording::default()));
            let fixture = Self::with_vfs(RecordingVfs {
                base: UnixVfs::default(),
                recording: recording.clone(),
                node: Arc::new(UnixShmNode::new(Box::new(RecordingLocks(
                    recording.clone(),
                )))),
            });
            (fixture, recording)
        }

        fn name(&self, file: &str) -> FileName {
            FileName {
                path: self.dir.join(file).as_os_str().as_bytes().into(),
                parameters: Vec::new(),
            }
        }

        fn open(&self, heap: bool, readonly_shm: bool) -> WriteAheadLog {
            let mut db_name = self.name("db");
            let flags = if readonly_shm {
                db_name
                    .parameters
                    .push((b"readonly_shm"[..].into(), b"yes"[..].into()));
                OpenFlags::READ_ONLY | OpenFlags::URI
            } else {
                OpenFlags::READ_WRITE | OpenFlags::CREATE
            };
            let (mut db, _) = os_open(
                self.vfs.as_ref(),
                Some(&db_name),
                flags | OpenFlags::MAIN_DB,
            )
            .unwrap();
            db.lock(LockLevel::Shared).unwrap();
            if heap {
                db.lock(LockLevel::Exclusive).unwrap();
            }
            WriteAheadLog::open(
                self.vfs.clone(),
                Arc::new(Mutex::new(db)),
                &self.name("db-wal"),
                heap,
                -1,
            )
            .unwrap()
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.dir).unwrap();
        }
    }

    enum MapResult {
        Busy,
        CannotInit,
        ReadOnlyUnmapped,
    }

    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        Unfetch,
        WalSync,
        CheckpointControl(i32),
        DbWrite,
    }

    #[derive(Default)]
    struct Recording {
        maps: VecDeque<MapResult>,
        pages: Vec<Vec<u8>>,
        fail_write: Option<usize>,
        fail_header_publish: bool,
        fail_unlock: Option<(usize, usize, ShmLock)>,
        fail_sync: bool,
        fail_unfetch: bool,
        short_index_read: bool,
        short_wal_read: bool,
        unmaps: usize,
        events: Vec<Event>,
    }

    struct RecordingLocks(Arc<Mutex<Recording>>);

    impl UnixShmBacking for RecordingLocks {
        fn system_lock(&self, offset: u64, count: usize, lock: ShmLock) -> DbResult<()> {
            let mut recording = self.0.lock().unwrap();
            if recording.fail_unlock == Some(((offset - UNIX_SHM_BASE) as usize, count, lock)) {
                recording.fail_unlock = None;
                return Err(DbError::new(IOERR_SHMLOCK, "injected SHM unlock failure"));
            }
            Ok(())
        }

        fn purge(&self, _delete: bool) -> DbResult<()> {
            Ok(())
        }
    }

    struct RecordingRegion {
        recording: Arc<Mutex<Recording>>,
        page: usize,
    }

    impl ShmRegion for RecordingRegion {
        fn len(&self) -> usize {
            WALINDEX_PGSZ
        }

        fn read(&self, offset: usize, bytes: &mut [u8]) -> DbResult<()> {
            let mut recording = self.recording.lock().unwrap();
            if std::mem::take(&mut recording.short_index_read) {
                return Err(DbError::new(IOERR_SHORT_READ, "injected SHM read failure"));
            }
            bytes.copy_from_slice(&recording.pages[self.page][offset..offset + bytes.len()]);
            Ok(())
        }

        fn write(&mut self, offset: usize, bytes: &[u8]) -> DbResult<()> {
            let mut recording = self.recording.lock().unwrap();
            if self.page == 0
                && offset == INDEX_INITIALIZED
                && bytes == [1]
                && std::mem::take(&mut recording.fail_header_publish)
            {
                return Err(DbError::new(
                    IOERR_SHMMAP,
                    "injected WAL-index publication failure",
                ));
            }
            if self.page == 0 && recording.fail_write == Some(offset) {
                recording.fail_write = None;
                return Err(DbError::new(IOERR_SHMMAP, "injected SHM write failure"));
            }
            recording.pages[self.page][offset..offset + bytes.len()].copy_from_slice(bytes);
            Ok(())
        }
    }

    struct RecordingVfs {
        base: UnixVfs,
        recording: Arc<Mutex<Recording>>,
        node: Arc<UnixShmNode>,
    }

    impl Vfs for RecordingVfs {
        fn name(&self) -> &[u8] {
            b"wal-recording"
        }

        fn max_pathname(&self) -> usize {
            self.base.max_pathname()
        }

        fn open(
            &self,
            path: Option<&FileName>,
            flags: OpenFlags,
        ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
            let (base, actual) = self.base.open(path, flags)?;
            Ok((
                Box::new(RecordingFile {
                    base,
                    node: self.node.clone(),
                    attachment: None,
                    region: RecordingRegion {
                        recording: self.recording.clone(),
                        page: 0,
                    },
                    is_db: flags.contains(OpenFlags::MAIN_DB),
                    readonly: actual.contains(OpenFlags::READ_ONLY),
                }),
                actual,
            ))
        }

        fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
            self.base.access(path, mode)
        }

        fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
            self.base.full_pathname(path, capacity)
        }

        fn randomness(&self, bytes: &mut [u8]) -> DbResult<usize> {
            self.base.randomness(bytes)
        }

        fn sleep(&self, duration: Duration) -> Duration {
            self.base.sleep(duration)
        }

        fn current_time(&self) -> DbResult<f64> {
            self.base.current_time()
        }
    }

    struct RecordingFile {
        base: Box<dyn VfsFile>,
        node: Arc<UnixShmNode>,
        attachment: Option<UnixShmAttachment>,
        region: RecordingRegion,
        is_db: bool,
        readonly: bool,
    }

    impl VfsFile for RecordingFile {
        fn close(self: Box<Self>) -> DbResult<()> {
            self.base.close()
        }

        fn read(&mut self, offset: u64, bytes: &mut [u8]) -> DbResult<()> {
            if !self.is_db
                && std::mem::take(&mut self.region.recording.lock().unwrap().short_wal_read)
            {
                return Err(DbError::new(IOERR_SHORT_READ, "injected WAL read failure"));
            }
            self.base.read(offset, bytes)
        }

        fn write(&mut self, offset: u64, bytes: &[u8]) -> DbResult<()> {
            if self.is_db {
                self.region
                    .recording
                    .lock()
                    .unwrap()
                    .events
                    .push(Event::DbWrite);
            }
            self.base.write(offset, bytes)
        }

        fn truncate(&mut self, size: u64) -> DbResult<()> {
            self.base.truncate(size)
        }

        fn sync(&mut self, flags: SyncFlags) -> DbResult<()> {
            if !self.is_db {
                let mut recording = self.region.recording.lock().unwrap();
                recording.events.push(Event::WalSync);
                if std::mem::take(&mut recording.fail_sync) {
                    return Err(DbError::new(IOERR_FSYNC, "injected WAL sync failure"));
                }
            }
            self.base.sync(flags)
        }

        fn file_size(&mut self) -> DbResult<u64> {
            self.base.file_size()
        }

        fn lock(&mut self, level: LockLevel) -> DbResult<()> {
            self.base.lock(level)
        }

        fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
            self.base.unlock(level)
        }

        fn check_reserved_lock(&mut self) -> DbResult<bool> {
            self.base.check_reserved_lock()
        }

        fn io_methods(&self) -> IoMethods {
            IoMethods {
                version: 3,
                shared_memory: self.is_db,
            }
        }

        fn file_control(&mut self, control: FileControl<'_>) -> DbResult<()> {
            let opcode = control.opcode();
            if matches!(opcode, FCNTL_CKPT_START | FCNTL_CKPT_DONE) {
                self.region
                    .recording
                    .lock()
                    .unwrap()
                    .events
                    .push(Event::CheckpointControl(opcode));
            }
            self.base.file_control(control)
        }

        fn unfetch(&mut self) -> DbResult<()> {
            let mut recording = self.region.recording.lock().unwrap();
            recording.events.push(Event::Unfetch);
            if std::mem::take(&mut recording.fail_unfetch) {
                return Err(DbError::new(
                    IOERR_MMAP,
                    "injected mapping invalidation failure",
                ));
            }
            self.base.unfetch()
        }

        fn shm_map(&mut self, page: u32, size: usize, extend: bool) -> DbResult<ShmMapping<'_>> {
            assert_eq!(size, WALINDEX_PGSZ);
            let next = self.region.recording.lock().unwrap().maps.pop_front();
            if matches!(next, Some(MapResult::Busy)) {
                return Err(DbError::new(
                    ResultCode::BUSY,
                    "injected SHM map contention",
                ));
            }
            if self.attachment.is_none() {
                self.attachment = Some(self.node.attach().expect("attach recording SHM"));
            }
            match next {
                Some(MapResult::CannotInit) => {
                    return Err(DbError::new(
                        READONLY_CANTINIT,
                        "injected unavailable initializer",
                    ));
                }
                Some(MapResult::ReadOnlyUnmapped) => return Ok(ShmMapping::ReadOnlyUnmapped),
                _ => {}
            }
            let page = page as usize;
            let mut recording = self.region.recording.lock().unwrap();
            if recording.pages.len() <= page {
                if self.readonly {
                    return Ok(ShmMapping::ReadOnlyUnmapped);
                }
                if !extend {
                    return Ok(ShmMapping::Unmapped);
                }
                recording.pages.resize_with(page + 1, || vec![0; size]);
            }
            self.region.page = page;
            drop(recording);
            Ok(if self.readonly {
                ShmMapping::ReadOnly(&self.region)
            } else {
                ShmMapping::ReadWrite(&mut self.region)
            })
        }

        fn shm_lock(&mut self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
            self.attachment
                .as_mut()
                .expect("map before locking")
                .lock(slot, count, lock)
        }

        fn shm_unmap(&mut self, delete: bool) -> DbResult<()> {
            self.region.recording.lock().unwrap().unmaps += 1;
            self.attachment
                .take()
                .map_or(Ok(()), |mut attachment| attachment.detach(delete))
        }
    }

    fn frames(wal: &mut WriteAheadLog, changes: &[(Pgno, u8)], pages: Pgno) {
        let data: Vec<_> = changes.iter().map(|&(_, value)| [value; 512]).collect();
        let mut frames = changes
            .iter()
            .zip(&data)
            .map(|(&(page, _), data)| WalFrame { page, data });
        wal.write_frames(
            NonZeroU32::new(512).unwrap(),
            &mut frames,
            pages,
            pages != 0,
            0,
        )
        .unwrap();
    }

    fn commit_page(wal: &mut WriteAheadLog, value: u8) {
        wal.begin_read().unwrap();
        wal.begin_write().unwrap();
        frames(wal, &[(1, value)], 1);
        wal.end_read();
    }

    fn checkpoint(wal: &mut WriteAheadLog, mode: CheckpointMode) -> DbResult<CheckpointOutcome> {
        wal.checkpoint(mode, None, &InterruptFlag::default(), 0b1000, &mut [0; 512])
    }

    fn assert_page(wal: &mut WriteAheadLog, page: Pgno, expected_frame: u32, value: u8) {
        let frame = wal.find_frame(page).unwrap().unwrap();
        assert_eq!(frame.get(), expected_frame);
        let mut data = [0xff; 520];
        wal.read_frame(frame, &mut data).unwrap();
        assert_eq!(&data[..512], &[value; 512]);
        assert_eq!(&data[512..], &[0; 8]);
    }

    fn fixture_bytes(hex: &str) -> impl Iterator<Item = u8> + '_ {
        hex.as_bytes()
            .as_chunks::<2>()
            .0
            .iter()
            .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
    }

    #[test]
    fn recovery_reads_both_checksum_orders_and_stops_before_a_bad_commit() {
        for (header, first, spill, bad_commit) in [
            (
                "377f0682002de21800000200000000070123456789abcdef43102614f1b7a942",
                "00000002000000030123456789abcdef8a330f88bba0010a",
                "00000003000000000123456789abcdef51c632edd34bc8bc",
                "00000002000000030123456789abcdefe21f3bb2b23888af",
            ),
            (
                "377f0683002de21800000200000000070123456789abcdef1728104547acb7f4",
                "00000002000000030123456789abcdef75ab7efbed945537",
                "00000003000000000123456789abcdefb411af74488538cb",
                "00000002000000030123456789abcdef6bf43bbccd757bbb",
            ),
        ] {
            let fixture = Fixture::new();
            fs::write(fixture.dir.join("db"), [0; 512]).unwrap();
            let mut bytes: Vec<_> = fixture_bytes(header).collect();
            // Only the last frame's data differs from the checksum fixture.
            for (head, value) in [(first, 0x12), (spill, 0x37), (bad_commit, 0x55)] {
                bytes.extend(fixture_bytes(head));
                bytes.extend([value; 512]);
            }
            fs::write(fixture.dir.join("db-wal"), bytes).unwrap();
            let mut wal = fixture.open(false, false);
            assert!(wal.begin_read().unwrap());
            assert_eq!(wal.database_size(), 3);
            assert_page(&mut wal, 2, 1, 0x12);
            assert_eq!(wal.find_frame(3).unwrap(), None);
            let index = fs::read(fixture.dir.join("db-shm")).unwrap();
            assert_eq!(&index[..48], &index[48..96]);
            assert_eq!(
                &index[32..40],
                &fixture_bytes("0123456789abcdef").collect::<Vec<_>>()
            );
            assert_eq!(ne_word(&index, 128), 1);
            assert_eq!(ne_word(&index, 136), 2);
            wal.end_read();
            assert!(!wal.begin_read().unwrap());
        }
    }

    #[test]
    fn readers_hold_their_snapshot_and_bound_checkpoint_progress() {
        let fixture = Fixture::new();
        let mut writer = fixture.open(false, false);
        let mut reader = fixture.open(false, false);
        let mut checkpointer = fixture.open(false, false);
        let mut scratch = [0; 512];
        let interrupt = InterruptFlag::default();
        writer.begin_read().unwrap();
        writer.begin_write().unwrap();
        frames(&mut writer, &[(2, 0x11)], 2);
        assert_eq!(writer.callback(), 1);
        assert_eq!(writer.callback(), 0);
        writer.end_read();
        reader.begin_read().unwrap();
        writer.begin_read().unwrap();
        writer.begin_write().unwrap();
        frames(&mut writer, &[(3, 0x33), (2, 0x22)], 3);
        writer.end_read();

        assert_page(&mut reader, 2, 1, 0x11);
        assert_eq!(reader.database_size(), 2);
        assert_eq!(reader.begin_write().unwrap_err().code, BUSY_SNAPSHOT);
        let mut busy = BusyHandler::new(Some(Box::new(|count| {
            assert_eq!(count, 0);
            false
        })));
        assert_eq!(
            checkpointer
                .checkpoint(
                    CheckpointMode::Restart,
                    Some(&mut busy),
                    &interrupt,
                    0,
                    &mut scratch
                )
                .unwrap(),
            CheckpointOutcome::Busy(Some(CheckpointFrames {
                log: 3,
                backfilled: 1
            }))
        );
        assert_eq!(busy.count, -1);
        assert_page(&mut reader, 2, 1, 0x11);
        reader.end_read();
        assert_eq!(
            checkpointer
                .checkpoint(CheckpointMode::Truncate, None, &interrupt, 0, &mut scratch)
                .unwrap(),
            CheckpointOutcome::Complete(Some(CheckpointFrames {
                log: 0,
                backfilled: 0
            }))
        );
        let db = fs::read(fixture.dir.join("db")).unwrap();
        assert_eq!(db.len(), 3 * 512);
        assert_eq!(&db[512..1024], &[0x22; 512]);
        assert_eq!(&db[1024..], &[0x33; 512]);
        assert_eq!(writer.file().file_size().unwrap(), 0);
        assert!(reader.begin_read().unwrap());
        assert_eq!(reader.find_frame(2).unwrap(), None);
    }

    #[test]
    fn rollback_cleans_the_index_and_overwritten_spills_are_rechecksummed() {
        let fixture = Fixture::new();
        let mut wal = fixture.open(false, false);
        wal.begin_read().unwrap();
        wal.begin_write().unwrap();
        frames(&mut wal, &[(1, 1)], 4);
        wal.end_read();
        wal.begin_read().unwrap();
        wal.begin_write().unwrap();
        frames(&mut wal, &[(2, 2)], 0);
        let mut point = wal.savepoint();
        frames(&mut wal, &[(8194, 3)], 0);
        assert_page(&mut wal, 8194, 3, 3);
        wal.undo_savepoint(&mut point).unwrap();
        assert_eq!(wal.find_frame(8194).unwrap(), None);
        frames(&mut wal, &[(2, 4)], 0);
        assert_page(&mut wal, 2, 2, 4);
        assert_eq!(wal.savepoint().frame, 2);
        frames(&mut wal, &[(3, 5)], 4);
        assert_eq!(wal.callback(), 3);

        frames(&mut wal, &[(4, 6), (8, 7)], 0);
        let mut undone = Vec::new();
        wal.undo(&mut |page| {
            undone.push(page);
            Ok(())
        })
        .unwrap();
        assert_eq!(undone, [4, 8]);
        assert_eq!(wal.find_frame(4).unwrap(), None);
        assert_eq!(wal.find_frame(8).unwrap(), None);
        drop(wal);

        let mut recovered = fixture.open(false, false);
        recovered.begin_read().unwrap();
        assert_page(&mut recovered, 2, 2, 4);
        assert_page(&mut recovered, 3, 3, 5);
        assert_eq!(recovered.find_frame(4).unwrap(), None);
    }

    #[test]
    fn checkpoint_iteration_uses_the_last_frame_across_index_blocks() {
        let fixture = Fixture::exclusive();
        let mut wal = fixture.open(true, false);
        let data = [1; 512];
        wal.begin_read().unwrap();
        wal.begin_write().unwrap();
        let one = HASHTABLE_NPAGE_ONE as u32;
        let mut frames = (1..=one)
            .chain([2, 1])
            .map(|page| WalFrame { page, data: &data });
        wal.write_frames(NonZeroU32::new(512).unwrap(), &mut frames, one, true, 0)
            .unwrap();
        assert!(wal.uses_heap_memory());
        assert_eq!(wal.find_frame(2).unwrap().unwrap().get(), one + 1);
        assert_eq!(wal.find_frame(one).unwrap().unwrap().get(), one);
        let latest: Vec<_> = WalIterator::new(&mut wal, 0).unwrap().collect();
        assert_eq!(latest.len(), one as usize);
        assert_eq!(latest[..3], [(1, one + 2), (2, one + 1), (3, 3)]);
        wal.header.pages = 2;
        let iter = WalIterator::new(&mut wal, 0).unwrap();
        assert!(matches!(iter, WalIterator::PageMap { .. }));
        assert_eq!(iter.collect::<Vec<_>>(), [(1, one + 2), (2, one + 1)]);
    }

    #[test]
    fn interrupted_checkpoint_keeps_wal_and_can_be_retried_before_close() {
        let fixture = Fixture::exclusive();
        let interrupt = InterruptFlag::default();
        let mut scratch = vec![0; 65_536];
        let data = vec![0x67; scratch.len()];
        let mut wal = fixture.open(false, false);
        wal.begin_read().unwrap();
        wal.begin_write().unwrap();
        wal.write_frames(
            NonZeroU32::new(65_536).unwrap(),
            &mut [WalFrame {
                page: 1,
                data: &data,
            }]
            .into_iter(),
            1,
            true,
            0,
        )
        .unwrap();
        wal.end_read();
        interrupt.store(true);
        assert_eq!(
            wal.checkpoint(CheckpointMode::Passive, None, &interrupt, 0, &mut scratch)
                .unwrap_err()
                .code,
            ResultCode::INTERRUPT
        );
        assert_eq!(wal.index_word(BACKFILL_ATTEMPTED).unwrap(), 1);
        assert_eq!(wal.index_word(BACKFILL).unwrap(), 0);
        interrupt.store(false);
        Box::new(wal)
            .close(
                &interrupt,
                SyncFlags::NORMAL,
                WalCloseMode::Checkpoint(&mut scratch),
            )
            .unwrap();
        assert!(!fixture.dir.join("db-wal").exists());
        assert_eq!(fs::read(fixture.dir.join("db")).unwrap(), data);
    }

    #[test]
    fn synced_commit_pads_the_sector_and_restart_discards_the_previous_generation() {
        let fixture = Fixture::exclusive();
        let mut wal = fixture.open(false, false);
        wal.pad_to_sector = true;
        wal.begin_read().unwrap();
        wal.begin_write().unwrap();
        let data = [0x12; 512];
        wal.write_frames(
            NonZeroU32::new(512).unwrap(),
            &mut [WalFrame {
                page: 1,
                data: &data,
            }]
            .into_iter(),
            1,
            true,
            0b1010,
        )
        .unwrap();
        let sector = u64::from(wal.file().sector_size());
        let first_end = frame_offset(2, 512);
        let boundary = first_end.div_ceil(sector) * sector;
        let padded_frames = (boundary - WAL_HDRSIZE as u64).div_ceil(536) as u32;
        let length = frame_offset(padded_frames + 1, 512);
        assert_eq!(wal.callback(), padded_frames);
        assert_eq!(wal.file().file_size().unwrap(), length);
        wal.end_read();
        let mut scratch = [0; 512];
        wal.checkpoint(
            CheckpointMode::Passive,
            None,
            &InterruptFlag::default(),
            0b1000,
            &mut scratch,
        )
        .unwrap();
        assert_eq!(fs::read(fixture.dir.join("db")).unwrap(), data);
        let prior = fs::read(fixture.dir.join("db-wal")).unwrap();
        wal.begin_read().unwrap();
        assert_eq!(wal.find_frame(1).unwrap(), None);
        wal.begin_write().unwrap();
        let mut before_restart = wal.savepoint();
        frames(&mut wal, &[(1, 0x23)], 0);
        wal.undo_savepoint(&mut before_restart).unwrap();
        assert_eq!(before_restart.frame, 0);
        assert_eq!(before_restart.checkpoint_sequence, 1);
        assert_eq!(wal.find_frame(1).unwrap(), None);
        frames(&mut wal, &[(2, 0x23)], 0);
        let mut undone = Vec::new();
        wal.undo(&mut |page| {
            undone.push(page);
            Ok(())
        })
        .unwrap();
        assert_eq!(undone, [2]);
        wal.limit(0);
        frames(&mut wal, &[(1, 0x34)], 1);
        let next = fs::read(fixture.dir.join("db-wal")).unwrap();
        assert_eq!(next.len() as u64, first_end);
        assert_eq!(be_word(&next, 12), 1);
        assert_eq!(be_word(&next, 16), be_word(&prior, 16).wrapping_add(1));
        assert_page(&mut wal, 1, 1, 0x34);
    }

    #[test]
    fn readonly_reader_can_recover_a_private_index_after_last_writer_exits() {
        let fixture = Fixture::new();
        let mut writer = fixture.open(false, false);
        writer.begin_read().unwrap();
        writer.begin_write().unwrap();
        frames(&mut writer, &[(2, 7)], 2);
        Box::new(writer)
            .close(
                &InterruptFlag::default(),
                SyncFlags::NORMAL,
                WalCloseMode::NoCheckpoint,
            )
            .unwrap();
        let mut reader = fixture.open(false, true);
        assert!(reader.begin_read().unwrap());
        assert_page(&mut reader, 2, 1, 7);
        assert_eq!(reader.begin_write().unwrap_err().code, ResultCode::READONLY);
        assert!(!reader.uses_heap_memory());
        reader.end_read();
        assert!(!reader.begin_read().unwrap());
        assert_page(&mut reader, 2, 1, 7);
    }

    #[test]
    fn short_wal_invalidates_reused_private_snapshot_after_writer_disconnects() {
        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        let mut reader = fixture.open(false, true);
        recording
            .lock()
            .unwrap()
            .maps
            .extend([MapResult::CannotInit, MapResult::CannotInit]);
        assert!(reader.begin_read().unwrap());
        assert!(reader.unreliable);
        assert_eq!(reader.header.max_frame, 0);
        reader.end_read();

        commit_page(&mut writer, 7);
        assert_eq!(
            checkpoint(&mut writer, CheckpointMode::Truncate)
                .unwrap()
                .status(),
            ResultCode::OK
        );
        drop(writer);
        assert_eq!(reader.file().file_size().unwrap(), 0);
        assert_eq!(fs::read(fixture.dir.join("db")).unwrap(), [7; 512]);

        recording
            .lock()
            .unwrap()
            .maps
            .push_back(MapResult::CannotInit);
        assert!(reader.begin_read().unwrap());
        assert_eq!(reader.find_frame(1).unwrap(), None);
    }

    #[test]
    fn readonly_unmapped_probe_discards_private_index_when_initializer_appears() {
        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        commit_page(&mut writer, 7);

        let mut reader = fixture.open(false, true);
        recording
            .lock()
            .unwrap()
            .maps
            .extend([MapResult::CannotInit, MapResult::ReadOnlyUnmapped]);
        assert!(reader.begin_read().unwrap());
        assert!(!reader.unreliable);
        assert!(reader.reader.is_some_and(|reader| reader != 0));
        assert_page(&mut reader, 1, 1, 7);
    }

    #[test]
    fn short_read_from_a_mapped_readonly_index_is_not_retried() {
        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        commit_page(&mut writer, 7);
        let mut reader = fixture.open(false, true);
        recording.lock().unwrap().short_index_read = true;
        assert_eq!(reader.begin_read().unwrap_err().code, IOERR_SHORT_READ);
        assert!(reader.shm_readonly);
        assert_eq!(recording.lock().unwrap().unmaps, 0);
    }

    #[test]
    fn short_read_during_private_recovery_unmaps_before_retrying() {
        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        commit_page(&mut writer, 7);
        let mut reader = fixture.open(false, true);
        {
            let mut model = recording.lock().unwrap();
            model.maps.push_back(MapResult::CannotInit);
            model.short_wal_read = true;
        }
        assert!(reader.begin_read().unwrap());
        assert!(!reader.unreliable);
        assert_eq!(recording.lock().unwrap().unmaps, 1);
        assert_page(&mut reader, 1, 1, 7);
    }

    #[test]
    fn begin_read_retries_initial_map_busy_and_checkpoint_reports_it_as_contention() {
        let (fixture, recording) = Fixture::recording();
        let mut wal = fixture.open(false, false);
        recording
            .lock()
            .unwrap()
            .maps
            .extend([MapResult::Busy, MapResult::Busy, MapResult::Busy]);
        assert_eq!(
            checkpoint(&mut wal, CheckpointMode::Passive).unwrap(),
            CheckpointOutcome::Busy(None)
        );
        assert!(wal.begin_read().unwrap());
        assert_eq!(wal.find_frame(1).unwrap(), None);
        assert!(recording.lock().unwrap().maps.is_empty());
    }

    #[test]
    fn failed_restart_and_recovery_leave_no_live_header_with_stale_backfill() {
        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        let mut peer = fixture.open(false, false);
        commit_page(&mut writer, 7);
        checkpoint(&mut writer, CheckpointMode::Passive).unwrap();
        peer.begin_read().unwrap();
        peer.end_read();
        writer.begin_read().unwrap();
        writer.begin_write().unwrap();
        recording.lock().unwrap().fail_write = Some(BACKFILL);
        let mut next = [WalFrame {
            page: 1,
            data: &[8; 512],
        }]
        .into_iter();
        assert_eq!(
            writer
                .write_frames(NonZeroU32::new(512).unwrap(), &mut next, 1, true, 0)
                .unwrap_err()
                .code,
            IOERR_SHMMAP
        );
        assert_eq!(peer.index_word(BACKFILL).unwrap(), 1);
        assert!(!peer.try_index_header(&mut false).unwrap());
        writer.end_read();

        recording.lock().unwrap().fail_write = Some(BACKFILL);
        assert_eq!(peer.begin_read().unwrap_err().code, IOERR_SHMMAP);
        assert!(!writer.try_index_header(&mut false).unwrap());
        assert!(peer.begin_read().unwrap());
        assert_page(&mut peer, 1, 1, 7);
        peer.end_read();
        checkpoint(&mut peer, CheckpointMode::Passive).unwrap();
        commit_page(&mut peer, 8);

        assert!(writer.begin_read().unwrap());
        assert_page(&mut writer, 1, 1, 8);
    }

    #[test]
    fn rollback_after_failed_restart_publication_keeps_committed_frames() {
        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        let mut peer = fixture.open(false, false);
        commit_page(&mut writer, 7);
        checkpoint(&mut writer, CheckpointMode::Passive).unwrap();
        writer.begin_read().unwrap();
        writer.begin_write().unwrap();
        let before_restart = writer.savepoint();
        recording.lock().unwrap().fail_header_publish = true;

        let mut next = [WalFrame {
            page: 1,
            data: &[8; 512],
        }]
        .into_iter();
        assert_eq!(
            writer
                .write_frames(NonZeroU32::new(512).unwrap(), &mut next, 1, true, 0)
                .unwrap_err()
                .code,
            IOERR_SHMMAP
        );
        let unpublished = peer.live_header().unwrap();
        assert_eq!(unpublished.initialized, 0);
        assert_eq!(unpublished.max_frame, 0);

        let mut undone = Vec::new();
        writer
            .undo(&mut |page| {
                undone.push(page);
                Ok(())
            })
            .unwrap();
        assert!(undone.is_empty(), "unexpected undo callbacks: {undone:?}");
        assert_eq!(writer.savepoint(), before_restart);
        assert!(!peer.try_index_header(&mut false).unwrap());
        writer.end_read();

        assert!(peer.begin_read().unwrap());
        assert_page(&mut peer, 1, 1, 7);
    }

    #[test]
    fn rollback_after_failed_commit_publication_excludes_the_commit_from_recovery() {
        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        commit_page(&mut writer, 7);
        writer.begin_read().unwrap();
        writer.begin_write().unwrap();
        recording.lock().unwrap().fail_write = Some(0);
        let mut frames = [WalFrame {
            page: 1,
            data: &[8; 512],
        }]
        .into_iter();
        assert_eq!(
            writer
                .write_frames(NonZeroU32::new(512).unwrap(), &mut frames, 1, true, 0)
                .unwrap_err()
                .code,
            IOERR_SHMMAP
        );
        assert!(!writer.try_index_header(&mut false).unwrap());
        let mut undone = Vec::new();
        writer
            .undo(&mut |page| {
                undone.push(page);
                Ok(())
            })
            .unwrap();
        assert_eq!(undone, [1]);
        writer.end_read();

        // Losing the index must not make the WAL recovery resurrect the rolled-back commit.
        recording.lock().unwrap().pages.clear();
        let mut peer = fixture.open(false, false);
        assert!(peer.begin_read().unwrap());
        assert_page(&mut peer, 1, 1, 7);
    }

    #[test]
    fn failed_writer_and_reader_unlocks_are_retried_by_transaction_cleanup() {
        let (fixture, recording) = Fixture::recording();
        let mut wal = fixture.open(false, false);
        let mut peer = fixture.open(false, false);
        wal.begin_read().unwrap();
        wal.begin_write().unwrap();
        recording.lock().unwrap().fail_unlock = Some((WAL_WRITE_LOCK, 1, ShmLock::UnlockExclusive));
        assert_eq!(wal.end_write().unwrap_err().code, IOERR_SHMLOCK);
        peer.begin_read().unwrap();
        assert_eq!(peer.begin_write().unwrap_err().code, ResultCode::BUSY);
        wal.end_write().unwrap();
        peer.begin_write().unwrap();
        peer.end_read();

        recording.lock().unwrap().fail_unlock = Some((read_lock(0), 1, ShmLock::UnlockShared));
        wal.end_read();
        peer.lock_exclusive(read_lock(0), 1).unwrap();
        peer.unlock_exclusive(read_lock(0), 1).unwrap();
    }

    #[test]
    fn failed_restart_reader_unlock_preserves_the_backfilled_snapshot_for_rollback() {
        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        commit_page(&mut writer, 7);
        checkpoint(&mut writer, CheckpointMode::Passive).unwrap();
        writer.begin_read().unwrap();
        assert_eq!(writer.reader, Some(0));
        writer.begin_write().unwrap();
        recording.lock().unwrap().fail_unlock = Some((read_lock(0), 1, ShmLock::UnlockShared));
        let mut frames = [WalFrame {
            page: 1,
            data: &[8; 512],
        }]
        .into_iter();
        assert_eq!(
            writer
                .write_frames(NonZeroU32::new(512).unwrap(), &mut frames, 1, true, 0)
                .unwrap_err()
                .code,
            IOERR_SHMLOCK
        );
        writer.undo(&mut |_| panic!("no frames were appended")).unwrap();
        assert_eq!(writer.find_frame(1).unwrap(), None);
        assert_eq!(fs::read(fixture.dir.join("db")).unwrap(), [7; 512]);
        writer.end_read();
        assert!(writer.reader.is_none());
    }

    #[test]
    fn cleanup_releases_failed_recovery_range_and_checkpoint_unlocks() {
        let (fixture, recording) = Fixture::recording();
        let mut wal = fixture.open(false, false);
        let mut peer = fixture.open(false, false);
        recording.lock().unwrap().fail_unlock =
            Some((WAL_ALL_BUT_WRITE, 2, ShmLock::UnlockExclusive));
        assert_eq!(wal.begin_read().unwrap_err().code, IOERR_SHMLOCK);
        assert_eq!(
            checkpoint(&mut peer, CheckpointMode::Passive).unwrap(),
            CheckpointOutcome::Busy(None)
        );
        wal.end_read();
        assert_eq!(
            checkpoint(&mut peer, CheckpointMode::Passive)
                .unwrap()
                .status(),
            ResultCode::OK
        );

        recording.lock().unwrap().fail_unlock = Some((WAL_CKPT_LOCK, 1, ShmLock::UnlockExclusive));
        assert_eq!(
            checkpoint(&mut wal, CheckpointMode::Passive)
                .unwrap_err()
                .code,
            IOERR_SHMLOCK
        );
        assert_eq!(
            checkpoint(&mut peer, CheckpointMode::Passive).unwrap(),
            CheckpointOutcome::Busy(None)
        );
        wal.end_read();
        assert_eq!(
            checkpoint(&mut peer, CheckpointMode::Passive)
                .unwrap()
                .status(),
            ResultCode::OK
        );
    }

    #[test]
    fn checkpoint_sync_failure_reports_done_without_start_or_backfill() {
        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        commit_page(&mut writer, 7);
        let mut wal = fixture.open(false, false);
        recording.lock().unwrap().fail_sync = true;

        assert_eq!(
            checkpoint(&mut wal, CheckpointMode::Passive)
                .unwrap_err()
                .code,
            IOERR_FSYNC
        );
        assert_eq!(
            recording.lock().unwrap().events,
            [
                Event::Unfetch,
                Event::WalSync,
                Event::CheckpointControl(FCNTL_CKPT_DONE)
            ]
        );
        assert_eq!(wal.index_word(BACKFILL_ATTEMPTED).unwrap(), 1);
        assert_eq!(wal.index_word(BACKFILL).unwrap(), 0);
    }

    #[test]
    fn failed_mapping_invalidation_does_not_abort_checkpoint() {
        struct RestoreLog(Option<LogSink>);

        impl Drop for RestoreLog {
            fn drop(&mut self) {
                SQLITE3_CONFIG.write().unwrap().log = self.0.take();
            }
        }

        let (fixture, recording) = Fixture::recording();
        let mut writer = fixture.open(false, false);
        commit_page(&mut writer, 7);
        let mut wal = fixture.open(false, false);
        recording.lock().unwrap().fail_unfetch = true;
        let codes = Arc::new(Mutex::new(Vec::new()));
        let test_thread = std::thread::current().id();
        let sink: LogSink = Arc::new({
            let codes = codes.clone();
            move |code, _| {
                if std::thread::current().id() == test_thread {
                    codes.lock().unwrap().push(code);
                }
            }
        });
        let _restore = RestoreLog(SQLITE3_CONFIG.write().unwrap().log.replace(sink));

        assert_eq!(
            checkpoint(&mut wal, CheckpointMode::Passive).unwrap(),
            CheckpointOutcome::Complete(Some(CheckpointFrames {
                log: 1,
                backfilled: 1
            })),
        );
        assert_eq!(
            recording.lock().unwrap().events,
            [
                Event::Unfetch,
                Event::WalSync,
                Event::CheckpointControl(FCNTL_CKPT_START),
                Event::DbWrite,
                Event::CheckpointControl(FCNTL_CKPT_DONE),
            ]
        );
        assert_eq!(fs::read(fixture.dir.join("db")).unwrap(), [7; 512]);
        assert_eq!(*codes.lock().unwrap(), []);
    }
}
