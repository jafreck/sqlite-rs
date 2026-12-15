//! The safe VFS protocol and process-wide registry.

#![forbid(unsafe_code)]

pub use crate::os_common;
use crate::os_common::Faults;
pub use crate::os_unix::part_02 as os_unix;
use core::global::SQLITE3_CONFIG;
pub use core::global::{PENDING_BYTE, RESERVED_BYTE, SHARED_FIRST, SHARED_SIZE, WAL_LOCK_COUNT};
use core::malloc::sqlite3_malloc;
use core::random::EntropySource;
use core::sqliteint::{DbError, DbResult, FileName, ResultCode, UriParameter};
use core::vdbemem::real_to_i64;
use std::any::Any;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Duration;

#[cfg(target_os = "macos")]
pub const SQLITE_MAX_PATHLEN: usize = 1024;
#[cfg(not(target_os = "macos"))]
pub const SQLITE_MAX_PATHLEN: usize = 4096;
pub const SQLITE_MAX_SYMLINK: usize = 200;
pub const SQLITE_DEFAULT_SECTOR_SIZE: u32 = 4096;
pub const SQLITE_TEMP_FILE_PREFIX: &str = "etilqs_";
pub const SQLITE_FCNTL_DB_UNCHANGED: i32 = 0xca09_3fa0_u32 as i32;

pub const IOERR_READ: ResultCode = ioerr(1);
pub const IOERR_SHORT_READ: ResultCode = ioerr(2);
pub const IOERR_WRITE: ResultCode = ioerr(3);
pub const IOERR_FSYNC: ResultCode = ioerr(4);
pub const IOERR_DIR_FSYNC: ResultCode = ioerr(5);
pub const IOERR_TRUNCATE: ResultCode = ioerr(6);
pub const IOERR_FSTAT: ResultCode = ioerr(7);
pub const IOERR_UNLOCK: ResultCode = ioerr(8);
pub const IOERR_RDLOCK: ResultCode = ioerr(9);
pub const IOERR_DELETE: ResultCode = ioerr(10);
pub const IOERR_ACCESS: ResultCode = ioerr(13);
pub const IOERR_CHECKRESERVEDLOCK: ResultCode = ioerr(14);
pub const IOERR_LOCK: ResultCode = ioerr(15);
pub const IOERR_SHMOPEN: ResultCode = ioerr(18);
pub const IOERR_SHMSIZE: ResultCode = ioerr(19);
pub const IOERR_SHMLOCK: ResultCode = ioerr(20);
pub const IOERR_SHMMAP: ResultCode = ioerr(21);
pub const IOERR_DELETE_NOENT: ResultCode = ioerr(23);
pub const IOERR_MMAP: ResultCode = ioerr(24);
pub const IOERR_GETTEMPPATH: ResultCode = ioerr(25);
pub const READONLY_DIRECTORY: ResultCode = ResultCode(ResultCode::READONLY.0 | (6 << 8));

const fn ioerr(subcode: i32) -> ResultCode {
    ResultCode(ResultCode::IOERR.0 | (subcode << 8))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum LockLevel {
    None = 0,
    Shared = 1,
    Reserved = 2,
    Pending = 3,
    Exclusive = 4,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Exists,
    ReadWrite,
    ReadOnly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenFlags(u32);

impl OpenFlags {
    pub const READ_ONLY: Self = Self(0x0000_0001);
    pub const READ_WRITE: Self = Self(0x0000_0002);
    pub const CREATE: Self = Self(0x0000_0004);
    pub const DELETE_ON_CLOSE: Self = Self(0x0000_0008);
    pub const EXCLUSIVE: Self = Self(0x0000_0010);
    pub const AUTO_PROXY: Self = Self(0x0000_0020);
    pub const URI: Self = Self(0x0000_0040);
    pub const MAIN_DB: Self = Self(0x0000_0100);
    pub const TEMP_DB: Self = Self(0x0000_0200);
    pub const TRANSIENT_DB: Self = Self(0x0000_0400);
    pub const MAIN_JOURNAL: Self = Self(0x0000_0800);
    pub const TEMP_JOURNAL: Self = Self(0x0000_1000);
    pub const SUBJOURNAL: Self = Self(0x0000_2000);
    pub const SUPER_JOURNAL: Self = Self(0x0000_4000);
    pub const WAL: Self = Self(0x0008_0000);
    pub const NO_FOLLOW: Self = Self(0x0100_0000);

    pub const fn from_bits(bits: u32) -> Self {
        Self(bits)
    }

    pub const fn bits(self) -> u32 {
        self.0
    }

    pub const fn contains(self, flags: Self) -> bool {
        self.0 & flags.0 == flags.0
    }

    pub const fn file_type(self) -> Self {
        Self(self.0 & 0x000f_ff00)
    }

    pub(crate) const fn read_only(self) -> Self {
        Self((self.0 & !(Self::READ_WRITE.0 | Self::CREATE.0)) | Self::READ_ONLY.0)
    }
}

impl std::ops::BitOr for OpenFlags {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SyncFlags(u32);

impl SyncFlags {
    pub const NORMAL: Self = Self(0x02);
    pub const FULL: Self = Self(0x03);
    pub const DATA_ONLY: Self = Self(0x10);

    pub const fn from_bits(bits: u32) -> Self {
        Self(bits)
    }

    pub const fn bits(self) -> u32 {
        self.0
    }
}

impl std::ops::BitOr for SyncFlags {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShmLock {
    LockShared,
    UnlockShared,
    LockExclusive,
    UnlockExclusive,
}

impl ShmLock {
    pub fn validate(self, slot: usize, count: usize) -> DbResult<()> {
        if count == 0
            || slot >= WAL_LOCK_COUNT
            || count > WAL_LOCK_COUNT - slot
            || (count != 1 && matches!(self, Self::LockShared | Self::UnlockShared))
        {
            return Err(DbError::new(IOERR_SHMLOCK, "invalid WAL lock range"));
        }
        Ok(())
    }
}

/// A scoped WAL-index view. No mapped address leaves the file implementation.
pub trait ShmRegion {
    fn len(&self) -> usize;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn read(&self, offset: usize, output: &mut [u8]) -> DbResult<()>;
    fn write(&mut self, offset: usize, input: &[u8]) -> DbResult<()>;
}

pub enum ShmMapping<'a> {
    Unmapped,
    ReadOnlyUnmapped,
    ReadOnly(&'a dyn ShmRegion),
    ReadWrite(&'a mut dyn ShmRegion),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IoMethods {
    pub version: u8,
    pub shared_memory: bool,
}

impl IoMethods {
    pub const V1: Self = Self {
        version: 1,
        shared_memory: false,
    };

    pub const V3_NO_SHM: Self = Self {
        version: 3,
        shared_memory: false,
    };
}

pub enum FileControl<'a> {
    LockState(&'a mut LockLevel),
    GetLockProxyFile(&'a mut Option<PathBuf>),
    SetLockProxyFile(Option<&'a Path>),
    LastErrno(&'a mut i32),
    MmapSize(&'a mut i64),
    DbUnchanged,
    Custom {
        opcode: i32,
        argument: &'a mut dyn Any,
    },
}

impl FileControl<'_> {
    pub const fn opcode(&self) -> i32 {
        match self {
            Self::LockState(_) => 1,
            Self::GetLockProxyFile(_) => 2,
            Self::SetLockProxyFile(_) => 3,
            Self::LastErrno(_) => 4,
            Self::MmapSize(_) => 18,
            Self::DbUnchanged => SQLITE_FCNTL_DB_UNCHANGED,
            Self::Custom { opcode, .. } => *opcode,
        }
    }
}

pub trait VfsFile: Any + Send {
    fn close(self: Box<Self>) -> DbResult<()>;
    fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()>;
    fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()>;
    fn truncate(&mut self, size: u64) -> DbResult<()>;
    fn sync(&mut self, flags: SyncFlags) -> DbResult<()>;
    fn file_size(&mut self) -> DbResult<u64>;
    fn lock(&mut self, level: LockLevel) -> DbResult<()>;
    fn unlock(&mut self, level: LockLevel) -> DbResult<()>;
    fn check_reserved_lock(&mut self) -> DbResult<bool>;

    fn io_methods(&self) -> IoMethods {
        IoMethods::V1
    }

    fn file_control(&mut self, _control: FileControl<'_>) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::NOTFOUND,
            "unknown VFS file control",
        ))
    }

    fn sector_size(&self) -> u32 {
        SQLITE_DEFAULT_SECTOR_SIZE
    }

    fn device_characteristics(&self) -> u32 {
        0
    }

    fn shm_map(
        &mut self,
        _page: u32,
        _page_size: usize,
        _extend: bool,
    ) -> DbResult<ShmMapping<'_>> {
        Err(DbError::new(
            IOERR_SHMMAP,
            "VFS does not support WAL shared memory",
        ))
    }

    fn shm_lock(&mut self, _slot: usize, _count: usize, _lock: ShmLock) -> DbResult<()> {
        Err(DbError::new(
            IOERR_SHMLOCK,
            "VFS does not support WAL shared memory",
        ))
    }

    fn shm_barrier(&self) {
        std::sync::atomic::fence(std::sync::atomic::Ordering::SeqCst);
    }

    fn shm_unmap(&mut self, _delete: bool) -> DbResult<()> {
        Ok(())
    }

    // The borrow is the fetch reference; releasing it needs no separate pointer.
    fn fetch(&mut self, _offset: u64, _len: usize) -> DbResult<Option<&[u8]>> {
        Ok(None)
    }

    fn unfetch(&mut self) -> DbResult<()> {
        Ok(())
    }

    fn is_memory_journal(&self) -> bool {
        false
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct FullPath {
    pub path: PathBuf,
    pub resolved_symlink: bool,
}

/// Dynamic libraries and their symbols are owned by the ABI adapter, not the engine.
pub trait ExtensionLibrary: Send {
    fn symbol(&self, name: &[u8]) -> DbResult<Box<dyn Any + Send>>;
    fn close(self: Box<Self>);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PagerFileKind {
    Database,
    Journal,
    Wal,
}

/// The exact names owned by a pager for a named database and its companions.
#[derive(Clone, Copy, Debug)]
pub struct PagerOpenNames<'a> {
    pub kind: PagerFileKind,
    pub database: &'a FileName,
    pub journal: &'a FileName,
    pub wal: &'a FileName,
}

impl<'a> PagerOpenNames<'a> {
    pub fn active_name(&self) -> &'a FileName {
        match self.kind {
            PagerFileKind::Database => self.database,
            PagerFileKind::Journal => self.journal,
            PagerFileKind::Wal => self.wal,
        }
    }

    /// The database URI parameters apply regardless of the active file kind.
    pub fn uri_parameters(&self) -> &'a [UriParameter] {
        &self.database.parameters
    }
}

pub trait Vfs: Send + Sync {
    fn name(&self) -> &[u8];
    fn max_pathname(&self) -> usize;
    fn open(
        &self,
        path: Option<&FileName>,
        flags: OpenFlags,
    ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)>;
    fn access(&self, path: &Path, mode: Access) -> DbResult<bool>;
    fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath>;
    fn randomness(&self, output: &mut [u8]) -> DbResult<usize>;
    fn sleep(&self, duration: Duration) -> Duration;
    fn current_time(&self) -> DbResult<f64>;

    /// Open with access to all pager filenames. The default forwards the
    /// original active name to `open`; `flags` describes that active file.
    fn open_with_pager_names(
        &self,
        names: PagerOpenNames<'_>,
        flags: OpenFlags,
    ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
        self.open(Some(names.active_name()), flags)
    }

    fn delete(&self, _path: &Path, _sync_directory: bool) -> DbResult<()> {
        Ok(())
    }

    fn dl_open(&self, _path: &Path) -> DbResult<Box<dyn ExtensionLibrary>> {
        Err(DbError::new(
            ResultCode::ERROR,
            "VFS does not support dynamic loading",
        ))
    }

    fn last_error(&self) -> i32 {
        0
    }

    fn version(&self) -> u8 {
        1
    }

    fn current_time_int64(&self) -> Option<DbResult<i64>> {
        None
    }

    fn faults(&self) -> Option<&Arc<Faults>> {
        None
    }
}

pub struct VfsEntropy<'a>(pub &'a dyn Vfs);

impl EntropySource for VfsEntropy<'_> {
    fn fill_entropy(&self, bytes: &mut [u8]) -> DbResult<()> {
        os_randomness(self.0, bytes).map(|_| ())
    }
}

/// An opened file with the dispatch and lifetime rules of sqlite3Os*.
pub struct OsFile {
    file: Option<Box<dyn VfsFile>>,
    faults: Option<Arc<Faults>>,
}

impl OsFile {
    pub fn close(&mut self) {
        if let Some(file) = self.file.take() {
            let _ = file.close();
        }
    }

    pub fn close_free(mut self) {
        self.close();
    }

    pub fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
        self.malloc_test()?;
        self.file()?.read(offset, output)
    }

    pub fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()> {
        self.malloc_test()?;
        self.file()?.write(offset, input)
    }

    pub fn truncate(&mut self, size: u64) -> DbResult<()> {
        self.file()?.truncate(size)
    }

    pub fn sync(&mut self, flags: SyncFlags) -> DbResult<()> {
        self.malloc_test()?;
        if flags.bits() == 0 {
            return Ok(());
        }
        self.file()?.sync(flags)
    }

    pub fn file_size(&mut self) -> DbResult<u64> {
        self.malloc_test()?;
        self.file()?.file_size()
    }

    pub fn lock(&mut self, level: LockLevel) -> DbResult<()> {
        self.malloc_test()?;
        if level == LockLevel::None {
            return Err(DbError::new(ResultCode::MISUSE, "invalid lock request"));
        }
        self.file()?.lock(level)
    }

    pub fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
        if level > LockLevel::Shared {
            return Err(DbError::new(ResultCode::MISUSE, "invalid unlock request"));
        }
        self.file()?.unlock(level)
    }

    pub fn check_reserved_lock(&mut self) -> DbResult<bool> {
        self.malloc_test()?;
        self.file()?.check_reserved_lock()
    }

    pub fn file_control(&mut self, control: FileControl<'_>) -> DbResult<()> {
        if self.file.is_none() {
            return Err(DbError::new(ResultCode::NOTFOUND, "no VFS file methods"));
        }
        // COMMIT_PHASETWO, LOCK_TIMEOUT, CKPT_DONE, and CKPT_START are exempt.
        if !matches!(control.opcode(), 22 | 34 | 37 | 39) {
            self.malloc_test()?;
        }
        self.file()?.file_control(control)
    }

    pub fn file_control_hint(&mut self, control: FileControl<'_>) {
        if let Some(file) = &mut self.file {
            let _ = file.file_control(control);
        }
    }

    pub fn sector_size(&self) -> u32 {
        self.file
            .as_ref()
            .map_or(SQLITE_DEFAULT_SECTOR_SIZE, |file| file.sector_size())
    }

    pub fn device_characteristics(&self) -> u32 {
        self.file
            .as_ref()
            .map_or(0, |file| file.device_characteristics())
    }

    pub fn io_methods(&self) -> Option<IoMethods> {
        self.file.as_ref().map(|file| file.io_methods())
    }

    /// Access a known concrete file implementation without calling VFS code.
    pub fn downcast_file_mut<T: VfsFile>(&mut self) -> Option<&mut T> {
        let file: &mut dyn Any = self.file.as_deref_mut()?;
        file.downcast_mut()
    }

    pub fn shm_map(
        &mut self,
        page: u32,
        page_size: usize,
        extend: bool,
    ) -> DbResult<ShmMapping<'_>> {
        self.malloc_test()?;
        self.file()?.shm_map(page, page_size, extend)
    }

    pub fn shm_lock(&mut self, slot: usize, count: usize, lock: ShmLock) -> DbResult<()> {
        lock.validate(slot, count)?;
        self.file()?.shm_lock(slot, count, lock)
    }

    pub fn shm_barrier(&self) -> DbResult<()> {
        let file = self.file.as_ref().ok_or_else(closed_file)?;
        file.shm_barrier();
        Ok(())
    }

    pub fn shm_unmap(&mut self, delete: bool) -> DbResult<()> {
        self.file()?.shm_unmap(delete)
    }

    pub fn fetch(&mut self, offset: u64, len: usize) -> DbResult<Option<&[u8]>> {
        self.malloc_test()?;
        self.file()?.fetch(offset, len)
    }

    pub fn unfetch(&mut self) -> DbResult<()> {
        self.file()?.unfetch()
    }

    fn file(&mut self) -> DbResult<&mut (dyn VfsFile + 'static)> {
        self.file.as_deref_mut().ok_or_else(closed_file)
    }

    fn malloc_test(&self) -> DbResult<()> {
        if let (Some(faults), Some(file)) = (&self.faults, &self.file) {
            if !file.is_memory_journal() {
                faults.malloc(ResultCode::IOERR_NOMEM)?;
            }
        }
        Ok(())
    }
}

impl Drop for OsFile {
    fn drop(&mut self) {
        self.close();
    }
}

fn closed_file() -> DbError {
    DbError::new(ResultCode::MISUSE, "VFS file is closed")
}

fn malloc_test(vfs: &dyn Vfs) -> DbResult<()> {
    if let Some(faults) = vfs.faults() {
        faults.malloc(ResultCode::IOERR_NOMEM)?;
    }
    Ok(())
}

pub fn os_open(
    vfs: &dyn Vfs,
    name: Option<&FileName>,
    flags: OpenFlags,
) -> DbResult<(OsFile, OpenFlags)> {
    os_open_inner(vfs, name.is_some(), flags, |flags| vfs.open(name, flags))
}

/// Open a pager file without discarding its related paths or URI parameters.
pub fn os_open_with_pager_names(
    vfs: &dyn Vfs,
    names: PagerOpenNames<'_>,
    flags: OpenFlags,
) -> DbResult<(OsFile, OpenFlags)> {
    os_open_inner(vfs, true, flags, |flags| {
        vfs.open_with_pager_names(names, flags)
    })
}

fn os_open_inner(
    vfs: &dyn Vfs,
    named: bool,
    flags: OpenFlags,
    open: impl FnOnce(OpenFlags) -> DbResult<(Box<dyn VfsFile>, OpenFlags)>,
) -> DbResult<(OsFile, OpenFlags)> {
    malloc_test(vfs)?;
    let flags = OpenFlags::from_bits(flags.bits() & 0x0108_7f7f);
    if !named && !flags.contains(OpenFlags::EXCLUSIVE) {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "unnamed files must be opened exclusively",
        ));
    }
    let (file, actual) = open(flags)?;
    Ok((
        OsFile {
            file: Some(file),
            faults: vfs.faults().cloned(),
        },
        actual,
    ))
}

pub fn os_open_malloc(
    vfs: &dyn Vfs,
    name: Option<&FileName>,
    flags: OpenFlags,
) -> DbResult<(OsFile, OpenFlags)> {
    // The backend owns allocation; stable Rust cannot allocate a Box fallibly.
    if let Some(faults) = vfs.faults() {
        faults.malloc(ResultCode::NOMEM)?;
    }
    os_open(vfs, name, flags)
}

pub fn os_delete(vfs: &dyn Vfs, path: &Path, sync_directory: bool) -> DbResult<()> {
    malloc_test(vfs)?;
    vfs.delete(path, sync_directory)
}

pub fn os_access(vfs: &dyn Vfs, path: &Path, mode: Access) -> DbResult<bool> {
    malloc_test(vfs)?;
    vfs.access(path, mode)
}

pub fn os_full_pathname(vfs: &dyn Vfs, path: &Path, capacity: usize) -> DbResult<FullPath> {
    malloc_test(vfs)?;
    vfs.full_pathname(path, capacity)
}

pub fn os_dl_open(vfs: &dyn Vfs, path: &Path) -> DbResult<Box<dyn ExtensionLibrary>> {
    vfs.dl_open(path)
}

pub fn os_dl_error(error: Option<&DbError>, output: &mut [u8]) {
    if let (Some(error), Some((last, output))) = (error, output.split_last_mut()) {
        let bytes = error.message_bytes();
        let len = bytes
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(bytes.len())
            .min(output.len());
        output[..len].copy_from_slice(&bytes[..len]);
        if let Some(nul) = output.get_mut(len) {
            *nul = 0;
        } else {
            *last = 0;
        }
    }
}

pub fn os_dl_sym(library: &dyn ExtensionLibrary, symbol: &[u8]) -> DbResult<Box<dyn Any + Send>> {
    library.symbol(symbol)
}

pub fn os_dl_close(library: Box<dyn ExtensionLibrary>) {
    library.close();
}

pub fn os_randomness(vfs: &dyn Vfs, output: &mut [u8]) -> DbResult<usize> {
    let seed = SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration")
        .prng_seed;
    if seed == 0 {
        return vfs.randomness(output);
    }
    output.fill(0);
    let len = output.len().min(size_of::<u32>());
    output[..len].copy_from_slice(&seed.to_ne_bytes()[..len]);
    Ok(0)
}

pub fn os_sleep(vfs: &dyn Vfs, duration: Duration) -> Duration {
    vfs.sleep(duration)
}

pub fn os_get_last_error(vfs: &dyn Vfs) -> i32 {
    vfs.last_error()
}

pub fn os_current_time_int64(vfs: &dyn Vfs) -> DbResult<i64> {
    if vfs.version() >= 2 {
        if let Some(result) = vfs.current_time_int64() {
            return result;
        }
    }
    vfs.current_time()
        .map(|day| real_to_i64(day * 86_400_000.0))
}

#[derive(Default)]
pub struct VfsRegistry {
    entries: Vec<RegisteredVfs>,
}

struct RegisteredVfs {
    vfs: Arc<dyn Vfs>,
    name: Vec<u8>,
}

impl RegisteredVfs {
    fn new(vfs: Arc<dyn Vfs>, name: &[u8]) -> DbResult<Self> {
        let mut stored = Vec::new();
        stored.try_reserve_exact(name.len())?;
        stored.extend_from_slice(name);
        Ok(Self { vfs, name: stored })
    }

    fn snapshot(vfs: Arc<dyn Vfs>) -> DbResult<Self> {
        Self::new(Arc::clone(&vfs), vfs.name())
    }
}

impl VfsRegistry {
    pub fn find(&self, name: Option<&[u8]>) -> Option<Arc<dyn Vfs>> {
        self.entries
            .iter()
            .find(|entry| name.is_none_or(|name| entry.name == name))
            .map(|entry| Arc::clone(&entry.vfs))
    }

    pub fn register(&mut self, vfs: Arc<dyn Vfs>, make_default: bool) -> DbResult<()> {
        self.insert(RegisteredVfs::snapshot(vfs)?, make_default)
    }

    pub(crate) fn register_named(
        &mut self,
        vfs: Arc<dyn Vfs>,
        name: &[u8],
        make_default: bool,
    ) -> DbResult<()> {
        self.insert(RegisteredVfs::new(vfs, name)?, make_default)
    }

    fn insert(&mut self, entry: RegisteredVfs, make_default: bool) -> DbResult<()> {
        if !self.unlink(&entry.vfs) {
            self.entries.try_reserve(1)?;
        }
        let index = usize::from(!make_default && !self.entries.is_empty());
        self.entries.insert(index, entry);
        Ok(())
    }

    pub fn unregister(&mut self, vfs: &Arc<dyn Vfs>) {
        self.unlink(vfs);
    }

    fn unlink(&mut self, vfs: &Arc<dyn Vfs>) -> bool {
        if let Some(index) = self
            .entries
            .iter()
            .position(|entry| Arc::ptr_eq(&entry.vfs, vfs))
        {
            self.entries.remove(index);
            return true;
        }
        false
    }
}

#[derive(Default)]
struct GlobalRegistry {
    initialized: bool,
    registry: VfsRegistry,
}

static VFS_LIST: Mutex<Option<GlobalRegistry>> = Mutex::new(None);

fn with_registry<T>(op: impl FnOnce(&mut VfsRegistry) -> DbResult<T>) -> DbResult<T> {
    let mut list = VFS_LIST.lock().expect("VFS registry");
    let state = list.get_or_insert_with(GlobalRegistry::default);
    if !state.initialized {
        os_unix::register_builtins(&mut state.registry)?;
        state.initialized = true;
    }
    op(&mut state.registry)
}

pub fn os_init() -> DbResult<()> {
    let probe = sqlite3_malloc(10)?;
    if probe.is_none() {
        return Err(DbError::new(
            ResultCode::NOMEM,
            "VFS initialization allocation failed",
        ));
    }
    drop(probe);
    sqlite3_os_init()
}

pub fn sqlite3_os_init() -> DbResult<()> {
    with_registry(|_| Ok(()))
}

pub fn sqlite3_os_end() {
    if let Some(state) = VFS_LIST.lock().expect("VFS registry").as_mut() {
        state.initialized = false;
    }
}

pub fn vfs_find(name: Option<&[u8]>) -> DbResult<Option<Arc<dyn Vfs>>> {
    with_registry(|registry| Ok(registry.find(name)))
}

pub fn vfs_register(vfs: Arc<dyn Vfs>, make_default: bool) -> DbResult<()> {
    let entry = RegisteredVfs::snapshot(vfs)?;
    with_registry(|registry| registry.insert(entry, make_default))
}

pub fn vfs_unregister(vfs: &Arc<dyn Vfs>) -> DbResult<()> {
    with_registry(|registry| {
        registry.unregister(vfs);
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unix_backend_uses_the_same_fault_hooks_through_both_module_paths() {
        let faults: Arc<os_common::Faults> =
            Arc::new(crate::os_common::Faults::new(os_common::FaultState {
                malloc_pending: 1,
                ..Default::default()
            }));
        let vfs: os_unix::UnixVfs =
            crate::os_unix::part_02::UnixVfs::default().with_faults(Arc::clone(&faults));
        let error = os_access(&vfs, Path::new("."), Access::Exists).unwrap_err();
        assert_eq!(error.code, ResultCode::IOERR_NOMEM);
        assert_eq!(faults.snapshot().malloc_pending, 0);
    }

    #[test]
    fn registry_preserves_identity_and_default_priority() {
        let mut registry = VfsRegistry::default();
        let first: Arc<dyn Vfs> =
            Arc::new(os_unix::UnixVfs::new(b"first", os_unix::LockingStyle::None));
        let second: Arc<dyn Vfs> =
            Arc::new(os_unix::UnixVfs::new(b"same", os_unix::LockingStyle::None));
        let third: Arc<dyn Vfs> =
            Arc::new(os_unix::UnixVfs::new(b"same", os_unix::LockingStyle::None));
        registry.register(Arc::clone(&first), false).unwrap();
        registry.register(Arc::clone(&second), false).unwrap();
        registry.register(Arc::clone(&third), false).unwrap();
        assert!(Arc::ptr_eq(&registry.find(None).unwrap(), &first));
        assert!(Arc::ptr_eq(&registry.find(Some(b"same")).unwrap(), &third));
        registry.register(Arc::clone(&second), true).unwrap();
        assert!(Arc::ptr_eq(&registry.find(None).unwrap(), &second));
        registry.unregister(&second);
        assert!(Arc::ptr_eq(&registry.find(Some(b"same")).unwrap(), &third));
        registry.unregister(&third);
        assert!(registry.find(Some(b"same")).is_none());
    }

    #[test]
    fn loader_error_only_changes_buffer_when_error_exists_and_nul_terminates() {
        let mut bytes = [b'!'; 4];
        os_dl_error(None, &mut bytes);
        assert_eq!(&bytes, b"!!!!");
        let error = DbError::from_bytes(ResultCode::ERROR, &b"bad\0ignored"[..]);
        os_dl_error(Some(&error), &mut bytes[..3]);
        assert_eq!(&bytes, b"ba\0!");
        os_dl_error(Some(&error), &mut bytes);
        assert_eq!(&bytes, b"bad\0");
    }

    #[test]
    fn wal_lock_range_rejects_shared_groups_and_overflow() {
        ShmLock::LockExclusive.validate(0, 8).unwrap();
        ShmLock::UnlockShared.validate(7, 1).unwrap();
        for (lock, slot, count) in [
            (ShmLock::LockShared, 0, 2),
            (ShmLock::UnlockExclusive, 7, 2),
            (ShmLock::LockExclusive, 0, 0),
            (ShmLock::LockExclusive, 1, usize::MAX),
        ] {
            assert_eq!(lock.validate(slot, count).unwrap_err().code, IOERR_SHMLOCK);
        }
    }
}
