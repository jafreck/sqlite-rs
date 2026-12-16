//! Memory-backed database files and the storage side of image transfer.

use crate::btmutex::BtreeGuard;
use crate::btree::transaction::{begin_transaction, commit, BeginOptions, CommitOptions};
use crate::btree::{Btree, TransactionRequest, TransactionState};
use crate::pager::commit::set_builtin_memdb_vfs;
use crate::pager::{lock_database_file, Pager, Pgno};
use core::global::SQLITE3_CONFIG;
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{BusyHandler, DbError, DbResult, FileName, ResultCode};
use std::ffi::OsString;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock, RwLock, Weak};
use std::time::Duration;
use vfs::os::{
    os_current_time_int64, vfs_find, vfs_register, Access, ExtensionLibrary, FileControl, FullPath,
    IoMethods, LockLevel, OpenFlags, SyncFlags, Vfs, VfsFile, IOERR_SHORT_READ, IOERR_WRITE,
};

const OPEN_MEMORY: OpenFlags = OpenFlags::from_bits(0x80);
const MAX_PATHNAME: usize = 1024;
const IOCAP_MEMDB: u32 = 0x0001 | 0x0200 | 0x0400 | 0x1000;
const FCNTL_VFSNAME: i32 = 12;
const FCNTL_SIZE_LIMIT: i32 = 36;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DeserializeFlags(u32);

impl DeserializeFlags {
    pub const FREE_ON_CLOSE: Self = Self(1);
    pub const RESIZABLE: Self = Self(2);
    pub const READ_ONLY: Self = Self(4);

    pub const fn from_bits(bits: u32) -> Self {
        Self(bits)
    }

    pub const fn contains(self, flags: Self) -> bool {
        self.0 & flags.0 == flags.0
    }
}

/// A backing buffer and its logical size, independent of the writable capacity.
#[derive(Debug)]
pub struct MemImage {
    buffer: Arc<dyn ImageBuffer>,
    size: usize,
    flags: DeserializeFlags,
}

impl MemImage {
    pub fn new(buffer: Vec<u8>, size: i64, flags: DeserializeFlags) -> DbResult<Self> {
        Self::with_buffer(Arc::new(buffer), size, flags)
    }

    pub fn with_buffer(
        buffer: Arc<dyn ImageBuffer>,
        size: i64,
        flags: DeserializeFlags,
    ) -> DbResult<Self> {
        let size = usize::try_from(size)
            .ok()
            .filter(|&size| size <= buffer.as_ref().as_ref().len())
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "invalid deserialized image size"))?;
        Ok(Self {
            buffer,
            size,
            flags,
        })
    }
}

/// Backing storage can provide a larger writable capacity than its initialized
/// prefix. The ABI layer owns any foreign allocation and its release policy.
pub trait ImageBuffer: AsRef<[u8]> + std::fmt::Debug + Send + Sync {
    fn capacity(&self) -> usize;
    fn grow(&mut self, size: usize) -> DbResult<()>;
    fn writable_prefix(&mut self, len: usize) -> &mut [u8];
}

impl ImageBuffer for Vec<u8> {
    fn capacity(&self) -> usize {
        self.len()
    }

    fn grow(&mut self, size: usize) -> DbResult<()> {
        self.try_reserve_exact(size - self.len())?;
        self.resize(size, 0);
        Ok(())
    }

    fn writable_prefix(&mut self, len: usize) -> &mut [u8] {
        &mut self[..len]
    }
}

/// A no-copy lease on the contiguous image. Later writes cannot mutate it.
#[derive(Debug)]
pub struct MemImageView {
    buffer: Arc<dyn ImageBuffer>,
    size: usize,
}

impl AsRef<[u8]> for MemImageView {
    fn as_ref(&self) -> &[u8] {
        &self.buffer.as_ref().as_ref()[..self.size]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SerializeMode {
    Copy,
    NoCopy,
}

#[derive(Debug)]
pub enum SerializedBytes {
    Owned(Vec<u8>),
    Borrowed(MemImageView),
}

impl AsRef<[u8]> for SerializedBytes {
    fn as_ref(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Borrowed(view) => view.as_ref(),
        }
    }
}

fn configured_limit() -> i64 {
    SQLITE3_CONFIG.read().expect("SQLite config").memdb_max_size
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut output = Vec::new();
    output.try_reserve_exact(bytes.len())?;
    output.extend_from_slice(bytes);
    Ok(output)
}

fn not_found() -> DbError {
    DbError::new(ResultCode::NOTFOUND, "unknown memdb file control")
}

fn io_nomem(mut error: DbError) -> DbError {
    error.code = ResultCode::IOERR_NOMEM;
    error
}

struct MemStore {
    buffer: Arc<dyn ImageBuffer>,
    size: usize,
    limit: i64,
    flags: DeserializeFlags,
    readers: usize,
    writer: bool,
}

impl MemStore {
    fn new() -> Self {
        Self {
            buffer: Arc::new(Vec::new()),
            size: 0,
            limit: configured_limit(),
            flags: DeserializeFlags::from_bits(3),
            readers: 0,
            writer: false,
        }
    }

    fn from_image(image: MemImage) -> Self {
        Self {
            limit: configured_limit().max(image.buffer.capacity() as i64),
            buffer: image.buffer,
            size: image.size,
            flags: image.flags,
            readers: 0,
            writer: false,
        }
    }

    fn enlarge(&mut self, end: usize) -> DbResult<()> {
        let allocated = self.buffer.capacity();
        let new_size = if end > allocated {
            let limit = usize::try_from(self.limit.max(0)).unwrap_or(usize::MAX);
            if !self.flags.contains(DeserializeFlags::RESIZABLE) || end > limit {
                return Err(DbError::new(ResultCode::FULL, "memdb size limit exceeded"));
            }
            end.saturating_mul(2).min(limit)
        } else {
            allocated
        };
        if let Some(buffer) = Arc::get_mut(&mut self.buffer) {
            if new_size != allocated {
                buffer.grow(new_size).map_err(io_nomem)?;
            }
        } else {
            let mut buffer = Vec::new();
            buffer
                .try_reserve_exact(new_size)
                .map_err(|error| io_nomem(error.into()))?;
            buffer.extend_from_slice(&self.buffer.as_ref().as_ref()[..self.size]);
            buffer.resize(new_size, 0);
            self.buffer = Arc::new(buffer);
        }
        Ok(())
    }

    fn snapshot(&self) -> MemImageView {
        MemImageView {
            buffer: Arc::clone(&self.buffer),
            size: self.size,
        }
    }
}

struct SharedStore {
    name: Vec<u8>,
    store: Weak<Mutex<MemStore>>,
}

static MEM_FS: Mutex<Vec<SharedStore>> = Mutex::new(Vec::new());

enum Store {
    Private(MemStore),
    Shared(Arc<Mutex<MemStore>>),
}

pub struct MemFile {
    store: Option<Store>,
    lock: LockLevel,
}

impl MemFile {
    fn private_store(&mut self) -> DbResult<&mut MemStore> {
        match &mut self.store {
            Some(Store::Private(store)) => Ok(store),
            _ => Err(not_found()),
        }
    }

    fn install_image(&mut self, image: MemImage) -> DbResult<()> {
        let locked = self.lock != LockLevel::None;
        let store = self.private_store()?;
        if locked || store.size != 0 {
            return Err(DbError::new(ResultCode::BUSY, "memdb file is in use"));
        }
        *store = MemStore::from_image(image);
        Ok(())
    }

    pub fn from_image(image: MemImage) -> Self {
        Self {
            store: Some(Store::Private(MemStore::from_image(image))),
            lock: LockLevel::None,
        }
    }

    fn open(name: &[u8]) -> DbResult<Self> {
        let store = if name.len() > 1 && matches!(name[0], b'/' | b'\\') {
            let mut registry = MEM_FS.lock().expect("memdb registry");
            let existing = registry.iter().find(|entry| entry.name == name);
            let shared = if let Some(entry) = existing {
                entry.store.upgrade().expect("open named memdb")
            } else {
                registry.try_reserve(1)?;
                let name = copy_bytes(name)?;
                let shared = Arc::new(Mutex::new(MemStore::new()));
                registry.push(SharedStore {
                    name,
                    store: Arc::downgrade(&shared),
                });
                shared
            };
            Store::Shared(shared)
        } else {
            Store::Private(MemStore::new())
        };
        Ok(Self {
            store: Some(store),
            lock: LockLevel::None,
        })
    }

    fn with_store<T>(&mut self, operation: impl FnOnce(&mut MemStore) -> T) -> T {
        match self.store.as_mut().expect("open memdb file") {
            Store::Private(store) => operation(store),
            Store::Shared(store) => operation(&mut store.lock().expect("memdb store")),
        }
    }
}

impl Drop for MemFile {
    fn drop(&mut self) {
        self.unlock(LockLevel::None).expect("valid memdb unlock");
        if let Some(Store::Shared(shared)) = self.store.take() {
            let mut registry = MEM_FS.lock().expect("memdb registry");
            if Arc::strong_count(&shared) == 1 {
                let key = Arc::downgrade(&shared);
                registry.retain(|entry| !entry.store.ptr_eq(&key));
                if registry.is_empty() {
                    *registry = Vec::new();
                }
            }
            drop(shared);
        }
    }
}

impl VfsFile for MemFile {
    fn close(self: Box<Self>) -> DbResult<()> {
        drop(self);
        Ok(())
    }

    fn read(&mut self, offset: u64, output: &mut [u8]) -> DbResult<()> {
        self.with_store(|store| {
            let count = if offset < store.size as u64 {
                let offset = offset as usize;
                let count = output.len().min(store.size - offset);
                output[..count].copy_from_slice(&store.buffer.as_ref().as_ref()[offset..offset + count]);
                count
            } else {
                0
            };
            if count == output.len() && offset <= store.size as u64 {
                return Ok(());
            }
            output[count..].fill(0);
            Err(DbError::new(
                IOERR_SHORT_READ,
                "memdb read past end of file",
            ))
        })
    }

    fn write(&mut self, offset: u64, input: &[u8]) -> DbResult<()> {
        self.with_store(|store| {
            if store.flags.contains(DeserializeFlags::READ_ONLY) {
                return Err(DbError::new(IOERR_WRITE, "memdb image is read-only"));
            }
            let (start, end) = usize::try_from(offset)
                .ok()
                .and_then(|start| start.checked_add(input.len()).map(|end| (start, end)))
                .filter(|&(_, end)| i64::try_from(end).is_ok())
                .ok_or_else(|| DbError::new(ResultCode::FULL, "memdb write offset overflows"))?;
            if input.is_empty() && end <= store.size {
                return Ok(());
            }
            store.enlarge(end)?;
            let buffer = Arc::get_mut(&mut store.buffer).expect("unique memdb buffer");
            let buffer = buffer.writable_prefix(end);
            if start > store.size {
                buffer[store.size..start].fill(0);
            }
            buffer[start..end].copy_from_slice(input);
            store.size = store.size.max(end);
            Ok(())
        })
    }

    fn truncate(&mut self, size: u64) -> DbResult<()> {
        self.with_store(|store| {
            if size > store.size as u64 {
                return Err(DbError::new(
                    ResultCode::CORRUPT,
                    "memdb truncate would grow the file",
                ));
            }
            store.size = size as usize;
            Ok(())
        })
    }

    fn sync(&mut self, _: SyncFlags) -> DbResult<()> {
        Ok(())
    }

    fn file_size(&mut self) -> DbResult<u64> {
        Ok(self.with_store(|store| store.size as u64))
    }

    fn lock(&mut self, level: LockLevel) -> DbResult<()> {
        let old = self.lock;
        if level <= old {
            return Ok(());
        }
        self.with_store(|store| {
            if level > LockLevel::Shared && store.flags.contains(DeserializeFlags::READ_ONLY) {
                return Err(DbError::new(
                    ResultCode::READONLY,
                    "memdb image is read-only",
                ));
            }
            if level > LockLevel::Shared && old == LockLevel::None {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "memdb write lock requires a read lock",
                ));
            }
            let busy = match level {
                LockLevel::None => unreachable!(),
                LockLevel::Shared => {
                    if store.writer {
                        true
                    } else {
                        store.readers += 1;
                        false
                    }
                }
                LockLevel::Reserved | LockLevel::Pending => {
                    if old > LockLevel::Shared {
                        false
                    } else if store.writer {
                        true
                    } else {
                        store.writer = true;
                        false
                    }
                }
                LockLevel::Exclusive => {
                    if store.readers > 1 {
                        true
                    } else {
                        store.writer = true;
                        false
                    }
                }
            };
            if busy {
                Err(DbError::new(ResultCode::BUSY, "memdb file is locked"))
            } else {
                Ok(())
            }
        })?;
        self.lock = level;
        Ok(())
    }

    fn unlock(&mut self, level: LockLevel) -> DbResult<()> {
        if level > LockLevel::Shared {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "invalid memdb unlock level",
            ));
        }
        let old = self.lock;
        if level < old {
            self.with_store(|store| {
                if old > LockLevel::Shared {
                    store.writer = false;
                }
                if level == LockLevel::None {
                    store.readers -= 1;
                }
            });
            self.lock = level;
        }
        Ok(())
    }

    fn check_reserved_lock(&mut self) -> DbResult<bool> {
        Ok(self.with_store(|store| store.writer))
    }

    fn io_methods(&self) -> IoMethods {
        IoMethods::V3_NO_SHM
    }

    fn file_control(&mut self, control: FileControl<'_>) -> DbResult<()> {
        match control {
            FileControl::Custom {
                opcode: FCNTL_SIZE_LIMIT,
                argument,
            } => {
                let limit = argument.downcast_mut::<i64>().ok_or_else(not_found)?;
                self.with_store(|store| {
                    if *limit >= 0 {
                        store.limit = (*limit).max(store.size as i64);
                    }
                    *limit = store.limit;
                });
                Ok(())
            }
            FileControl::Custom {
                opcode: FCNTL_VFSNAME,
                argument,
            } => {
                let name = argument.downcast_mut::<Vec<u8>>().ok_or_else(not_found)?;
                self.with_store(|store| {
                    *name = match store.buffer.as_ref().as_ref().first() {
                        Some(first) => {
                            let mut address = format!("{first:p}");
                            address.make_ascii_uppercase();
                            format!("memdb({},{})", &address[2..], store.size)
                        }
                        None => format!("memdb(0,{})", store.size),
                    }
                    .into_bytes();
                });
                Ok(())
            }
            _ => Err(not_found()),
        }
    }

    fn device_characteristics(&self) -> u32 {
        IOCAP_MEMDB
    }

    fn fetch(&mut self, offset: u64, len: usize) -> DbResult<Option<&[u8]>> {
        let Some(Store::Private(store)) = &self.store else {
            return Ok(None);
        };
        if store.flags.contains(DeserializeFlags::RESIZABLE) {
            return Ok(None);
        }
        // The exclusive handle borrow replaces the C mapping reference count.
        Ok(usize::try_from(offset).ok().and_then(|start| {
            start
                .checked_add(len)
                .and_then(|end| store.buffer.as_ref().as_ref()[..store.size].get(start..end))
        }))
    }
}

pub struct MemVfs {
    lower: RwLock<Arc<dyn Vfs>>,
}

impl MemVfs {
    pub fn new(lower: Arc<dyn Vfs>) -> Self {
        Self {
            lower: RwLock::new(lower),
        }
    }

    fn lower(&self) -> Arc<dyn Vfs> {
        Arc::clone(&self.lower.read().expect("memdb lower VFS"))
    }
}

impl Vfs for MemVfs {
    fn name(&self) -> &[u8] {
        b"memdb"
    }

    fn max_pathname(&self) -> usize {
        MAX_PATHNAME
    }

    fn open(
        &self,
        path: Option<&FileName>,
        flags: OpenFlags,
    ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
        let name = path.map_or(&[][..], |name| name.path.as_ref());
        Ok((Box::new(MemFile::open(name)?), flags | OPEN_MEMORY))
    }

    fn access(&self, _: &Path, _: Access) -> DbResult<bool> {
        Ok(false)
    }

    fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
        let bytes = path.as_os_str().as_bytes();
        let len = bytes.len().min(capacity.saturating_sub(1));
        Ok(FullPath {
            path: OsString::from_vec(copy_bytes(&bytes[..len])?).into(),
            resolved_symlink: false,
        })
    }

    fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
        self.lower().randomness(output)
    }

    fn sleep(&self, duration: Duration) -> Duration {
        self.lower().sleep(duration)
    }

    fn dl_open(&self, path: &Path) -> DbResult<Box<dyn ExtensionLibrary>> {
        self.lower().dl_open(path)
    }

    fn last_error(&self) -> i32 {
        self.lower().last_error()
    }

    fn current_time(&self) -> DbResult<f64> {
        os_current_time_int64(self.lower().as_ref()).map(|time| time as f64 / 86_400_000.0)
    }

    fn version(&self) -> u8 {
        2
    }

    fn current_time_int64(&self) -> Option<DbResult<i64>> {
        Some(os_current_time_int64(self.lower().as_ref()))
    }
}

static BUILTIN: OnceLock<(Arc<MemVfs>, Arc<dyn Vfs>)> = OnceLock::new();

pub fn memdb_init() -> DbResult<Arc<dyn Vfs>> {
    let lower = vfs_find(None)?
        .ok_or_else(|| DbError::new(ResultCode::ERROR, "memdb requires a default VFS"))?;
    let (memdb, vfs) = BUILTIN.get_or_init(|| {
        let memdb = Arc::new(MemVfs::new(Arc::clone(&lower)));
        (Arc::clone(&memdb), memdb)
    });
    if !Arc::ptr_eq(vfs, &lower) {
        *memdb.lower.write().expect("memdb lower VFS") = lower;
    }
    set_builtin_memdb_vfs(vfs)?;
    vfs_register(Arc::clone(vfs), false)?;
    Ok(Arc::clone(vfs))
}

pub fn is_memdb(vfs: &Arc<dyn Vfs>) -> bool {
    BUILTIN
        .get()
        .is_some_and(|(_, builtin)| Arc::ptr_eq(builtin, vfs))
}

fn with_memfile<T>(
    pager: &dyn Pager,
    access: impl FnOnce(&mut MemFile) -> DbResult<T>,
) -> DbResult<T> {
    let file = pager.file().ok_or_else(not_found)?;
    let mut file = lock_database_file(file)?;
    access(file.downcast_file_mut().ok_or_else(not_found)?)
}

/// Install an image in a freshly opened, private memdb B-tree. The connection
/// checks the schema name, transaction/backup restrictions and swaps schemas.
pub fn deserialize(tree: &Btree, guard: &BtreeGuard<'_>, image: MemImage) -> DbResult<()> {
    let view = tree.read_view(guard)?;
    if view.transaction != TransactionState::None || view.page_count != 0 || tree.state.backups != 0
    {
        return Err(DbError::new(
            ResultCode::BUSY,
            "destination database is in use",
        ));
    }
    let shared = tree.shared.state.lock()?;
    match with_memfile(shared.pager.as_ref(), |file| file.install_image(image)) {
        Err(error) if error.code == ResultCode::NOTFOUND => Err(DbError::new(
            ResultCode::ERROR,
            "destination is not a private memdb",
        )),
        result => result,
    }
}

fn log_error(error: &DbError) {
    let _ = sqlite3_log(
        error.code,
        b"%s",
        &[PrintfArg::Text(Some(error.message_bytes()))],
        &mut PrintfContext::default(),
    );
}

fn read_pages(tree: &Btree, count: Pgno, page_size: usize, total: usize) -> DbResult<Vec<u8>> {
    let mut result = Vec::new();
    result.try_reserve_exact(total)?;
    result.resize(total, 0);
    let mut shared = tree.shared.state.lock()?;
    let pager = &mut *shared.pager;
    for (pgno, out) in (1..=count).zip(result.chunks_exact_mut(page_size)) {
        if pgno != pager.lock_page() {
            let pin = pager.get(pgno, 0)?;
            let mut valid = false;
            let read = pager.with_page_data(&pin, &mut |data| {
                if data.len() == out.len() {
                    out.copy_from_slice(data);
                    valid = true;
                }
            });
            pager.unref(Some(pin));
            read?;
            if !valid {
                return Err(DbError::new(ResultCode::CORRUPT, "invalid serialized page width"));
            }
        }
    }
    Ok(result)
}

/// Read the admitted schema's SQLite image without running connection SQL.
/// NoCopy still reports the logical size if no contiguous image exists.
pub fn serialize(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    mode: SerializeMode,
    size: &mut i64,
    busy: Option<&mut BusyHandler>,
) -> DbResult<Option<SerializedBytes>> {
    serialize_attempt(tree, guard, mode, size, busy).map(SerializeAttempt::into_bytes)
}

pub enum SerializeAttempt {
    Image(Option<SerializedBytes>),
    /// The page-count read succeeded, but the schema has no database pages.
    EmptyNonPrivate,
}

impl SerializeAttempt {
    fn into_bytes(self) -> Option<SerializedBytes> {
        match self {
            Self::Image(bytes) => bytes,
            Self::EmptyNonPrivate => None,
        }
    }
}

/// Drive the connection-level serialization retry. `read` resolves the
/// schema and calls `serialize_attempt` under a scoped B-tree guard. Once
/// that guard is released, `initialize` runs `BEGIN IMMEDIATE; COMMIT;`
/// with the same connection's transaction state, schemas and authorizer.
pub fn serialize_with_connection<C>(
    connection: &mut C,
    size: &mut i64,
    mut read: impl FnMut(&mut C, &mut i64) -> DbResult<SerializeAttempt>,
    initialize: impl FnOnce(&mut C) -> DbResult<()>,
) -> DbResult<Option<SerializedBytes>> {
    match read(connection, size)? {
        SerializeAttempt::Image(bytes) => Ok(bytes),
        SerializeAttempt::EmptyNonPrivate => {
            // The SQL connection already owns any diagnostic for this attempt.
            let _ = initialize(connection);
            let mut retried_size = *size;
            let result = read(connection, &mut retried_size);
            if retried_size >= 0 {
                *size = retried_size;
            }
            result.map(SerializeAttempt::into_bytes)
        }
    }
}

pub fn serialize_attempt(
    tree: &mut Btree,
    guard: &BtreeGuard<'_>,
    mode: SerializeMode,
    size: &mut i64,
    busy: Option<&mut BusyHandler>,
) -> DbResult<SerializeAttempt> {
    *size = -1;
    let own_transaction = tree.read_view(guard)?.transaction == TransactionState::None;
    let (private, bytes) = serialize_private(tree, guard, mode, size)?;
    if private {
        return Ok(SerializeAttempt::Image(bytes));
    }
    if own_transaction {
        begin_transaction(
            tree,
            guard,
            TransactionRequest::Read,
            None,
            BeginOptions {
                busy,
                ..Default::default()
            },
        )?;
    }
    let result = (|| {
        let count = tree.read_view(guard)?.page_count;
        let page_size = crate::btree::transaction::page_size(tree) as usize;
        *size = i64::from(count) * page_size as i64;
        if count == 0 {
            return Ok(SerializeAttempt::EmptyNonPrivate);
        }
        let bytes = serialize_pages(tree, guard, count, page_size, mode)?;
        Ok(SerializeAttempt::Image(bytes))
    })();
    if own_transaction {
        if let Err(error) = commit(tree, guard, CommitOptions::default()) {
            if result.is_ok() {
                return Err(error);
            }
            log_error(&error);
        }
    }
    result
}

/// The boolean distinguishes a private memdb with no bytes from other VFS files.
pub fn serialize_private(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    mode: SerializeMode,
    size: &mut i64,
) -> DbResult<(bool, Option<SerializedBytes>)> {
    tree.read_view(guard)?;
    let shared = tree.shared.state.lock()?;
    let snapshot = match with_memfile(shared.pager.as_ref(), |file| {
        Ok(file.private_store()?.snapshot())
    }) {
        Err(error) if error.code == ResultCode::NOTFOUND => return Ok((false, None)),
        result => result?,
    };
    *size = snapshot.size as i64;
    let bytes = match mode {
        SerializeMode::NoCopy if snapshot.buffer.capacity() != 0 => {
            Some(SerializedBytes::Borrowed(snapshot))
        }
        SerializeMode::Copy if snapshot.size != 0 => {
            Some(SerializedBytes::Owned(copy_bytes(snapshot.as_ref())?))
        }
        _ => None,
    };
    Ok((true, bytes))
}

/// Read under the snapshot selected by the connection's page_count statement.
pub fn serialize_pages(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    count: Pgno,
    page_size: usize,
    mode: SerializeMode,
) -> DbResult<Option<SerializedBytes>> {
    tree.read_view(guard)?;
    if page_size == 0 || page_size != crate::btree::transaction::page_size(tree) as usize {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "serialized page width differs from the B-tree snapshot",
        ));
    }
    if mode == SerializeMode::NoCopy || count == 0 {
        return Ok(None);
    }
    let total = (count as usize).checked_mul(page_size)
        .ok_or_else(|| DbError::new(ResultCode::NOMEM, "serialized image is too large"))?;
    Ok(Some(SerializedBytes::Owned(read_pages(tree, count, page_size, total)?)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btmutex::BtreeLocks;
    use crate::btree::mutation::{get_meta, update_meta};
    use crate::btree::transaction::{open, set_page_size};
    use crate::btree::{BTREE_MEMORY, BTREE_USER_VERSION};
    use std::process::Command;
    use vfs::os_unix::part_02::UnixVfs;

    fn isolated(case: &str) -> bool {
        const WORKER: &str = "SQLITE_MEMDB_BTREE_TEST";
        let test = format!("memdb::tests::{case}");
        if std::env::var_os(WORKER).as_deref() == Some(test.as_ref()) {
            return true;
        }
        let output = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &test])
            .env(WORKER, &test)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains("1 passed"),
            "{stdout}"
        );
        false
    }

    #[test]
    fn short_reads_gap_zeroing_and_limits() {
        let mut file = MemFile::open(b"").unwrap();
        let mut limit = 7_i64;
        file.file_control(FileControl::Custom {
            opcode: FCNTL_SIZE_LIMIT,
            argument: &mut limit,
        })
        .unwrap();
        file.write(4, b"ab").unwrap();
        let mut output = [0xff; 8];
        assert_eq!(
            file.read(0, &mut output).unwrap_err().code,
            IOERR_SHORT_READ
        );
        assert_eq!(output, [0, 0, 0, 0, b'a', b'b', 0, 0]);
        assert_eq!(file.write(7, b"x").unwrap_err().code, ResultCode::FULL);
        assert_eq!(file.truncate(7).unwrap_err().code, ResultCode::CORRUPT);
        file.truncate(2).unwrap();
        file.write(6, b"x").unwrap();
        file.read(4, &mut output[..3]).unwrap();
        assert_eq!(&output[..3], b"\0\0x");
        limit = 0;
        file.file_control(FileControl::Custom {
            opcode: FCNTL_SIZE_LIMIT,
            argument: &mut limit,
        })
        .unwrap();
        assert_eq!(limit, 7);
        assert!(file.fetch(0, 1).unwrap().is_none());
    }

    #[test]
    fn vfsname_of_empty_memdb_replaces_output_bytes() {
        let mut file = MemFile::open(b"").unwrap();
        let mut name = b"previous name".to_vec();
        file.file_control(FileControl::Custom {
            opcode: FCNTL_VFSNAME,
            argument: &mut name,
        })
        .unwrap();
        assert_eq!(name, b"memdb(0,0)");
    }

    #[test]
    fn fresh_memdb_retains_negative_configured_size_limit() {
        if !isolated("fresh_memdb_retains_negative_configured_size_limit") {
            return;
        }
        SQLITE3_CONFIG.write().unwrap().memdb_max_size = -1;
        let mut file = MemFile::open(b"").unwrap();
        let mut limit = -1_i64;
        file.file_control(FileControl::Custom {
            opcode: FCNTL_SIZE_LIMIT,
            argument: &mut limit,
        }).unwrap();
        assert_eq!(limit, -1);
        assert_eq!(file.write(0, b"x").unwrap_err().code, ResultCode::FULL);
    }

    #[test]
    fn named_files_share_locks_and_data_only_until_last_close() {
        let vfs = MemVfs::new(Arc::new(UnixVfs::default()));
        let path = FileName {
            path: b"/memdb-shared-handles".as_slice().into(),
            parameters: Vec::new(),
        };
        let (mut first, flags) = vfs.open(Some(&path), OpenFlags::READ_WRITE).unwrap();
        let (mut second, _) = vfs.open(Some(&path), OpenFlags::READ_WRITE).unwrap();
        let (mut third, _) = vfs.open(Some(&path), OpenFlags::READ_WRITE).unwrap();
        assert!(flags.contains(OPEN_MEMORY));
        first.lock(LockLevel::Shared).unwrap();
        second.lock(LockLevel::Shared).unwrap();
        first.lock(LockLevel::Reserved).unwrap();
        assert_eq!(
            third.lock(LockLevel::Shared).unwrap_err().code,
            ResultCode::BUSY
        );
        assert_eq!(
            first.lock(LockLevel::Exclusive).unwrap_err().code,
            ResultCode::BUSY
        );
        second.close().unwrap();
        first.lock(LockLevel::Exclusive).unwrap();
        first.write(0, b"data").unwrap();
        first.unlock(LockLevel::Shared).unwrap();
        third.lock(LockLevel::Shared).unwrap();
        let mut read = [0; 4];
        third.read(0, &mut read).unwrap();
        assert_eq!(&read, b"data");
        assert!(!vfs
            .access(Path::new("/memdb-shared-handles"), Access::Exists)
            .unwrap());
        drop(first);
        third.close().unwrap();
        assert_eq!(
            vfs.open(Some(&path), OpenFlags::READ_WRITE)
                .unwrap()
                .0
                .file_size()
                .unwrap(),
            0
        );
    }

    #[test]
    fn fixed_image_fetch_readonly_and_snapshot_lifetime() {
        let flags = DeserializeFlags::READ_ONLY;
        assert!(MemImage::new(vec![0; 3], 4, flags).is_err());
        let mut file = MemFile::from_image(MemImage::new(b"abcd".to_vec(), 3, flags).unwrap());
        assert_eq!(file.fetch(1, 2).unwrap(), Some(b"bc".as_slice()));
        assert_eq!(file.fetch(1, 3).unwrap(), None);
        file.lock(LockLevel::Shared).unwrap();
        assert_eq!(
            file.lock(LockLevel::Reserved).unwrap_err().code,
            ResultCode::READONLY
        );
        assert_eq!(file.write(1, b"x").unwrap_err().code, IOERR_WRITE);

        let mut file = MemFile::from_image(
            MemImage::new(b"abcd".to_vec(), 3, DeserializeFlags::default()).unwrap(),
        );
        let snapshot = file.private_store().unwrap().snapshot();
        file.write(3, b"e").unwrap();
        file.write(0, b"f").unwrap();
        assert_eq!(file.write(4, b"g").unwrap_err().code, ResultCode::FULL);
        assert_eq!(snapshot.as_ref(), b"abc");
        assert_eq!(file.fetch(0, 4).unwrap(), Some(b"fbce".as_slice()));
    }

    #[test]
    fn image_transfer_uses_the_open_file_implementation() {
        if !isolated("image_transfer_uses_the_open_file_implementation") {
            return;
        }
        let vfs = Arc::new(MemVfs::new(Arc::new(UnixVfs::default())));
        let mut locks = BtreeLocks::default();
        let name = FileName {
            path: b"private-image".as_slice().into(),
            parameters: Vec::new(),
        };
        let tree = open(
            &mut locks,
            vfs,
            Some(&name),
            0,
            OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB,
        )
        .unwrap();
        let guard = tree.enter(&locks).unwrap();
        let image = MemImage::new(b"abcd".to_vec(), 3, DeserializeFlags::default()).unwrap();
        deserialize(&tree, &guard, image).unwrap();

        let mut size = -1;
        let (private, image) =
            serialize_private(&tree, &guard, SerializeMode::NoCopy, &mut size).unwrap();
        assert!(private);
        assert_eq!(size, 3);
        assert!(matches!(image, Some(SerializedBytes::Borrowed(view)) if view.as_ref() == b"abc"));
    }

    #[test]
    fn serialize_and_deserialize_a_live_btree() {
        if !isolated("serialize_and_deserialize_a_live_btree") {
            return;
        }
        let mut locks = BtreeLocks::default();
        let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB;
        let mut source = open(
            &mut locks,
            Arc::new(UnixVfs::default()),
            None,
            BTREE_MEMORY,
            flags,
        )
        .unwrap();
        let guard = source.enter(&locks).unwrap();
        set_page_size(&source, &guard, 1024, None, false).unwrap();
        begin_transaction(
            &mut source,
            &guard,
            TransactionRequest::Write,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        update_meta(&source, &guard, BTREE_USER_VERSION, 75).unwrap();
        for width in [0, 512] {
            let Err(error) = serialize_pages(&source, &guard, 1, width, SerializeMode::Copy) else {
                panic!("invalid geometry must be rejected");
            };
            assert_eq!(error.code, ResultCode::MISUSE);
        }
        commit(&mut source, &guard, CommitOptions::default()).unwrap();
        let mut size = -1;
        assert!(
            serialize(&mut source, &guard, SerializeMode::NoCopy, &mut size, None)
                .unwrap()
                .is_none()
        );
        assert_eq!(size, 1024);
        let SerializedBytes::Owned(bytes) =
            serialize(&mut source, &guard, SerializeMode::Copy, &mut size, None)
                .unwrap()
                .unwrap()
        else {
            panic!("no image copy")
        };
        drop(guard);

        let vfs = memdb_init().unwrap();
        assert!(is_memdb(&vfs));
        assert!(Arc::ptr_eq(&vfs, &memdb_init().unwrap()));
        let filename = FileName {
            path: b"deserialize-target".as_slice().into(),
            parameters: Vec::new(),
        };
        let mut dest = open(&mut locks, vfs, Some(&filename), 0, flags).unwrap();
        let guard = dest.enter(&locks).unwrap();
        let image = MemImage::new(bytes, size, DeserializeFlags::READ_ONLY).unwrap();
        deserialize(&dest, &guard, image).unwrap();
        let Some(SerializedBytes::Borrowed(snapshot)) =
            serialize(&mut dest, &guard, SerializeMode::NoCopy, &mut size, None).unwrap()
        else {
            panic!("no image lease")
        };
        assert_eq!(
            snapshot.as_ref()[..16],
            *crate::btreeint::SQLITE_FILE_HEADER
        );
        begin_transaction(
            &mut dest,
            &guard,
            TransactionRequest::Read,
            None,
            BeginOptions::default(),
        )
        .unwrap();
        assert_eq!(get_meta(&dest, &guard, BTREE_USER_VERSION).unwrap(), 75);
        assert_eq!(
            begin_transaction(
                &mut dest,
                &guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default()
            )
            .unwrap_err()
            .code,
            ResultCode::READONLY
        );
        commit(&mut dest, &guard, CommitOptions::default()).unwrap();
    }

    #[test]
    fn empty_serialization_defers_initialization_to_connection_sql() {
        if !isolated("empty_serialization_defers_initialization_to_connection_sql") {
            return;
        }
        struct Connection {
            tree: Btree,
            locks: BtreeLocks,
            explicit_deferred: bool,
            authorize_begin: bool,
            reads: usize,
            attempts: usize,
        }

        let diagnostics = Arc::new(Mutex::new(Vec::new()));
        let log = diagnostics.clone();
        SQLITE3_CONFIG.write().unwrap().log = Some(Arc::new(move |code, _| {
            log.lock().unwrap().push(code);
        }));
        for (explicit_deferred, authorize_begin) in [(true, true), (false, false), (false, true)] {
            let mut locks = BtreeLocks::default();
            let tree = open(
                &mut locks,
                Arc::new(UnixVfs::default()),
                None,
                BTREE_MEMORY,
                OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::MAIN_DB,
            )
            .unwrap();
            let mut connection = Connection {
                tree,
                locks,
                explicit_deferred,
                authorize_begin,
                reads: 0,
                attempts: 0,
            };
            let mut size = -1;
            let bytes = serialize_with_connection(
                &mut connection,
                &mut size,
                |db, size| {
                    db.reads += 1;
                    let guard = db.tree.enter(&db.locks)?;
                    serialize_attempt(&mut db.tree, &guard, SerializeMode::Copy, size, None)
                },
                |db| {
                    db.attempts += 1;
                    assert_eq!(db.tree.state.transaction, TransactionState::None);
                    if db.explicit_deferred {
                        return Err(DbError::new(
                            ResultCode::ERROR,
                            "cannot start a transaction within a transaction",
                        ));
                    }
                    if !db.authorize_begin {
                        return Err(DbError::new(ResultCode::AUTH, "not authorized"));
                    }
                    let guard = db.tree.enter(&db.locks)?;
                    begin_transaction(
                        &mut db.tree,
                        &guard,
                        TransactionRequest::Write,
                        None,
                        Default::default(),
                    )?;
                    commit(&mut db.tree, &guard, Default::default())
                },
            )
            .unwrap();
            assert_eq!(connection.reads, 2);
            assert_eq!(connection.attempts, 1);
            assert_eq!(connection.tree.state.transaction, TransactionState::None);
            if explicit_deferred || !authorize_begin {
                assert!(bytes.is_none());
                assert_eq!(size, 0);
                let guard = connection.tree.enter(&connection.locks).unwrap();
                assert_eq!(connection.tree.read_view(&guard).unwrap().page_count, 0);
            } else {
                let bytes = bytes.unwrap();
                assert_eq!(size as usize, bytes.as_ref().len());
                assert_eq!(&bytes.as_ref()[..16], b"SQLite format 3\0");
            }
        }
        assert!(diagnostics.lock().unwrap().is_empty());
    }
}
