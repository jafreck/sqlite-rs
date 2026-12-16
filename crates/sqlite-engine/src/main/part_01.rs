//! Library and connection lifecycle, registration, and open APIs from main.c.

#![forbid(unsafe_code)]
#![deny(dead_code)]

#[path = "../connection_backup.rs"]
mod backup;
pub use backup::ConnectionBackup;

#[path = "../runtime/mod.rs"]
mod runtime;
pub use runtime::{
    virtual_tables, ConnectionRuntime, PragmaFileControl, RuntimeOpenOutcome, RuntimeOpening,
    RuntimePrepared, RuntimeSessionScope,
};

use super::part_02::{copy_bytes, ClientData, DatabaseLookup, FileControlHost};
use crate::callback::{
    close_btree_with_schema, new_temp_schema, sqlite3_schema_clear, sqlite3_schema_get,
    CollationContext, ConnectionCollations, SchemaCleanup,
};
use crate::loadext::{sqlite3_close_extensions, ExtensionLibraries};
use core::fault::{begin_benign_malloc, end_benign_malloc};
use core::global::{SQLITE3_BUILTIN_FUNCTIONS, SQLITE3_CONFIG};
use core::malloc::{
    configure_heap_backend, configured_heap_backend, global_heap, malloc_end,
    malloc_init_with_main_held, Allocation, DbMemory, HeapBackend, LookasideBacking,
};
use core::mutex::{
    self, configured_mutex_methods, MutexHandle, MutexMethods, SQLITE_MUTEX_RECURSIVE,
    SQLITE_MUTEX_STATIC_MAIN,
};
use core::printf::{
    sqlite3_log, sqlite3_vmprintf_for_connection, ErrorOffset, PrintfArg, PrintfContext,
};
use core::sqliteint::{
    Allocator, AutoVacuumHook, BtreeId, BusyHandler, CheckpointFrames, CheckpointHost,
    CheckpointMode, CheckpointOutcome, CollSeq, CollationComparator, ConnectionFlags,
    ConnectionHooks, ConnectionId, ConnectionView, Db, DbError, DbFlags, DbId, DbResult, Encoding,
    FileName, FuncDef, FuncDefHash, FuncDestructor, FunctionContext, FunctionEncoding,
    FunctionFinal, FunctionImplementation, FunctionRegistry, FunctionStep, InterruptFlag, LogSink,
    OpenState, PreUpdateHook, ResultCode, Savepoint, Schema, SchemaFlags, SchemaId, SchemaInitInfo,
    SchemaLoadState, TraceEvent, TraceHook, UpdateHook, WalHook, WindowCallbacks,
    SQLITE_DEFAULT_MMAP_SIZE, SQLITE_DEFAULT_SYNCHRONOUS, SQLITE_DEFAULT_WORKER_THREADS,
    SQLITE_MAX_MMAP_SIZE, SQLITE_N_LIMIT, SQLITE_TEMP_STORE, SQLITE_TRACE_LEGACY,
    SQLITE_TRACE_NONLEGACY_MASK, SQLITE_TRACE_XPROFILE, SQLITE_UTF16NATIVE,
};
use core::sqlitelimit::{
    HARD_LIMITS, SQLITE_DEFAULT_WAL_AUTOCHECKPOINT, SQLITE_LIMIT_WORKER_THREADS,
    SQLITE_MAX_FUNCTION_ARG, SQLITE_MIN_LENGTH,
};
use core::utf::utf16_to_utf8;
use core::util::{self, ConnectionError};
use core::vdbemem::{ByteLength, ByteSource, Mem, ValueFloatDigits, ValueLengthLimit, ValueSettings};
use fts3_fts4::fts3::part_02::{fts3_init, Fts3ModuleRegistry};
use fts3_fts4::fts3_tokenizer::TokenizerSqlHost;
use fts5::table::callbacks::{sqlite3_fts5_init, Fts5InitHost, Fts5Registry};
use functions::func::{
    sqlite3_register_builtin_functions, sqlite3_register_per_connection_builtin_functions,
    SQLITE_SOURCE_ID, SQLITE_VERSION,
};
use functions::json::part_01::NativeJsonCodec;
use std::borrow::Cow;
use std::cmp::Ordering;
use std::mem;
use std::path::PathBuf;
use std::sync::atomic::{AtomicI64, AtomicU32, Ordering::Relaxed};
use std::sync::{Arc, Condvar, Mutex, RwLock};
use std::thread::{self, ThreadId};
use std::time::Duration;
use storage::btmutex::{BtreeGuard, BtreeLocks};
use storage::btree::{self, mutation, transaction, Btree, TransactionState};
use storage::pager::{ClosePolicy, LockingMode};
use storage::pcache::CacheBackendFactory;
use storage::{memdb, pcache, pcache1};
use vfs::os::{self, OpenFlags, Vfs};
use vm::vdbeaux::part_02::StatementExpiration;

pub const SQLITE_DQS: u8 = 3;
pub static SQLITE3_VERSION: &str = SQLITE_VERSION;
pub static SQLITE3_DATA_DIRECTORY: RwLock<Option<PathBuf>> = RwLock::new(None);

pub fn sqlite3_temp_directory() -> Option<PathBuf> {
    TEMP_DIRECTORY.read().expect("temp directory lock").clone()
}

static TEMP_DIRECTORY: RwLock<Option<PathBuf>> = RwLock::new(None);

pub fn set_sqlite3_temp_directory(path: Option<PathBuf>) {
    let mut directory = TEMP_DIRECTORY.write().expect("temp directory lock");
    publish_temp_directory(&mut directory, path);
}

fn publish_temp_directory(directory: &mut Option<PathBuf>, path: Option<PathBuf>) {
    os::os_unix::set_builtin_temp_directory(path.clone());
    *directory = path;
}

pub fn sqlite3_libversion() -> &'static str {
    SQLITE3_VERSION
}

pub const fn sqlite3_libversion_number() -> i32 {
    3_055_000
}

pub const fn sqlite3_sourceid() -> &'static str {
    SQLITE_SOURCE_ID
}

pub const fn sqlite3_threadsafe() -> i32 {
    1
}

static INITIALIZER: (Mutex<Option<ThreadId>>, Condvar) = (Mutex::new(None), Condvar::new());

struct InitLease;

impl Drop for InitLease {
    fn drop(&mut self) {
        {
            let mut config = SQLITE3_CONFIG.write().expect("SQLite configuration lock");
            config.init_in_progress = false;
            config.init_mutex_refs = 0;
        }
        *INITIALIZER.0.lock().expect("library initialization lock") = None;
        INITIALIZER.1.notify_all();
    }
}

pub fn sqlite3_initialize() -> DbResult<()> {
    if SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .initialized
    {
        return Ok(());
    }
    let mut owner = INITIALIZER.0.lock().expect("library initialization lock");
    let current = thread::current().id();
    loop {
        match *owner {
            Some(id) if id == current => return Ok(()),
            Some(_) => {
                owner = INITIALIZER
                    .1
                    .wait(owner)
                    .expect("library initialization lock")
            }
            None => break,
        }
    }
    if SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .initialized
    {
        return Ok(());
    }
    *owner = Some(current);
    drop(owner);
    let _lease = InitLease;
    initialize()
}

fn initialize() -> DbResult<()> {
    mutex::mutex_init()?;
    let main = mutex::mutex_alloc(SQLITE_MUTEX_STATIC_MAIN)?;
    {
        let _main = main.as_ref().map(MutexHandle::lock);
        malloc_init_with_main_held()?;
        // Allocate through the configured backend even though the init lease
        // handles recursive admission and waiting without holding a data lock.
        let _recursive = mutex::mutex_alloc(SQLITE_MUTEX_RECURSIVE)?;
    }
    {
        let mut config = SQLITE3_CONFIG.write().expect("SQLite configuration lock");
        config.init_in_progress = true;
        config.init_mutex_refs = 1;
    }
    if SQLITE3_BUILTIN_FUNCTIONS.get().is_none() {
        let mut functions = FuncDefHash::default();
        sqlite3_register_builtin_functions(&mut functions, Arc::new(NativeJsonCodec))?;
        compiler::window::window_functions(&mut functions)?;
        compiler::alter::sqlite3_alter_functions(&mut functions)?;
        let _ = SQLITE3_BUILTIN_FUNCTIONS.set(functions);
    }
    if !SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .page_cache_initialized
    {
        pcache1::initialize()?;
        SQLITE3_CONFIG
            .write()
            .expect("SQLite configuration lock")
            .page_cache_initialized = true;
    }
    os::os_init()?;
    memdb::memdb_init()?;
    let (buffer, size, count) = {
        let mut config = SQLITE3_CONFIG.write().expect("SQLite configuration lock");
        (
            config.page_buffer.take(),
            config.page_size,
            config.page_count,
        )
    };
    if let Some(buffer) = buffer {
        pcache1::buffer_setup(buffer.into_vec(), size as usize, count as usize)?;
    }
    SQLITE3_CONFIG
        .write()
        .expect("SQLite configuration lock")
        .initialized = true;
    Ok(())
}

/// Call only after all connections and library work have finished.
pub fn sqlite3_shutdown() -> DbResult<()> {
    let (initialized, pcache, allocated, mutexes) = {
        let config = SQLITE3_CONFIG.read().expect("SQLite configuration lock");
        (
            config.initialized,
            config.page_cache_initialized,
            config.allocator_initialized,
            config.mutex_initialized,
        )
    };
    if initialized {
        os::sqlite3_os_end();
        reset_auto_extensions();
        SQLITE3_CONFIG
            .write()
            .expect("SQLite configuration lock")
            .initialized = false;
    }
    if pcache {
        let buffer = pcache1::shutdown_with_buffer()?;
        let mut config = SQLITE3_CONFIG.write().expect("SQLite configuration lock");
        if let Some(buffer) = buffer {
            config.page_buffer = Some(buffer.into_boxed_slice());
        }
        config.page_cache_initialized = false;
    }
    if allocated {
        malloc_end();
        *SQLITE3_DATA_DIRECTORY.write().expect("data directory lock") = None;
        set_sqlite3_temp_directory(None);
    }
    if mutexes {
        if let Err(error) = mutex::mutex_end() {
            report(&error);
        }
    }
    Ok(())
}

pub enum LibraryConfig<'a> {
    SingleThread,
    MultiThread,
    Serialized,
    Mutex(MutexMethods),
    GetMutex(&'a mut Option<MutexMethods>),
    Malloc(Option<Arc<dyn HeapBackend>>),
    GetMalloc(&'a mut Option<Arc<dyn HeapBackend>>),
    MemStatus(bool),
    SmallMalloc(bool),
    PageCacheBuffer {
        buffer: Option<Box<[u8]>>,
        size: i32,
        count: i32,
    },
    ExternalPageCacheBuffer {
        buffer: Arc<dyn core::sqliteint::PageCacheBacking>,
        size: i32,
        count: i32,
    },
    PageCacheHeaderSize(&'a mut i32),
    LegacyPageCache,
    GetLegacyPageCache,
    PageCache(Option<Arc<dyn CacheBackendFactory>>),
    GetPageCache(&'a mut Option<Arc<dyn CacheBackendFactory>>),
    Lookaside(i32, i32),
    Log(Option<LogSink>),
    Uri(bool),
    CoveringIndexScan(bool),
    MmapSize(i64, i64),
    PmaSize(u32),
    StatementJournalSpill(i32),
    MemdbMaxSize(i64),
    RowidInView(&'a mut i32),
    Unsupported,
}

// The public charge uses the reference MemPage layout, not the native Rust object.
const BTREE_ABI_HEADER_SIZE: usize = 40 + 12 * mem::size_of::<usize>();

pub fn sqlite3_config(request: LibraryConfig<'_>) -> DbResult<()> {
    use LibraryConfig::*;
    if !matches!(request, Log(_) | PageCacheHeaderSize(_))
        && SQLITE3_CONFIG
            .read()
            .expect("SQLite configuration lock")
            .initialized
    {
        return Err(misuse("SQLite library is already initialized"));
    }
    match request {
        Mutex(methods) => return mutex::configure_mutex_methods(methods),
        GetMutex(out) => *out = configured_mutex_methods(),
        Malloc(backend) => return configure_heap_backend(backend),
        GetMalloc(out) => *out = Some(configured_heap_backend()),
        PageCache(backend) => return pcache1::register_backend(backend),
        GetPageCache(out) => {
            *out = Some(pcache1::configured_backend().unwrap_or_else(pcache1::default_backend));
        }
        PageCacheHeaderSize(out) => {
            *out = (BTREE_ABI_HEADER_SIZE + pcache::header_size() + pcache1::header_size()) as i32;
        }
        RowidInView(out) => *out = 0,
        LegacyPageCache => {}
        GetLegacyPageCache | Unsupported => {
            return Err(DbError::new(
                ResultCode::ERROR,
                "unsupported SQLite configuration option",
            ));
        }
        request => {
            let mut config = SQLITE3_CONFIG.write().expect("SQLite configuration lock");
            match request {
                SingleThread | MultiThread | Serialized => {
                    config.core_mutex = !matches!(request, SingleThread);
                    config.full_mutex = matches!(request, Serialized);
                }
                MemStatus(on) => config.memory_status = on,
                SmallMalloc(on) => config.small_malloc = on,
                PageCacheBuffer {
                    buffer,
                    size,
                    count,
                } => {
                    config.page_buffer = buffer.filter(|_| count != 0);
                    config.external_page_buffer = None;
                    config.page_size = size;
                    config.page_count = count;
                }
                ExternalPageCacheBuffer { buffer, size, count } => {
                    config.page_buffer = None;
                    config.external_page_buffer = Some(buffer);
                    config.page_size = size;
                    config.page_count = count;
                }
                Lookaside(size, count) => {
                    let (size, count) = lookaside_dimensions(size, count);
                    config.lookaside_size = size;
                    config.lookaside_count = count;
                }
                Log(log) => {
                    let old = mem::replace(&mut config.log, log);
                    drop(config);
                    drop(old);
                }
                Uri(on) => config.open_uri = on,
                CoveringIndexScan(on) => config.covering_index_scan = on,
                MmapSize(default, max) => {
                    config.max_mmap_size = if max < 0 {
                        SQLITE_MAX_MMAP_SIZE
                    } else {
                        max.min(SQLITE_MAX_MMAP_SIZE)
                    };
                    config.mmap_size = if default < 0 {
                        SQLITE_DEFAULT_MMAP_SIZE
                    } else {
                        default
                    }
                    .min(config.max_mmap_size);
                }
                PmaSize(size) => config.sorter_pma_size = size,
                StatementJournalSpill(size) => config.statement_spill = size,
                MemdbMaxSize(size) => config.memdb_max_size = size,
                _ => unreachable!("configuration handled before taking the write lock"),
            }
        }
    }
    Ok(())
}

fn c_bytes(text: &[u8]) -> &[u8] {
    text.split(|&byte| byte == 0)
        .next()
        .expect("slice split has a first field")
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

pub(crate) fn report(error: &DbError) {
    sqlite3_log(
        error.code,
        b"%s",
        &[PrintfArg::Text(Some(error.message_bytes()))],
        &mut PrintfContext::default(),
    )
    .expect("fixed log format");
}

fn argument_error(code: ResultCode, prefix: &[u8], argument: &[u8]) -> DbError {
    let mut message = Vec::new();
    if let Err(error) = message.try_reserve_exact(prefix.len().saturating_add(argument.len())) {
        return error.into();
    }
    message.extend_from_slice(prefix);
    message.extend_from_slice(argument);
    DbError::from_bytes(code, message)
}

const OPEN_ACCESS: u32 = 7;
const OPEN_MEMORY: u32 = 0x80;
const OPEN_NO_MUTEX: u32 = 0x8000;
const OPEN_FULL_MUTEX: u32 = 0x1_0000;
const OPEN_SHARED_CACHE: u32 = 0x2_0000;
const OPEN_PRIVATE_CACHE: u32 = 0x4_0000;
const OPEN_EXRESCODE: u32 = 0x0200_0000;
const OPEN_URI: u32 = OpenFlags::URI.bits();
const OPEN_SANITIZE: u32 = OpenFlags::DELETE_ON_CLOSE.bits()
    | OpenFlags::EXCLUSIVE.bits()
    | OpenFlags::MAIN_DB.bits()
    | OpenFlags::TEMP_DB.bits()
    | OpenFlags::TRANSIENT_DB.bits()
    | OpenFlags::MAIN_JOURNAL.bits()
    | OpenFlags::TEMP_JOURNAL.bits()
    | OpenFlags::SUBJOURNAL.bits()
    | OpenFlags::SUPER_JOURNAL.bits()
    | OpenFlags::WAL.bits()
    | OPEN_NO_MUTEX
    | OPEN_FULL_MUTEX;

fn hex(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

fn decode_uri_field(field: &[u8]) -> DbResult<Box<[u8]>> {
    let mut output = Vec::new();
    output.try_reserve_exact(field.len())?;
    let mut remaining = field;
    while let [byte, tail @ ..] = remaining {
        if let [b'%', a, b, rest @ ..] = remaining {
            if let (Some(a), Some(b)) = (hex(*a), hex(*b)) {
                let decoded = (a << 4) | b;
                if decoded == 0 {
                    break;
                }
                output.push(decoded);
                remaining = rest;
                continue;
            }
        }
        output.push(*byte);
        remaining = tail;
    }
    Ok(output.into_boxed_slice())
}

fn uri_filename(uri: &[u8]) -> DbResult<FileName> {
    let uri = if let Some(authority_path) = uri.strip_prefix(b"//") {
        let slash = authority_path
            .iter()
            .position(|&b| b == b'/')
            .unwrap_or(authority_path.len());
        let (authority, path) = authority_path.split_at(slash);
        if !authority.is_empty() && authority != b"localhost" {
            return Err(argument_error(
                ResultCode::ERROR,
                b"invalid uri authority: ",
                authority,
            ));
        }
        path
    } else {
        uri
    };
    let uri = uri
        .split(|&b| b == b'#')
        .next()
        .expect("URI has a first field");
    let mut parts = uri.splitn(2, |&b| b == b'?');
    let path = decode_uri_field(parts.next().expect("URI has a path field"))?;
    let mut parameters = Vec::new();
    if let Some(query) = parts.next() {
        for option in query.split(|&b| b == b'&') {
            let mut pair = option.splitn(2, |&b| b == b'=');
            let name = decode_uri_field(pair.next().expect("URI option has a key field"))?;
            if !name.is_empty() {
                let value = decode_uri_field(pair.next().unwrap_or_default())?;
                parameters.try_reserve(1)?;
                parameters.push((name, value));
            }
        }
    }
    Ok(FileName { path, parameters })
}

pub fn sqlite3_parse_uri(
    default_vfs: Option<&[u8]>,
    filename: &[u8],
    flags: &mut u32,
) -> DbResult<(Arc<dyn Vfs>, FileName)> {
    let uri_enabled = SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .open_uri;
    let filename = c_bytes(filename);
    let name = if let Some(uri) = filename
        .strip_prefix(b"file:")
        .filter(|_| uri_enabled || *flags & OPEN_URI != 0)
    {
        *flags |= OPEN_URI;
        uri_filename(uri)?
    } else {
        *flags &= !OPEN_URI;
        FileName {
            path: copy_bytes(filename)?.into_boxed_slice(),
            parameters: Vec::new(),
        }
    };
    let mut vfs = default_vfs.map(c_bytes);
    if *flags & OPEN_URI != 0 {
        for (key, value) in &name.parameters {
            let (mask, limit, mode, invalid, denied) = match key.as_ref() {
                b"vfs" => {
                    vfs = Some(value);
                    continue;
                }
                b"cache" => (
                    OPEN_SHARED_CACHE | OPEN_PRIVATE_CACHE,
                    OPEN_SHARED_CACHE | OPEN_PRIVATE_CACHE,
                    match value.as_ref() {
                        b"shared" => OPEN_SHARED_CACHE,
                        b"private" => OPEN_PRIVATE_CACHE,
                        _ => 0,
                    },
                    b"no such cache mode: ".as_slice(),
                    b"cache mode not allowed: ".as_slice(),
                ),
                b"mode" => (
                    OPEN_ACCESS | OPEN_MEMORY,
                    *flags & (OPEN_ACCESS | OPEN_MEMORY),
                    match value.as_ref() {
                        b"ro" => 1,
                        b"rw" => 2,
                        b"rwc" => 6,
                        b"memory" => OPEN_MEMORY,
                        _ => 0,
                    },
                    b"no such access mode: ".as_slice(),
                    b"access mode not allowed: ".as_slice(),
                ),
                _ => continue,
            };
            if mode == 0 {
                return Err(argument_error(ResultCode::ERROR, invalid, value));
            }
            if (mode & !OPEN_MEMORY) > limit {
                return Err(argument_error(ResultCode::PERM, denied, value));
            }
            *flags = (*flags & !mask) | mode;
        }
    }
    let selected = os::vfs_find(vfs)?.ok_or_else(|| {
        argument_error(ResultCode::ERROR, b"no such vfs: ", vfs.unwrap_or_default())
    })?;
    Ok((selected, name))
}

pub fn uri_parameter<'a>(name: &'a FileName, key: &[u8]) -> Option<&'a [u8]> {
    let key = c_bytes(key);
    name.parameters
        .iter()
        .find_map(|(name, value)| (name.as_ref() == key).then_some(value.as_ref()))
}

pub type AutoExtension = Arc<dyn Fn(&mut Connection) -> DbResult<()> + Send + Sync>;
static AUTO_EXTENSIONS: Mutex<Vec<AutoExtension>> = Mutex::new(Vec::new());

pub fn register_auto_extension(extension: AutoExtension) -> DbResult<()> {
    sqlite3_initialize()?;
    let mut list = AUTO_EXTENSIONS
        .lock()
        .expect("auto-extension registration lock");
    if !list.iter().any(|entry| Arc::ptr_eq(entry, &extension)) {
        list.try_reserve(1)?;
        list.push(extension);
    }
    Ok(())
}

pub fn cancel_auto_extension(extension: &AutoExtension) -> bool {
    let removed = {
        let mut list = AUTO_EXTENSIONS
            .lock()
            .expect("auto-extension registration lock");
        list.iter()
            .position(|entry| Arc::ptr_eq(entry, extension))
            .map(|index| list.swap_remove(index))
    };
    removed.is_some()
}

pub fn reset_auto_extensions() {
    let retired = mem::take(
        &mut *AUTO_EXTENSIONS
            .lock()
            .expect("auto-extension registration lock"),
    );
    drop(retired);
}

fn auto_load_extensions(db: &mut Connection) -> DbResult<()> {
    for index in 0.. {
        let extension = AUTO_EXTENSIONS
            .lock()
            .expect("auto-extension registration lock")
            .get(index)
            .cloned();
        let Some(extension) = extension else { break };
        extension(db)?;
    }
    Ok(())
}

/// The composition layer supplies adapters to its module table and SQL host.
/// The initializer order and FTS5 registry ownership stay with the connection.
pub trait OpenHost: ConnectionLifecycle {
    type Extensions<'a>: Fts3ModuleRegistry + Fts5InitHost + rtree::Registry
    where
        Self: 'a;

    fn tokenizer_host(&mut self, db: &Connection) -> Arc<dyn TokenizerSqlHost>;
    fn extension_registrations<'a>(&'a mut self, db: &'a mut Connection) -> Self::Extensions<'a>;
}

pub fn sqlite3_builtin_extensions(db: &mut Connection, host: &mut impl OpenHost) -> DbResult<()> {
    let tokenizer = host.tokenizer_host(db);
    fts3_init(&mut host.extension_registrations(db), tokenizer)?;
    let vfs = os::vfs_find(None)?;
    let mut registry = Fts5Registry::new(|output| {
        let entropy = vfs.as_deref().map(os::VfsEntropy);
        core::random::sqlite3_randomness(
            entropy
                .as_ref()
                .map(|source| source as &dyn core::random::EntropySource),
            Some(output),
        )
    })?;
    let result = sqlite3_fts5_init(&mut host.extension_registrations(db), &mut registry);
    db.fts5 = Some(registry);
    result?;
    rtree::sqlite3_rtree_init(&mut host.extension_registrations(db))?;
    sqlite3_test_ext_init()
}

pub fn sqlite3_test_ext_init() -> DbResult<()> {
    let code = util::fault_sim(500);
    if code == ResultCode::OK {
        Ok(())
    } else {
        Err(DbError::new(code, sqlite3_errstr(code)))
    }
}

/// Its callbacks run under logical admission and, where passed, logical B-tree
/// locks. The composition layer must not retain data guards across callbacks.
pub trait ConnectionLifecycle: SchemaCleanup {
    fn disconnect_all_vtabs(
        &mut self,
        databases: &[Db],
        trees: &[Option<Btree>],
        guard: &BtreeGuard<'_>,
        statements: &mut Vec<StatementExpiration>,
    );
    fn rollback_vtabs(&mut self, statements: &mut Vec<StatementExpiration>);
    fn schema_reset_deferred(&self) -> bool;
    fn unlock_pending_vtabs(&mut self);
    fn connection_closed(&mut self, id: ConnectionId);
    fn release_modules(&mut self);
    fn close_extensions(&mut self);
}

pub type CommitHook = Arc<dyn Fn() -> bool + Send + Sync>;
pub type RollbackHook = Arc<dyn Fn() + Send + Sync>;
pub type LegacyTraceHook = Arc<dyn Fn(&[u8]) + Send + Sync>;
pub type ProfileHook = Arc<dyn Fn(&[u8], u64) + Send + Sync>;

const TRACE_STMT: u8 = 0x01;
const TRACE_PROFILE: u8 = 0x02;

static CONNECTION_IDS: AtomicU32 = AtomicU32::new(0);

/// A callback can read the connection's change count while the VM borrows it.
#[derive(Clone, Default)]
pub struct ChangeCount(Arc<AtomicI64>);

impl ChangeCount {
    pub fn get(&self) -> i64 {
        self.0.load(Relaxed)
    }

    pub(crate) fn set(&mut self, value: i64) {
        self.0.store(value, Relaxed);
    }
}

/// Connection-owned state; statement VM continuations belong to the statement
/// layer and are not borrowed for any of the registration or lifecycle APIs.
pub struct Connection {
    id: ConnectionId,
    admission: Option<MutexHandle>,
    allocation: Option<Allocation>,
    pub locks: BtreeLocks,
    databases: Vec<Db>,
    trees: Vec<Option<Btree>>,
    next_schema_id: u32,
    pub temp_schema: Schema,
    memory: DbMemory,
    extended_results: bool,
    pub error: ConnectionError,
    pub interrupt: Arc<InterruptFlag>,
    pub functions: FunctionRegistry,
    pub collations: ConnectionCollations,
    pub hooks: ConnectionHooks,
    pub client_data: ClientData,
    pub fts5: Option<Fts5Registry>,
    pub statements: Vec<StatementExpiration>,
    pub active_statements: u32,
    pub read_statements: u32,
    pub extra_backup_pins: usize,
    pub flags: ConnectionFlags,
    pub db_flags: DbFlags,
    pub schema_load: SchemaInitInfo,
    pub limits: [i32; SQLITE_N_LIMIT],
    pub(crate) value_length_limit: ValueLengthLimit,
    pub(crate) value_float_digits: ValueFloatDigits,
    analysis_limit: u32,
    next_page_size: i32,
    next_auto_vacuum: Option<u8>,
    default_locking_mode: LockingMode,
    mmap_limit: i64,
    pub sorter_mmap_limit: i32,
    pub disabled_optimizations: u64,
    pub open_flags: u32,
    pub auto_commit: bool,
    pub temp_store: u8,
    pub savepoints: Vec<Savepoint>,
    pub statement_savepoints: u32,
    pub transaction_savepoint: bool,
    pub deferred_constraints: i64,
    pub deferred_immediate_constraints: i64,
    pub last_rowid: i64,
    pub changes: ChangeCount,
    pub total_changes: i64,
    pub vfs: Option<Arc<dyn Vfs>>,
    pub busy: BusyHandler,
    pub busy_timeout: i32,
    trace_mask: u8,
    legacy_trace: Option<LegacyTraceHook>,
    profile: Option<ProfileHook>,
    autovacuum_destructor: Option<FuncDestructor>,
    wal_auto_checkpoint: Option<i32>,
    wal_hook_version: u64,
    state: OpenState,
    pub(crate) extension_libraries: ExtensionLibraries,
}

impl Connection {
    fn new(open_flags: u32, serialized: bool, mmap_limit: i64) -> DbResult<Self> {
        let allocation = global_heap().allocate_zeroed(mem::size_of::<Self>())?;
        let admission = if serialized {
            mutex::mutex_alloc(SQLITE_MUTEX_RECURSIVE).map_err(|_| {
                DbError::new(ResultCode::NOMEM, "could not allocate connection mutex")
            })?
        } else {
            None
        };
        let mut databases = Vec::new();
        databases.try_reserve_exact(2)?;
        for (index, name, safety_level) in [
            (0, b"main".as_slice(), SQLITE_DEFAULT_SYNCHRONOUS + 1),
            (1, b"temp".as_slice(), 1),
        ] {
            databases.push(Db {
                schema_name: copy_bytes(name)?.into_boxed_slice(),
                btree: None,
                safety_level,
                explicit_synchronous: false,
                schema: SchemaId(index),
            });
        }
        let mut trees = Vec::new();
        trees.try_reserve_exact(2)?;
        trees.extend([None, None]);
        let interrupt = Arc::new(InterruptFlag::default());
        let mut memory = DbMemory::new(global_heap().clone(), Arc::clone(&interrupt));
        memory.set_extended_results(open_flags & OPEN_EXRESCODE != 0);
        let mut flags = ConnectionFlags::SHORT_COLUMN_NAMES
            .union(ConnectionFlags::ENABLE_TRIGGER)
            .union(ConnectionFlags::ENABLE_VIEW)
            .union(ConnectionFlags::CACHE_SPILL)
            .union(ConnectionFlags::ATTACH_CREATE)
            .union(ConnectionFlags::ATTACH_WRITE)
            .union(ConnectionFlags::COMMENTS)
            .union(ConnectionFlags::TRUSTED_SCHEMA)
            .union(ConnectionFlags::AUTO_INDEX)
            .with_default_recursive_triggers();
        if SQLITE_DQS & 1 != 0 {
            flags.insert(ConnectionFlags::DQS_DML);
        }
        if SQLITE_DQS & 2 != 0 {
            flags.insert(ConnectionFlags::DQS_DDL);
        }
        let mut limits = HARD_LIMITS;
        limits[SQLITE_LIMIT_WORKER_THREADS] = SQLITE_DEFAULT_WORKER_THREADS as i32;
        let id = CONNECTION_IDS
            .try_update(Relaxed, Relaxed, |id| id.checked_add(1))
            .map_err(|_| DbError::new(ResultCode::FULL, "connection ID space exhausted"))?;
        Ok(Self {
            id: ConnectionId(id),
            admission,
            allocation: Some(allocation),
            locks: BtreeLocks::default(),
            databases,
            trees,
            next_schema_id: 2,
            temp_schema: new_temp_schema(),
            memory,
            extended_results: open_flags & OPEN_EXRESCODE != 0,
            interrupt,
            functions: FunctionRegistry::default(),
            collations: ConnectionCollations::default(),
            hooks: ConnectionHooks::default(),
            client_data: ClientData::default(),
            fts5: None,
            statements: Vec::new(),
            active_statements: 0,
            read_statements: 0,
            extra_backup_pins: 0,
            flags,
            db_flags: DbFlags::default(),
            schema_load: SchemaInitInfo::default(),
            limits,
            value_length_limit: ValueLengthLimit::new(limits[0] as usize),
            value_float_digits: ValueFloatDigits::new(ValueSettings::default().float_digits),
            analysis_limit: 0,
            next_page_size: 0,
            next_auto_vacuum: None,
            default_locking_mode: LockingMode::Normal,
            mmap_limit,
            sorter_mmap_limit: i32::MAX,
            disabled_optimizations: 0,
            open_flags,
            auto_commit: true,
            temp_store: 0,
            savepoints: Vec::new(),
            statement_savepoints: 0,
            transaction_savepoint: false,
            deferred_constraints: 0,
            deferred_immediate_constraints: 0,
            last_rowid: 0,
            changes: ChangeCount::default(),
            total_changes: 0,
            vfs: None,
            busy: BusyHandler::new(None),
            busy_timeout: 0,
            trace_mask: 0,
            legacy_trace: None,
            profile: None,
            autovacuum_destructor: None,
            wal_auto_checkpoint: None,
            wal_hook_version: 0,
            error: ConnectionError::default(),
            state: OpenState::Busy,
            extension_libraries: ExtensionLibraries::default(),
        })
    }

    pub fn view(&self) -> ConnectionView<'_> {
        ConnectionView {
            id: self.id,
            databases: &self.databases,
            encoding: self.collations.encoding(),
            flags: self.flags,
            db_flags: self.db_flags,
            disabled_optimizations: self.disabled_optimizations,
            limits: &self.limits,
            schema_load: &self.schema_load,
            in_autocommit: self.auto_commit,
            open_state: self.state,
        }
    }

    pub fn tree_mut(&mut self, id: DbId) -> Option<&mut Btree> {
        self.trees.get_mut(id.index())?.as_mut()
    }

    pub fn memory(&self) -> &DbMemory {
        &self.memory
    }

    pub fn allocator(&mut self) -> core::malloc::DbAllocator<'_, '_, '_> {
        self.memory.allocator()
    }

    pub fn set_extended_results(&mut self, enabled: bool) {
        self.extended_results = enabled;
        super::part_02::sqlite3_extended_result_codes(&mut self.memory, enabled);
    }

    /// Install a B-tree opened with this connection's BtreeLocks.
    pub fn install_tree(&mut self, id: DbId, tree: Btree) -> Result<(), (DbError, Btree)> {
        let Some(slot) = self.trees.get_mut(id.index()).filter(|slot| slot.is_none()) else {
            return Err((misuse("invalid or occupied database slot"), tree));
        };
        if let Err(error) = tree.enter(&self.locks).map(drop) {
            return Err((error, tree));
        }
        let database = &mut self.databases[id.index()];
        database.btree = Some(BtreeId(database.schema.0));
        *slot = Some(tree);
        Ok(())
    }

    fn open_temp_database(&mut self) -> DbResult<()> {
        let index = DbId::TEMP.index();
        if self.trees[index].is_none() {
            let vfs = self
                .vfs
                .clone()
                .ok_or_else(|| misuse("connection has no VFS"))?;
            let tree = self.trees[index].insert(transaction::open_with_options(
                &mut self.locks,
                vfs,
                None,
                0,
                OpenFlags::READ_WRITE
                    | OpenFlags::CREATE
                    | OpenFlags::EXCLUSIVE
                    | OpenFlags::DELETE_ON_CLOSE
                    | OpenFlags::TEMP_DB,
                sqlite3_temp_in_memory(self.temp_store),
                self.mmap_limit,
            )?);
            let temp = &mut self.databases[index];
            temp.btree = Some(BtreeId(temp.schema.0));
            let guard = tree.enter(&self.locks)?;
            transaction::set_page_size(
                tree,
                &guard,
                self.next_page_size.max(0) as u32,
                Some(0),
                false,
            )?;
        }
        Ok(())
    }

    pub fn add_database_slot(&mut self, name: Box<[u8]>, safety_level: u8) -> DbResult<DbId> {
        let index = self.databases.len();
        let id = u8::try_from(index)
            .ok()
            .and_then(DbId::new)
            .ok_or_else(|| DbError::new(ResultCode::ERROR, "too many attached databases"))?;
        self.databases.try_reserve(1)?;
        self.trees.try_reserve(1)?;
        let schema = SchemaId(self.next_schema_id);
        self.next_schema_id = self
            .next_schema_id
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::FULL, "schema ID space exhausted"))?;
        self.databases.push(Db {
            schema_name: name,
            btree: None,
            safety_level,
            explicit_synchronous: false,
            schema,
        });
        self.trees.push(None);
        Ok(id)
    }

    fn collapse_detached_slots(&mut self) {
        let mut next = 2;
        for index in 2..self.trees.len() {
            if self.trees[index].is_some() {
                self.databases.swap(next, index);
                self.trees.swap(next, index);
                next += 1;
            }
        }
        self.databases.truncate(next);
        self.trees.truncate(next);
    }

    pub fn find_db_name(&self, name: &[u8]) -> Option<DbId> {
        let name = c_bytes(name);
        self.databases
            .iter()
            .enumerate()
            .rfind(|(index, slot)| {
                name.eq_ignore_ascii_case(&slot.schema_name)
                    || (*index == 0 && name.eq_ignore_ascii_case(b"main"))
            })
            .and_then(|(index, _)| DbId::new(index as u8))
    }

    fn set_error(&mut self, code: ResultCode, message: Option<&[u8]>) {
        if let Some(message) = message {
            self.set_error_with_format(code, b"%s", &[PrintfArg::Text(Some(message))]);
        } else {
            let vfs = &self.vfs;
            util::error(&mut self.error, code, || {
                vfs.as_deref().map_or(0, os::os_get_last_error)
            });
        }
    }

    fn set_error_with_format(&mut self, code: ResultCode, format: &[u8], args: &[PrintfArg<'_>]) {
        let vfs = &self.vfs;
        let last_error = || vfs.as_deref().map_or(0, os::os_get_last_error);
        let result = util::error_with_msg(&mut self.error, code, last_error, |_| {
            let message = sqlite3_vmprintf_for_connection(
                &self.memory.memory(),
                self.limits[0] as u32,
                format,
                args,
                &mut PrintfContext::default(),
            )?;
            Ok(Some(Cow::Owned(copy_bytes(&message)?)))
        });
        if let Err(error) = result {
            match error.code {
                ResultCode::NOMEM => {
                    self.memory.memory().oom_fault();
                }
                // A diagnostic that exceeds the length limit leaves the message unset.
                ResultCode::TOOBIG => {}
                _ => report(&error),
            }
        }
    }

    fn api_exit(&mut self, code: ResultCode) -> ResultCode {
        let oom = self.memory.malloc_failed() || code == ResultCode::IOERR_NOMEM;
        let result = self.memory.allocator().api_exit(code);
        if oom {
            self.error.code = ResultCode::NOMEM;
        }
        result
    }

    pub fn set_text_encoding(&mut self, encoding: Encoding) -> DbResult<()> {
        self.collations
            .sqlite3_set_text_encoding(encoding, &mut self.statements)
    }

    pub fn emit_trace(&self, event: TraceEvent<'_>, sql_text: Option<&[u8]>) {
        let bit = match &event {
            TraceEvent::Statement { text, .. } => {
                if self.trace_mask & SQLITE_TRACE_LEGACY != 0 {
                    if let Some(callback) = self.legacy_trace.clone() {
                        callback(text);
                    }
                    return;
                }
                TRACE_STMT
            }
            TraceEvent::Profile { elapsed_ns, .. } => {
                if self.trace_mask & (SQLITE_TRACE_XPROFILE | TRACE_PROFILE) != 0 {
                    if let (Some(callback), Some(text)) = (self.profile.clone(), sql_text) {
                        callback(text, *elapsed_ns);
                    }
                }
                TRACE_PROFILE
            }
            TraceEvent::Row(_) => 4,
            TraceEvent::Close(_) => 8,
        };
        if self.trace_mask & bit != 0 {
            if let Some(callback) = self.hooks.trace.clone() {
                callback(event);
            }
        }
    }
}

impl Connection {
    fn find_btree<'a>(databases: &[Db], trees: &'a [Option<Btree>], id: BtreeId) -> Option<&'a Btree> {
        databases
            .iter()
            .zip(trees)
            .find_map(|(slot, tree)| (slot.btree == Some(id)).then_some(tree.as_ref()).flatten())
    }
}

impl DatabaseLookup for Connection {
    fn databases(&self) -> &[Db] {
        &self.databases
    }

    fn btree(&self, id: BtreeId) -> Option<&Btree> {
        Self::find_btree(&self.databases, &self.trees, id)
    }
}

impl FileControlHost for Connection {
    fn file_control_admission(&self) -> Option<&MutexHandle> {
        self.admission.as_ref()
    }

    fn btree_locks(&self) -> &BtreeLocks {
        &self.locks
    }

    fn file_control_context(
        &mut self,
        id: BtreeId,
    ) -> Option<(&Btree, &BtreeLocks, Option<&mut BusyHandler>)> {
        let tree = Self::find_btree(&self.databases, &self.trees, id)?;
        Some((tree, &self.locks, Some(&mut self.busy)))
    }

    fn busy_count(&self) -> i32 {
        self.busy.count
    }

    fn set_busy_count(&mut self, count: i32) {
        self.busy.count = count;
    }
}

pub struct OpenOutcome {
    pub connection: Option<Connection>,
    pub code: ResultCode,
}

#[derive(Clone, Copy)]
struct OpenDefaults {
    slot_size: u16,
    slot_count: u32,
}

impl OpenDefaults {
    fn configure(self, db: &mut Connection) {
        if let Err(error) = db
            .memory
            .configure_lookaside(self.slot_size, self.slot_count)
        {
            // An extension may already have allocated from its own pool.
            if error.code != ResultCode::BUSY {
                report(&error);
            }
        }
        sqlite3_wal_autocheckpoint(db, SQLITE_DEFAULT_WAL_AUTOCHECKPOINT);
    }
}

fn auto_extension_error(db: &mut Connection, error: &DbError) {
    db.set_error_with_format(
        error.code,
        b"automatic extension loading failed: %s",
        &[PrintfArg::Text(Some(error.message_bytes()))],
    );
}

fn finish_open(db: &mut Connection, host: &mut impl ConnectionLifecycle) -> ResultCode {
    let code = sqlite3_errcode(Some(db));
    if code.primary() == ResultCode::NOMEM {
        close(db, host, true);
    } else if code != ResultCode::OK {
        db.state = OpenState::Sick;
    }
    code
}

fn begin_open_database<H: ConnectionLifecycle>(
    filename: Option<&[u8]>,
    mut flags: u32,
    vfs: Option<&[u8]>,
    host: &mut H,
    builtin_extensions: impl FnOnce(&mut Connection, &mut H) -> DbResult<()>,
) -> (OpenOutcome, Option<OpenDefaults>) {
    let absent = |code| {
        (
            OpenOutcome {
                connection: None,
                code,
            },
            None,
        )
    };
    if let Err(error) = sqlite3_initialize() {
        return absent(error.code);
    }
    let (serialized, mmap, defaults) = {
        let config = SQLITE3_CONFIG.read().expect("SQLite configuration lock");
        let serialized = config.core_mutex
            && flags & OPEN_NO_MUTEX == 0
            && (flags & OPEN_FULL_MUTEX != 0 || config.full_mutex);
        if flags & OPEN_PRIVATE_CACHE != 0 {
            flags &= !OPEN_SHARED_CACHE;
        } else if config.shared_cache_enabled {
            flags |= OPEN_SHARED_CACHE;
        }
        (
            serialized,
            config.mmap_size,
            OpenDefaults {
                slot_size: config.lookaside_size,
                slot_count: config.lookaside_count,
            },
        )
    };
    flags &= !OPEN_SANITIZE;
    let mut db = match Connection::new(flags, serialized, mmap) {
        Ok(db) => db,
        Err(error) => return absent(error.code),
    };
    let admission = db.admission.clone();
    let admission = admission.as_ref().map(MutexHandle::lock);
    let result = (|| {
        for encoding in [Encoding::Utf8, Encoding::Utf16Be, Encoding::Utf16Le] {
            register_collation(
                &mut db,
                b"BINARY",
                encoding as u8,
                Some(Box::new(sqlite3_binary_compare)),
                None,
                true,
            )?;
        }
        register_collation(
            &mut db,
            b"NOCASE",
            1,
            Some(Box::new(nocase_collating_func)),
            None,
            false,
        )?;
        register_collation(&mut db, b"RTRIM", 1, Some(Box::new(rtrim_coll_func)), None, false)?;
        if !matches!(flags & OPEN_ACCESS, 1 | 2 | 6) {
            return Err(misuse(sqlite3_errstr(ResultCode::MISUSE)));
        }
        let (selected, name) = sqlite3_parse_uri(vfs, filename.unwrap_or(b":memory:"), &mut flags)?;
        db.vfs = Some(Arc::clone(&selected));
        db.trees[0] = Some(
            transaction::open_with_options(
                &mut db.locks,
                selected,
                Some(&name),
                0,
                OpenFlags::from_bits(flags | OpenFlags::MAIN_DB.bits()),
                sqlite3_temp_in_memory(db.temp_store),
                db.mmap_limit,
            )
            .map_err(|error| DbError::new(error.code, sqlite3_errstr(error.code)))?,
        );
        db.databases[0].btree = Some(BtreeId(0));
        let encoding = {
            let tree = db.trees[0].as_ref().expect("main tree installed");
            let guard = tree.enter(&db.locks)?;
            sqlite3_schema_get(tree, &guard, |schema| schema.encoding.unwrap_or_default())?
        };
        db.set_text_encoding(encoding)?;
        db.state = OpenState::Open;
        sqlite3_register_per_connection_builtin_functions(&mut db.functions, builtins())
    })();
    let mut pending = None;
    if let Err(error) = result {
        let code = if error.code == ResultCode::IOERR_NOMEM {
            ResultCode::NOMEM
        } else {
            error.code
        };
        db.set_error(code, Some(error.message_bytes()));
    } else {
        match builtin_extensions(&mut db, host) {
            Err(error) => {
                db.set_error(error.code, None);
                defaults.configure(&mut db);
            }
            Ok(()) => {
                if let Err(error) = auto_load_extensions(&mut db) {
                    auto_extension_error(&mut db, &error);
                }
                if sqlite3_errcode(Some(&db)) == ResultCode::OK {
                    pending = Some(defaults);
                }
            }
        }
    }
    drop(admission);
    let code = finish_open(&mut db, host);
    if code.primary() == ResultCode::NOMEM {
        return absent(code);
    }
    (
        OpenOutcome {
            connection: Some(db),
            code,
        },
        pending,
    )
}

fn open_database<H: ConnectionLifecycle>(
    filename: Option<&[u8]>,
    flags: u32,
    vfs: Option<&[u8]>,
    host: &mut H,
    builtin_extensions: impl FnOnce(&mut Connection, &mut H) -> DbResult<()>,
) -> OpenOutcome {
    let (mut outcome, pending) =
        begin_open_database(filename, flags, vfs, host, builtin_extensions);
    if let (Some(db), Some(defaults)) = (&mut outcome.connection, pending) {
        let admission = sqlite3_db_mutex(db).cloned();
        let _admission = admission.as_ref().map(MutexHandle::lock);
        defaults.configure(db);
        outcome.code = finish_open(db, host);
        if outcome.code.primary() == ResultCode::NOMEM {
            outcome.connection = None;
        }
    }
    outcome
}

pub fn sqlite3_open_v2(
    filename: Option<&[u8]>,
    flags: u32,
    vfs: Option<&[u8]>,
    host: &mut impl OpenHost,
) -> OpenOutcome {
    open_database(filename, flags, vfs, host, sqlite3_builtin_extensions)
}

pub fn sqlite3_open(filename: Option<&[u8]>, host: &mut impl OpenHost) -> OpenOutcome {
    sqlite3_open_v2(filename, 6, None, host)
}

fn c_utf16(bytes: &[u8]) -> &[u8] {
    let len = bytes
        .as_chunks::<2>()
        .0
        .iter()
        .position(|pair| *pair == [0, 0])
        .map_or(bytes.len() & !1, |index| index * 2);
    &bytes[..len]
}

fn open_database16<H: ConnectionLifecycle>(
    filename: Option<&[u8]>,
    host: &mut H,
    builtin_extensions: impl FnOnce(&mut Connection, &mut H) -> DbResult<()>,
) -> OpenOutcome {
    let name = match open16_filename(filename) {
        Ok(name) => name,
        Err(error) => {
            return OpenOutcome {
                connection: None,
                code: error.code,
            }
        }
    };
    let mut opened = open_database(Some(&name), 6, None, host, builtin_extensions);
    if let Some(db) = opened
        .connection
        .as_mut()
        .filter(|_| opened.code == ResultCode::OK)
    {
        opened.code = finish_open16(db);
    }
    opened.code = opened.code.primary();
    opened
}

fn open16_filename(filename: Option<&[u8]>) -> DbResult<Vec<u8>> {
    sqlite3_initialize()?;
    utf16_to_utf8(c_utf16(filename.unwrap_or_default()), SQLITE_UTF16NATIVE).map_err(|mut error| {
        error.code = error.code.primary();
        error
    })
}

fn finish_open16(db: &mut Connection) -> ResultCode {
    let result = (|| {
        let tree = db.trees[0].as_ref().expect("open database has a main tree");
        let guard = tree.enter(&db.locks)?;
        let set_encoding = mutation::with_schema(tree, &guard, |schema| {
            if schema.flags.contains(SchemaFlags::LOADED) {
                false
            } else {
                schema.encoding = Some(SQLITE_UTF16NATIVE);
                true
            }
        })?;
        drop(guard);
        if set_encoding {
            db.set_text_encoding(SQLITE_UTF16NATIVE)?;
        }
        Ok::<_, DbError>(())
    })();
    if let Err(error) = result {
        db.set_error(error.code, Some(error.message_bytes()));
        db.state = OpenState::Sick;
        sqlite3_errcode(Some(db))
    } else {
        ResultCode::OK
    }
}

pub fn sqlite3_open16(filename: Option<&[u8]>, host: &mut impl OpenHost) -> OpenOutcome {
    open_database16(filename, host, sqlite3_builtin_extensions)
}

pub fn sqlite3_db_mutex(db: &Connection) -> Option<&MutexHandle> {
    db.admission.as_ref()
}

pub fn sqlite3_db_release_memory(db: &Connection) -> DbResult<()> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    let all = db.locks.enter_all();
    for tree in db.trees.iter().flatten() {
        btree::shrink_cache(tree, &all)?;
    }
    Ok(())
}

pub fn sqlite3_db_cacheflush(db: &mut Connection) -> DbResult<()> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    let all = db.locks.enter_all();
    let mut busy = None;
    for tree in db.trees.iter().flatten() {
        match btree::flush_cache(tree, &all, &mut db.busy) {
            Err(error) if error.code == ResultCode::BUSY => {
                busy = Some(error);
            }
            result => result?,
        }
    }
    busy.map_or(Ok(()), Err)
}

fn lookaside_dimensions(size: i32, count: i32) -> (u16, u32) {
    let size = (size & !7).min(65528);
    if size <= mem::size_of::<usize>() as i32 || count <= 0 {
        return (0, 0);
    }
    (size as u16, count.min(0x7fff_0000 / size) as u32)
}

fn setup_lookaside(
    memory: &mut DbMemory,
    backing: Option<&mut dyn LookasideBacking>,
    size: i32,
    count: i32,
) -> DbResult<()> {
    let (size, count) = lookaside_dimensions(size, count);
    match backing {
        Some(backing) => memory.configure_lookaside_with_buffer(size, count, backing),
        None => memory.configure_lookaside(size, count),
    }
}

pub enum DbConfig<'a> {
    MainDbName(&'a [u8]),
    Lookaside {
        backing: Option<&'a mut dyn LookasideBacking>,
        size: i32,
        count: i32,
    },
    Flag {
        op: i32,
        on: i32,
        result: Option<&'a mut i32>,
    },
}

pub fn sqlite3_db_config(db: &mut Connection, config: DbConfig<'_>) -> DbResult<()> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    match config {
        DbConfig::MainDbName(name) => {
            db.databases[0].schema_name = copy_bytes(c_bytes(name))?.into_boxed_slice()
        }
        DbConfig::Lookaside {
            backing,
            size,
            count,
        } => setup_lookaside(&mut db.memory, backing, size, count)?,
        DbConfig::Flag { op, on, result } => {
            let mask = match op {
                1002 => ConnectionFlags::FOREIGN_KEYS,
                1003 => ConnectionFlags::ENABLE_TRIGGER,
                1004 => ConnectionFlags::FTS3_TOKENIZER,
                1005 => ConnectionFlags::LOAD_EXTENSION,
                1006 => ConnectionFlags::NO_CHECKPOINT_ON_CLOSE,
                1007 => ConnectionFlags::ENABLE_QPSG,
                1008 => ConnectionFlags::TRIGGER_EQP,
                1009 => ConnectionFlags::RESET_DATABASE,
                1010 => ConnectionFlags::DEFENSIVE,
                1011 => ConnectionFlags::WRITE_SCHEMA.union(ConnectionFlags::NO_SCHEMA_ERROR),
                1012 => ConnectionFlags::LEGACY_ALTER,
                1013 => ConnectionFlags::DQS_DML,
                1014 => ConnectionFlags::DQS_DDL,
                1015 => ConnectionFlags::ENABLE_VIEW,
                1016 => ConnectionFlags::LEGACY_FILE_FORMAT,
                1017 => ConnectionFlags::TRUSTED_SCHEMA,
                1018 => ConnectionFlags::STMT_SCAN_STATUS,
                1019 => ConnectionFlags::REVERSE_ORDER,
                1020 => ConnectionFlags::ATTACH_CREATE,
                1021 => ConnectionFlags::ATTACH_WRITE,
                1022 => ConnectionFlags::COMMENTS,
                _ => {
                    return Err(DbError::new(
                        ResultCode::ERROR,
                        "unsupported database configuration option",
                    ))
                }
            };
            let old = db.flags;
            if on > 0 {
                db.flags.insert(mask);
            } else if on == 0 {
                db.flags.remove(mask);
            }
            if old != db.flags {
                StatementExpiration::expire_all(&mut db.statements, false);
            }
            if let Some(result) = result {
                *result = i32::from(db.flags.intersects(mask));
            }
        }
    }
    Ok(())
}

pub fn sqlite3_limit(db: &mut Connection, limit: i32, value: i32) -> i32 {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    let Ok(index) = usize::try_from(limit) else {
        return -1;
    };
    let Some(current) = db.limits.get_mut(index) else {
        return -1;
    };
    let old = *current;
    if value >= 0 {
        *current = value.clamp(
            if index == 0 { SQLITE_MIN_LENGTH } else { 0 },
            HARD_LIMITS[index],
        );
        if index == 0 {
            db.value_length_limit.set(*current as usize);
        }
    }
    old
}

pub const fn sqlite3_temp_in_memory(temp_store: u8) -> bool {
    match SQLITE_TEMP_STORE {
        1 => temp_store == 2,
        2 => temp_store != 1,
        3 => true,
        _ => false,
    }
}

pub fn sqlite3_last_insert_rowid(db: &Connection) -> i64 {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.last_rowid
}

pub fn sqlite3_set_last_insert_rowid(db: &mut Connection, rowid: i64) {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.last_rowid = rowid;
}

pub fn sqlite3_changes64(db: &Connection) -> i64 {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.changes.get()
}

pub fn sqlite3_changes(db: &Connection) -> i32 {
    sqlite3_changes64(db) as i32
}

pub fn sqlite3_total_changes64(db: &Connection) -> i64 {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.total_changes
}

pub fn sqlite3_total_changes(db: &Connection) -> i32 {
    sqlite3_total_changes64(db) as i32
}

pub fn sqlite3_txn_state(db: &Connection, schema: Option<&[u8]>) -> i32 {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    if let Some(schema) = schema {
        return db.find_db_name(schema).map_or(-1, |id| {
            mutation::transaction_state(db.trees[id.index()].as_ref()) as i32
        });
    }
    db.trees
        .iter()
        .map(|tree| mutation::transaction_state(tree.as_ref()) as i32)
        .max()
        .unwrap_or(-1)
}

pub fn sqlite3_close_savepoints(db: &mut Connection) {
    db.savepoints.clear();
    db.statement_savepoints = 0;
    db.transaction_savepoint = false;
}

fn connection_is_busy(db: &Connection) -> bool {
    !db.statements.is_empty()
        || db.extra_backup_pins != 0
        || db.trees.iter().flatten().any(mutation::is_in_backup)
}

fn disconnect_all_vtab(db: &mut Connection, host: &mut impl ConnectionLifecycle) {
    let guard = db.locks.enter_all();
    host.disconnect_all_vtabs(&db.databases, &db.trees, &guard, &mut db.statements);
    host.unlock_pending_vtabs();
}

fn close(
    db: &mut Connection,
    host: &mut impl ConnectionLifecycle,
    force_zombie: bool,
) -> ResultCode {
    if !util::safety_check_sick_or_ok(db.state) {
        return ResultCode::MISUSE;
    }
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    db.emit_trace(TraceEvent::Close(db.id), None);
    close_after_trace(db, host, force_zombie)
}

fn close_after_trace(
    db: &mut Connection,
    host: &mut impl ConnectionLifecycle,
    force_zombie: bool,
) -> ResultCode {
    disconnect_all_vtab(db, host);
    host.rollback_vtabs(&mut db.statements);
    if !force_zombie && connection_is_busy(db) {
        db.set_error(
            ResultCode::BUSY,
            Some(b"unable to close due to unfinalized statements or unfinished backups"),
        );
        return ResultCode::BUSY;
    }
    db.client_data.clear();
    db.state = OpenState::Zombie;
    sqlite3_leave_mutex_and_close_zombie(db, host);
    ResultCode::OK
}

pub fn sqlite3_close(
    db: Option<&mut Connection>,
    host: &mut impl ConnectionLifecycle,
) -> ResultCode {
    db.map_or(ResultCode::OK, |db| close(db, host, false))
}

pub fn sqlite3_close_v2(
    db: Option<&mut Connection>,
    host: &mut impl ConnectionLifecycle,
) -> ResultCode {
    db.map_or(ResultCode::OK, |db| close(db, host, true))
}

fn clear_schema(
    schema: &mut Schema,
    deferred: bool,
    host: &mut impl SchemaCleanup,
) -> DbResult<()> {
    if deferred {
        schema.flags.insert(SchemaFlags::RESET_WANTED);
        Ok(())
    } else {
        sqlite3_schema_clear(schema, host)
    }
}

fn clear_tree_schema(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    deferred: bool,
    host: &mut impl SchemaCleanup,
) -> DbResult<()> {
    if mutation::with_existing_schema(tree, guard, |schema| schema.is_some())? {
        mutation::with_schema(tree, guard, |schema| clear_schema(schema, deferred, host))?
    } else {
        Ok(())
    }
}

struct BenignMalloc;

impl BenignMalloc {
    fn begin() -> Self {
        begin_benign_malloc();
        Self
    }
}

impl Drop for BenignMalloc {
    fn drop(&mut self) {
        end_benign_malloc();
    }
}

pub fn sqlite3_rollback_all(
    db: &mut Connection,
    trip_code: ResultCode,
    host: &mut impl ConnectionLifecycle,
) {
    if rollback_all_before_hook(db, trip_code, host) {
        if let Some(callback) = db.hooks.rollback.clone() {
            callback();
        }
    }
}

fn rollback_all_before_hook(
    db: &mut Connection,
    trip_code: ResultCode,
    host: &mut impl ConnectionLifecycle,
) -> bool {
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let benign = BenignMalloc::begin();
    let guard = db.locks.enter_all();
    let schema_change = db.db_flags.contains(DbFlags::SCHEMA_CHANGE)
        && db.schema_load.busy == SchemaLoadState::Idle;
    let mut collapse = false;
    let mut in_transaction = false;
    for tree in db.trees.iter_mut().flatten() {
        in_transaction |= mutation::transaction_state(Some(tree)) == TransactionState::Write;
        if let Err(error) = transaction::rollback(
            tree,
            &guard,
            trip_code,
            !schema_change,
            db.read_statements > 1,
        ) {
            report(&error);
        }
    }
    host.rollback_vtabs(&mut db.statements);
    drop(benign);
    if schema_change {
        StatementExpiration::expire_all(&mut db.statements, false);
        let deferred = host.schema_reset_deferred();
        collapse = !deferred;
        for tree in db.trees.iter().flatten() {
            if let Err(error) = clear_tree_schema(tree, &guard, deferred, host) {
                report(&error);
            }
        }
        if let Err(error) = clear_schema(&mut db.temp_schema, deferred, host) {
            report(&error);
        }
        db.db_flags
            .remove(DbFlags::SCHEMA_CHANGE.union(DbFlags::SCHEMA_KNOWN_OK));
        host.unlock_pending_vtabs();
    }
    drop(guard);
    if collapse {
        db.collapse_detached_slots();
    }
    db.deferred_constraints = 0;
    db.deferred_immediate_constraints = 0;
    db.flags
        .remove(ConnectionFlags::DEFER_FOREIGN_KEYS.union(ConnectionFlags::CORRUPT_READONLY));
    in_transaction || !db.auto_commit
}

pub fn sqlite3_leave_mutex_and_close_zombie(
    db: &mut Connection,
    host: &mut impl ConnectionLifecycle,
) {
    let admission = db.admission.clone();
    let guard = admission.as_ref().map(MutexHandle::lock);
    if db.state != OpenState::Zombie || connection_is_busy(db) {
        return;
    }
    sqlite3_rollback_all(db, ResultCode::OK, host);
    sqlite3_close_savepoints(db);
    let policy = if db.flags.contains(ConnectionFlags::NO_CHECKPOINT_ON_CLOSE) {
        ClosePolicy::NoCheckpoint
    } else {
        ClosePolicy::Checkpoint
    };
    for (slot, tree) in db.databases.iter_mut().zip(&mut db.trees) {
        if let Some(tree) = tree.take() {
            if let Err(error) =
                close_btree_with_schema(&mut db.locks, tree, policy, &db.interrupt, host)
            {
                report(&error);
            }
        }
        slot.btree = None;
    }
    if let Err(error) = sqlite3_schema_clear(&mut db.temp_schema, host) {
        report(&error);
    }
    host.unlock_pending_vtabs();
    db.databases.truncate(2);
    db.trees.truncate(2);
    host.connection_closed(db.id);
    drop(mem::take(&mut db.functions));
    drop(mem::take(&mut db.collations));
    host.release_modules();
    db.fts5.take();
    util::error_clear(&mut db.error);
    db.state = OpenState::Error;
    db.temp_schema = Schema::default();
    drop(db.autovacuum_destructor.take());
    db.hooks = ConnectionHooks::default();
    db.legacy_trace = None;
    db.profile = None;
    db.busy = BusyHandler::new(None);
    host.close_extensions();
    sqlite3_close_extensions(&mut db.extension_libraries);
    db.vfs = None;
    drop(guard);
    db.state = OpenState::Closed;
    db.admission = None;
    debug_assert_eq!(db.memory.lookaside_status(false).0, 0);
    if let Err(error) = db.memory.configure_lookaside(0, 0) {
        report(&error);
    }
    db.allocation = None;
}

pub const fn sqlite3_errstr(code: ResultCode) -> &'static str {
    const UNKNOWN: &str = "unknown error";
    const MESSAGES: [&str; 29] = [
        "not an error",
        "SQL logic error",
        UNKNOWN,
        "access permission denied",
        "query aborted",
        "database is locked",
        "database table is locked",
        "out of memory",
        "attempt to write a readonly database",
        "interrupted",
        "disk I/O error",
        "database disk image is malformed",
        "unknown operation",
        "database or disk is full",
        "unable to open database file",
        "locking protocol",
        UNKNOWN,
        "database schema has changed",
        "string or blob too big",
        "constraint failed",
        "datatype mismatch",
        "bad parameter or other API misuse",
        UNKNOWN,
        "authorization denied",
        UNKNOWN,
        "column index out of range",
        "file is not a database",
        "notification message",
        "warning message",
    ];
    match code.0 {
        516 => "abort due to ROLLBACK",
        100 => "another row available",
        101 => "no more rows available",
        _ => {
            let primary = code.primary().0 as usize;
            if primary < MESSAGES.len() {
                MESSAGES[primary]
            } else {
                UNKNOWN
            }
        }
    }
}

pub fn sqlite3_extended_errcode(db: Option<&Connection>) -> ResultCode {
    let Some(db) = db else {
        return ResultCode::NOMEM;
    };
    if !util::safety_check_sick_or_ok(db.state) {
        return ResultCode::MISUSE;
    }
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    if db.memory.malloc_failed() {
        ResultCode::NOMEM
    } else {
        db.error.code
    }
}

pub fn sqlite3_errcode(db: Option<&Connection>) -> ResultCode {
    let code = sqlite3_extended_errcode(db);
    if db.is_some_and(|db| db.extended_results) {
        code
    } else {
        code.primary()
    }
}

pub fn sqlite3_errmsg(db: Option<&Connection>) -> &[u8] {
    let Some(db) = db else {
        return sqlite3_errstr(ResultCode::NOMEM).as_bytes();
    };
    if !util::safety_check_sick_or_ok(db.state) {
        return sqlite3_errstr(ResultCode::MISUSE).as_bytes();
    }
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    if db.memory.malloc_failed() {
        return sqlite3_errstr(ResultCode::NOMEM).as_bytes();
    }
    if db.error.code != ResultCode::OK {
        if let Some(message) = db.error.message() {
            return message;
        }
    }
    sqlite3_errstr(db.error.code).as_bytes()
}

const fn utf16_ascii<const N: usize>(text: &[u8; N]) -> [u16; N] {
    let mut words = [0; N];
    let mut i = 0;
    while i < N {
        words[i] = text[i] as u16;
        i += 1;
    }
    words
}

pub fn sqlite3_errmsg16(db: Option<&mut Connection>) -> DbResult<Cow<'static, [u16]>> {
    const OOM: &[u16] = &utf16_ascii(b"out of memory\0");
    const MISUSE: &[u16] = &utf16_ascii(b"bad parameter or other API misuse\0");
    let Some(db) = db else {
        return Ok(Cow::Borrowed(OOM));
    };
    if !util::safety_check_sick_or_ok(db.state) {
        return Ok(Cow::Borrowed(MISUSE));
    }
    let admission = db.admission.clone();
    let _guard = admission.as_ref().map(MutexHandle::lock);
    if db.memory.malloc_failed() {
        return Ok(Cow::Borrowed(OOM));
    }
    if db.error.message().is_none() {
        db.set_error(
            db.error.code,
            Some(sqlite3_errstr(db.error.code).as_bytes()),
        );
    }
    let result = (|| {
        let text = db
            .error
            .message()
            .ok_or_else(|| DbError::new(ResultCode::NOMEM, "out of memory"))?;
        let mut value = Mem::new(ValueSettings::default()).with_memory(db.memory.memory());
        value.set_text(
            Some(ByteSource::Transient(text)),
            ByteLength::Exact(text.len()),
        )?;
        let bytes = value
            .terminated_text(SQLITE_UTF16NATIVE)?
            .expect("non-null diagnostic text");
        let (words, tail) = bytes.as_chunks::<2>();
        debug_assert!(tail.is_empty());
        let mut out = Vec::new();
        out.try_reserve_exact(words.len())?;
        out.extend(words.iter().copied().map(u16::from_ne_bytes));
        Ok(Cow::Owned(out))
    })();
    db.memory.allocator().oom_clear();
    result
}

pub fn sqlite3_set_errmsg(
    db: &mut Connection,
    code: ResultCode,
    message: Option<&[u8]>,
) -> ResultCode {
    if !util::safety_check_ok(Some(db.state)) {
        return ResultCode::MISUSE;
    }
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    db.set_error(code, message.map(c_bytes));
    db.api_exit(ResultCode::OK)
}

pub fn sqlite3_error_offset(db: Option<&Connection>) -> i32 {
    let Some(db) = db.filter(|db| util::safety_check_sick_or_ok(db.state)) else {
        return -1;
    };
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    match db.error.byte_offset {
        ErrorOffset::Located(offset) if db.error.code != ResultCode::OK => {
            i32::try_from(offset).unwrap_or(-1)
        }
        _ => -1,
    }
}

pub fn sqlite3_system_errno(db: Option<&Connection>) -> i32 {
    db.map_or(0, |db| {
        let _admission = db.admission.as_ref().map(MutexHandle::lock);
        db.error.system_errno
    })
}

const BUSY_DELAYS: [u8; 12] = [1, 2, 5, 10, 15, 20, 25, 25, 25, 50, 50, 100];
const BUSY_TOTALS: [u8; BUSY_DELAYS.len()] = [0, 1, 3, 8, 18, 33, 53, 78, 103, 128, 178, 228];

fn default_busy_delay(timeout: i32, count: i32) -> Option<Duration> {
    let count = usize::try_from(count).ok()?;
    let index = count.min(BUSY_DELAYS.len() - 1);
    let delay = i64::from(BUSY_DELAYS[index]);
    let prior = i64::from(BUSY_TOTALS[index]) + delay * (count - index) as i64;
    let ms = delay.min(i64::from(timeout) - prior);
    (ms > 0).then(|| Duration::from_millis(ms as u64))
}

pub fn sqlite3_invoke_busy_handler(handler: &mut BusyHandler) -> bool {
    handler.invoke()
}

pub fn sqlite3_busy_handler(
    db: &mut Connection,
    handler: Option<Box<dyn FnMut(i32) -> bool + Send>>,
) {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.busy = BusyHandler::new(handler);
    db.busy_timeout = 0;
}

pub fn sqlite3_busy_timeout(db: &mut Connection, ms: i32) {
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let handler = if ms > 0 {
        let vfs = db.vfs.clone();
        Some(Box::new(move |count| {
            let Some(delay) = default_busy_delay(ms, count) else {
                return false;
            };
            if let Some(vfs) = &vfs {
                os::os_sleep(vfs.as_ref(), delay);
            } else {
                thread::sleep(delay);
            }
            true
        }) as Box<dyn FnMut(i32) -> bool + Send>)
    } else {
        None
    };
    sqlite3_busy_handler(db, handler);
    db.busy_timeout = ms.max(0);
}

pub fn sqlite3_setlk_timeout(_db: &mut Connection, ms: i32, _flags: i32) -> ResultCode {
    // The active Unix profile does not compile in SQLITE_ENABLE_SETLK_TIMEOUT.
    if ms < -1 {
        ResultCode::RANGE
    } else {
        ResultCode::OK
    }
}

pub fn sqlite3_progress_handler(db: &mut Connection, ops: i32, handler: Option<CommitHook>) {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.hooks.progress_interrupt = handler
        .filter(|_| ops > 0)
        .map(|handler| (ops as u32, handler));
}

pub fn sqlite3_interrupt(interrupt: &InterruptFlag) {
    interrupt.store(true);
}

pub fn sqlite3_is_interrupted(interrupt: &InterruptFlag) -> bool {
    interrupt.load()
}

pub fn sqlite3_trace(
    db: &mut Connection,
    callback: Option<LegacyTraceHook>,
) -> Option<LegacyTraceHook> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.trace_mask = if callback.is_some() {
        SQLITE_TRACE_LEGACY
    } else {
        0
    };
    db.hooks.trace = None;
    mem::replace(&mut db.legacy_trace, callback)
}

pub fn sqlite3_trace_v2(db: &mut Connection, mask: u32, callback: Option<TraceHook>) {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.trace_mask = if callback.is_some() { mask as u8 } else { 0 };
    db.legacy_trace = None;
    db.hooks.trace = callback.filter(|_| mask != 0);
}

pub fn sqlite3_profile(db: &mut Connection, callback: Option<ProfileHook>) -> Option<ProfileHook> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.trace_mask &= SQLITE_TRACE_NONLEGACY_MASK;
    if callback.is_some() {
        db.trace_mask |= SQLITE_TRACE_XPROFILE;
    }
    mem::replace(&mut db.profile, callback)
}

pub fn sqlite3_commit_hook(
    db: &mut Connection,
    callback: Option<CommitHook>,
) -> Option<CommitHook> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    mem::replace(&mut db.hooks.commit_veto, callback)
}

pub fn sqlite3_update_hook(
    db: &mut Connection,
    callback: Option<UpdateHook>,
) -> Option<UpdateHook> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    mem::replace(&mut db.hooks.update, callback)
}

pub fn sqlite3_rollback_hook(
    db: &mut Connection,
    callback: Option<RollbackHook>,
) -> Option<RollbackHook> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    mem::replace(&mut db.hooks.rollback, callback)
}

pub fn sqlite3_preupdate_hook(
    db: &mut Connection,
    callback: Option<PreUpdateHook>,
) -> Option<PreUpdateHook> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    mem::replace(&mut db.hooks.pre_update, callback)
}

pub fn sqlite3_autovacuum_pages(
    db: &mut Connection,
    callback: Option<AutoVacuumHook>,
    destructor: Option<FuncDestructor>,
) -> ResultCode {
    if !util::safety_check_ok(Some(db.state)) {
        return ResultCode::MISUSE;
    }
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    drop(db.autovacuum_destructor.take());
    db.hooks.auto_vacuum = callback;
    db.autovacuum_destructor = destructor;
    ResultCode::OK
}

pub enum WalRegistration {
    Auto(i32),
    Hook(WalHook),
}

pub fn sqlite3_wal_autocheckpoint(db: &mut Connection, frames: i32) {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.hooks.wal = None;
    db.wal_auto_checkpoint = (frames > 0).then_some(frames);
    db.wal_hook_version = db.wal_hook_version.wrapping_add(1);
}

/// Changes whenever SQL or an API call replaces the WAL hook registration.
pub fn wal_hook_version(db: &Connection) -> u64 {
    db.wal_hook_version
}

pub fn sqlite3_wal_hook(db: &mut Connection, callback: Option<WalHook>) -> Option<WalRegistration> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    db.wal_hook_version = db.wal_hook_version.wrapping_add(1);
    let threshold = db.wal_auto_checkpoint.take();
    mem::replace(&mut db.hooks.wal, callback)
        .map(WalRegistration::Hook)
        .or_else(|| threshold.map(WalRegistration::Auto))
}

pub fn sqlite3_wal_default_hook(db: &mut Connection, schema: &[u8], frames: i32, threshold: i32) {
    if frames >= threshold {
        let _benign = BenignMalloc::begin();
        // A post-commit automatic checkpoint cannot fail the committing statement.
        let _ = sqlite3_wal_checkpoint(db, Some(schema));
    }
}

pub fn run_wal_hook(db: &mut Connection, schema: &[u8], frames: i32) -> DbResult<()> {
    if let Some(callback) = db.hooks.wal.clone() {
        callback(db.id, schema, frames)?;
    } else if let Some(threshold) = db.wal_auto_checkpoint {
        sqlite3_wal_default_hook(db, schema, frames, threshold);
    }
    Ok(())
}

impl CheckpointHost for Connection {
    fn checkpoint(
        &mut self,
        db: Option<DbId>,
        mode: CheckpointMode,
    ) -> DbResult<CheckpointOutcome> {
        let mut frames = None;
        checkpoint(self, db, mode, &mut frames).map(|busy| {
            if busy {
                CheckpointOutcome::Busy(frames)
            } else {
                CheckpointOutcome::Complete(frames)
            }
        })
    }
}

fn checkpoint(
    db: &mut Connection,
    target: Option<DbId>,
    mode: CheckpointMode,
    first_frames: &mut Option<CheckpointFrames>,
) -> DbResult<bool> {
    let _admission = db.admission.as_ref().map(MutexHandle::lock);
    let mut first = true;
    let mut busy = false;
    for (index, tree) in db.trees.iter().enumerate() {
        if target.is_some_and(|id| id.index() != index) {
            continue;
        }
        if let Some(tree) = tree {
            let guard = tree.enter(&db.locks)?;
            match btree::checkpoint_with_busy(tree, &guard, mode, &db.interrupt, &mut db.busy) {
                Ok(outcome) => {
                    if first {
                        *first_frames = outcome.frames();
                    }
                    busy |= outcome.status() == ResultCode::BUSY;
                }
                Err(error) if error.code == ResultCode::BUSY => busy = true,
                Err(error) => return Err(error),
            }
        }
        first = false;
    }
    Ok(busy)
}

pub fn sqlite3_wal_checkpoint_v2(
    db: &mut Connection,
    schema: Option<&[u8]>,
    mode: i32,
    mut log: Option<&mut i32>,
    mut backfilled: Option<&mut i32>,
) -> ResultCode {
    if let Some(log) = log.as_deref_mut() {
        *log = -1;
    }
    if let Some(backfilled) = backfilled.as_deref_mut() {
        *backfilled = -1;
    }
    let mode = match mode {
        -1 => CheckpointMode::Noop,
        0 => CheckpointMode::Passive,
        1 => CheckpointMode::Full,
        2 => CheckpointMode::Restart,
        3 => CheckpointMode::Truncate,
        _ => {
            report(&misuse("invalid checkpoint mode"));
            return ResultCode::MISUSE;
        }
    };
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let target = schema.map(c_bytes).filter(|name| !name.is_empty());
    let mut frames = None;
    let code = match target.map(|name| db.find_db_name(name)) {
        Some(None) => {
            let error = argument_error(
                ResultCode::ERROR,
                b"unknown database: ",
                target.unwrap_or_default(),
            );
            db.set_error(error.code, Some(error.message_bytes()));
            error.code
        }
        target => {
            db.busy.reset();
            let code = match checkpoint(db, target.flatten(), mode, &mut frames) {
                Ok(false) => ResultCode::OK,
                Ok(true) => ResultCode::BUSY,
                Err(error) => error.code,
            };
            db.set_error(code, None);
            code
        }
    };
    if let Some(frames) = frames {
        if let Some(log) = log {
            *log = frames.log;
        }
        if let Some(backfilled) = backfilled {
            *backfilled = frames.backfilled;
        }
    }
    let code = db.api_exit(code);
    if db.active_statements == 0 {
        db.interrupt.store(false);
    }
    code
}

pub fn sqlite3_wal_checkpoint(db: &mut Connection, schema: Option<&[u8]>) -> ResultCode {
    sqlite3_wal_checkpoint_v2(db, schema, CheckpointMode::Passive as i32, None, None)
}

pub fn sqlite3_binary_compare(a: &[u8], b: &[u8]) -> Ordering {
    a.cmp(b)
}

fn rtrim_coll_func(a: &[u8], b: &[u8]) -> Ordering {
    fn trim(text: &[u8]) -> &[u8] {
        let length = text
            .iter()
            .rposition(|&b| b != b' ')
            .map_or(0, |index| index + 1);
        &text[..length]
    }
    sqlite3_binary_compare(trim(a), trim(b))
}

fn nocase_collating_func(a: &[u8], b: &[u8]) -> Ordering {
    util::strnicmp(Some(a), Some(b), a.len().min(b.len()))
        .cmp(&0)
        .then_with(|| a.len().cmp(&b.len()))
}

type CollationDestructor = Box<dyn FnOnce() + Send + Sync>;

pub fn collation_sequence(
    name: &[u8],
    encoding: u8,
    compare: Option<Box<CollationComparator>>,
    destructor: Option<CollationDestructor>,
) -> DbResult<CollSeq> {
    let enc = match encoding {
        1 => Encoding::Utf8,
        2 => Encoding::Utf16Le,
        3 => Encoding::Utf16Be,
        4 | 8 => SQLITE_UTF16NATIVE,
        _ => return Err(misuse("invalid collation encoding")),
    };
    Ok(CollSeq {
        name: copy_bytes(c_bytes(name))?.into_boxed_slice(),
        encoding: enc,
        aligned: encoding & 8 != 0,
        compare,
        destructor,
    })
}

fn register_collation(
    db: &mut Connection,
    name: &[u8],
    encoding: u8,
    compare: Option<Box<CollationComparator>>,
    destructor: Option<CollationDestructor>,
    builtin_binary: bool,
) -> DbResult<()> {
    let sequence = collation_sequence(name, encoding, compare, destructor)?;
    let mut context = CollationContext {
        memory: &db.memory,
        error: &mut db.error,
        suppress_errors: false,
        max_length: db.limits[0] as u32,
        active_statements: db.active_statements != 0,
        statements: &mut db.statements,
    };
    db.collations.register_collation(&mut context, sequence, builtin_binary)
}

pub fn sqlite3_create_collation_v2(
    db: &mut Connection,
    name: &[u8],
    encoding: i32,
    compare: Option<Box<CollationComparator>>,
    destructor: Option<CollationDestructor>,
) -> ResultCode {
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let result = register_collation(db, name, encoding as u8, compare, destructor, false);
    registration_exit(db, result)
}

pub fn sqlite3_create_collation(
    db: &mut Connection,
    name: &[u8],
    encoding: i32,
    compare: Option<Box<CollationComparator>>,
) -> ResultCode {
    sqlite3_create_collation_v2(db, name, encoding, compare, None)
}

pub fn sqlite3_create_collation16(
    db: &mut Connection,
    name: &[u8],
    encoding: i32,
    compare: Option<Box<CollationComparator>>,
) -> ResultCode {
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let result = utf16_to_utf8(c_utf16(name), SQLITE_UTF16NATIVE)
        .and_then(|name| register_collation(db, &name, encoding as u8, compare, None, false));
    registration_exit(db, result)
}

fn registration_exit(db: &mut Connection, result: DbResult<()>) -> ResultCode {
    let code = result.err().map_or(ResultCode::OK, |error| {
        if error.code == ResultCode::BUSY {
            db.set_error(error.code, Some(error.message_bytes()));
        } else if error.code == ResultCode::NOMEM {
            db.memory.memory().oom_fault();
        } else {
            report(&error);
        }
        error.code
    });
    db.api_exit(code)
}

pub(crate) fn builtins() -> &'static FuncDefHash {
    SQLITE3_BUILTIN_FUNCTIONS
        .get()
        .expect("SQLite function registry initialized")
}

pub fn sqlite3_create_func(
    db: &mut Connection,
    name: &[u8],
    arity: i32,
    encoding_flags: u32,
    implementation: FunctionImplementation,
    destructor: Option<Arc<FuncDestructor>>,
) -> DbResult<()> {
    db.function_registrations()
        .create(name, arity, encoding_flags, implementation, destructor)
}

struct FunctionRegistrations<'a> {
    functions: &'a mut FunctionRegistry,
    statements: &'a mut [StatementExpiration],
    active: bool,
    prefer_builtin: bool,
}

impl Connection {
    fn function_registrations(&mut self) -> FunctionRegistrations<'_> {
        FunctionRegistrations {
            functions: &mut self.functions,
            statements: &mut self.statements,
            active: self.active_statements != 0,
            prefer_builtin: self.db_flags.contains(DbFlags::PREFER_BUILTIN),
        }
    }
}

impl FunctionRegistrations<'_> {
    fn create(
        &mut self,
        name: &[u8],
        arity: i32,
        encoding_flags: u32,
        implementation: FunctionImplementation,
        destructor: Option<Arc<FuncDestructor>>,
    ) -> DbResult<()> {
        let name = c_bytes(name);
        if !(-1..=i32::from(SQLITE_MAX_FUNCTION_ARG)).contains(&arity)
            || name.len() > u8::MAX as usize
            || matches!(implementation, FunctionImplementation::Inline(_))
        {
            return Err(misuse("invalid function registration"));
        }
        let encoding = match encoding_flags & 7 {
            2 => FunctionEncoding::One(Encoding::Utf16Le),
            3 => FunctionEncoding::One(Encoding::Utf16Be),
            4 => FunctionEncoding::One(SQLITE_UTF16NATIVE),
            5 => FunctionEncoding::Any,
            _ => FunctionEncoding::One(Encoding::Utf8),
        };
        let name = Arc::from(copy_bytes(name)?);
        let statements = &mut *self.statements;
        self.functions.create_func(
            builtins(),
            FuncDef {
                name,
                arity: arity as i16,
                encoding: Encoding::Utf8,
                flags: encoding_flags,
                implementation,
                destructor,
            },
            encoding,
            self.active,
            self.prefer_builtin,
            || StatementExpiration::expire_all(statements.iter_mut(), false),
        )
    }
}

pub enum FunctionCallbacks {
    Scalar(FunctionStep),
    ScalarMut(core::sqliteint::MutableFunctionStep),
    Aggregate {
        step: FunctionStep,
        finalize: FunctionFinal,
    },
    AggregateMut {
        step: core::sqliteint::MutableFunctionStep,
        finalize: FunctionFinal,
    },
    Remove,
}

impl From<FunctionCallbacks> for FunctionImplementation {
    fn from(callbacks: FunctionCallbacks) -> Self {
        match callbacks {
            FunctionCallbacks::Scalar(step) => Self::Scalar(step),
            FunctionCallbacks::ScalarMut(step) => Self::scalar_mut(step),
            FunctionCallbacks::Aggregate { step, finalize } => Self::Aggregate {
                step,
                finalize,
                window: None,
            },
            FunctionCallbacks::AggregateMut { step, finalize } => {
                Self::aggregate_mut(step, finalize, None)
            }
            FunctionCallbacks::Remove => Self::Disabled,
        }
    }
}

fn create_function_api(
    db: &mut Connection,
    name: &[u8],
    arity: i32,
    encoding_flags: u32,
    implementation: FunctionImplementation,
    destructor: Option<FuncDestructor>,
) -> ResultCode {
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let result = (|| {
        let destructor = destructor
            .map(|destructor| {
                let allocation = global_heap().allocate(mem::size_of::<FuncDestructor>())?;
                Ok::<_, DbError>(Arc::new(FuncDestructor::new(move || {
                    drop(destructor);
                    drop(allocation);
                })))
            })
            .transpose()?;
        sqlite3_create_func(db, name, arity, encoding_flags, implementation, destructor)
    })();
    registration_exit(db, result)
}

pub fn sqlite3_create_function(
    db: &mut Connection,
    name: &[u8],
    arity: i32,
    encoding_flags: u32,
    callbacks: FunctionCallbacks,
) -> ResultCode {
    create_function_api(db, name, arity, encoding_flags, callbacks.into(), None)
}

pub fn sqlite3_create_function_v2(
    db: &mut Connection,
    name: &[u8],
    arity: i32,
    encoding_flags: u32,
    callbacks: FunctionCallbacks,
    destructor: Option<FuncDestructor>,
) -> ResultCode {
    create_function_api(
        db,
        name,
        arity,
        encoding_flags,
        callbacks.into(),
        destructor,
    )
}

pub fn sqlite3_create_window_function(
    db: &mut Connection,
    name: &[u8],
    arity: i32,
    encoding_flags: u32,
    callbacks: Option<(FunctionStep, FunctionFinal, Option<WindowCallbacks>)>,
    destructor: Option<FuncDestructor>,
) -> ResultCode {
    let implementation = callbacks.map_or(
        FunctionImplementation::Disabled,
        |(step, finalize, window)| FunctionImplementation::Aggregate {
            step,
            finalize,
            window,
        },
    );
    create_function_api(db, name, arity, encoding_flags, implementation, destructor)
}

pub fn sqlite3_create_function16(
    db: &mut Connection,
    name: &[u8],
    arity: i32,
    encoding_flags: u32,
    callbacks: FunctionCallbacks,
) -> ResultCode {
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let result = utf16_to_utf8(c_utf16(name), SQLITE_UTF16NATIVE).and_then(|name| {
        sqlite3_create_func(db, &name, arity, encoding_flags, callbacks.into(), None)
    });
    registration_exit(db, result)
}

fn sqlite3_invalid_function(context: &mut dyn FunctionContext, name: &[u8]) {
    let error = copy_bytes(name)
        .and_then(|mut name| {
            let suffix = b" in the requested context";
            name.try_reserve_exact(suffix.len())?;
            name.extend_from_slice(suffix);
            Ok(argument_error(
                ResultCode::ERROR,
                b"unable to use function ",
                &name,
            ))
        })
        .unwrap_or_else(|error| error);
    if error.code == ResultCode::NOMEM {
        context.set_error_nomem();
    } else {
        context.set_error(error);
    }
}

pub fn sqlite3_overload_function(db: &mut Connection, name: &[u8], arity: i32) -> ResultCode {
    let admission = db.admission.clone();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let result = db.function_registrations().overload(name, arity);
    registration_exit(db, result)
}

impl FunctionRegistrations<'_> {
    fn overload(&mut self, name: &[u8], arity: i32) -> DbResult<()> {
        let name = c_bytes(name);
        if arity < -2 {
            return Err(misuse("invalid overloaded function arity"));
        }
        // Wider positive arities can match variadic functions, but never fixed ones.
        let lookup_arity = i16::try_from(arity).unwrap_or(i16::MAX);
        if self
            .functions
            .find_function(
                builtins(),
                name,
                lookup_arity,
                Encoding::Utf8,
                self.prefer_builtin,
            )
            .callable()
            .is_some()
        {
            return Ok(());
        }
        let name_copy = copy_bytes(name)?;
        self.create(
            name,
            arity,
            1,
            FunctionImplementation::Scalar(Arc::new(move |context, _| {
                sqlite3_invalid_function(context, &name_copy)
            })),
            None,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use compiler::build::catalog::SchemaObjects;
    use core::sqliteint::{FKey, Index, IndexId, StatementId, Table, TableId, TriggerId};
    use std::process::Command;
    use std::sync::atomic::AtomicUsize;
    use std::sync::mpsc;
    use storage::btree::{transaction::BeginOptions, TransactionRequest};

    const IOERR_READ: ResultCode = ResultCode(ResultCode::IOERR.0 | (1 << 8));

    // Other engine tests initialize the same process-wide state.
    fn isolated(case: &str) -> bool {
        const WORKER: &str = "SQLITE_ENGINE_MAIN_TEST";
        let (_, module) = module_path!().split_once("::").unwrap();
        let test = format!("{module}::{case}");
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
            "{stdout}\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        false
    }

    #[test]
    fn live_pragma_case_sensitive_like_updates_builtin_plans_while_busy() {
        use core::sqliteint::StepOutcome;

        if !isolated("live_pragma_case_sensitive_like_updates_builtin_plans_while_busy") {
            return;
        }
        let open = || {
            let mut db = ConnectionRuntime::open(Some(b":memory:"))
                .connection
                .unwrap();
            db.exec(
                Some(b"CREATE TABLE t(s TEXT); CREATE INDEX t_bin ON t(s);
                       INSERT INTO t VALUES ('abc'), ('Abc')"),
                None,
            )
            .unwrap();
            db
        };
        let rows = |db: &mut ConnectionRuntime, sql: &[u8]| {
            let mut rows = Vec::new();
            db.exec(
                Some(sql),
                Some(&mut |_, _, row| {
                    rows.push(row.unwrap()[0].clone().unwrap());
                    false
                }),
            )
            .unwrap();
            rows
        };
        let mut db = open();
        let mut peer = open();
        let indexed: [&[u8]; 2] = [
            b"SELECT s FROM t INDEXED BY t_bin WHERE s LIKE 'a%' ORDER BY s",
            b"SELECT s FROM t INDEXED BY t_bin WHERE s LIKE 'a%' ESCAPE '!' ORDER BY s",
        ];
        assert_eq!(rows(&mut db, indexed[0]), [b"Abc", b"abc"]);

        let paused = db
            .prepare_v2(Some(b"SELECT 1 UNION ALL SELECT 2"), -1)
            .unwrap()
            .statement
            .unwrap();
        assert_eq!(db.step(paused).unwrap(), StepOutcome::Row);
        let setting = db
            .prepare_v2(Some(b"PRAGMA case_sensitive_like=ON"), -1)
            .unwrap()
            .statement
            .unwrap();

        for connection in [&mut db, &mut peer] {
            for query in indexed {
                assert_eq!(rows(connection, query), [b"abc"]);
            }
            assert_eq!(
                rows(connection, b"SELECT 'A' LIKE 'a' AND 'A%' LIKE 'a!%' ESCAPE '!'"),
                [b"1".as_slice()]
            );
        }
        db.with_statement(paused, |stmt, _| {
            assert!(!stmt.expired());
            Ok(())
        })
        .unwrap();
        assert_eq!(db.step(paused).unwrap(), StepOutcome::Row);
        assert_eq!(db.step(setting).unwrap(), StepOutcome::Done);
        db.finalize(paused).unwrap();
        db.finalize(setting).unwrap();
    }

    #[test]
    fn temp_database_uses_pending_page_size_on_first_use() {
        if !isolated("temp_database_uses_pending_page_size_on_first_use") {
            return;
        }
        let mut db = ConnectionRuntime::open(Some(b":memory:")).connection.unwrap();
        let page_size = |db: &mut ConnectionRuntime| {
            let mut rows = Vec::new();
            db.exec(
                Some(b"PRAGMA temp.page_size"),
                Some(&mut |_, _, row| {
                    rows.push(row.unwrap()[0].clone().unwrap());
                    false
                }),
            )
            .unwrap();
            rows
        };
        db.exec(
            Some(b"PRAGMA temp_store=MEMORY; PRAGMA page_size=8192; CREATE TEMP TABLE t(x)"),
            None,
        )
        .unwrap();
        assert_eq!(page_size(&mut db), [b"8192"]);

        db.exec(Some(b"PRAGMA page_size=2048; CREATE TEMP TABLE u(x)"), None)
            .unwrap();
        assert_eq!(page_size(&mut db), [b"8192"]);
    }

    #[test]
    fn live_pragma_temp_store_directory_publishes_only_valid_paths() {
        if !isolated("live_pragma_temp_store_directory_publishes_only_valid_paths") {
            return;
        }
        let mut db = ConnectionRuntime::open(Some(b":memory:")).connection.unwrap();
        let mut peer = ConnectionRuntime::open(Some(b":memory:")).connection.unwrap();
        let read = |db: &mut ConnectionRuntime| {
            let mut rows = Vec::new();
            db.exec(Some(b"PRAGMA temp_store_directory"), Some(&mut |_, _, row| {
                rows.push(row.unwrap()[0].clone().unwrap());
                false
            }))
            .unwrap();
            rows
        };
        assert!(read(&mut db).is_empty());
        db.exec(Some(b"PRAGMA temp_store_directory=''"), None).unwrap();
        db.exec(Some(b"PRAGMA temp_store=FILE; CREATE TEMP TABLE t(x); BEGIN"), None).unwrap();

        let dir = std::env::temp_dir();
        let missing = dir.join(format!("missing-sqlite-dir-{}", std::process::id()));
        let set = |path: &std::path::Path| {
            format!("PRAGMA temp_store_directory='{}'", path.to_string_lossy().replace('\'', "''"))
        };
        let error = db.exec(Some(set(&missing).as_bytes()), None).unwrap_err();
        assert_eq!(error.message_bytes(), b"not a writable directory");
        assert!(read(&mut peer).is_empty());

        let error = db.exec(Some(set(&dir).as_bytes()), None).unwrap_err();
        assert_eq!(error.message_bytes(), b"temporary storage cannot be changed from within a transaction");
        assert_eq!(read(&mut peer), [dir.as_os_str().as_encoded_bytes()]);
        assert_eq!(sqlite3_temp_directory().as_deref(), Some(dir.as_path()));

        db.exec(Some(b"COMMIT; PRAGMA temp_store_directory=''"), None).unwrap();
        assert!(read(&mut peer).is_empty());
        assert_eq!(
            db.exec(Some(b"SELECT * FROM temp.t"), None).unwrap_err().message_bytes(),
            b"no such table: temp.t"
        );
    }

    struct InitCache<F>(F);

    impl<F: Fn() -> DbResult<()> + Send + Sync> CacheBackendFactory for InitCache<F> {
        fn initialize(&self) -> DbResult<()> {
            (self.0)()
        }

        fn create(&self, _: usize, _: usize, _: bool) -> DbResult<Box<dyn pcache::CacheBackend>> {
            panic!("this backend is only used to test library initialization")
        }
    }

    #[derive(Default)]
    struct Lifecycle(Vec<&'static str>);

    impl SchemaObjects for Lifecycle {
        fn release_table(&mut self, _: TableId) -> DbResult<Option<Table>> {
            panic!("test connection has no catalog tables")
        }
        fn table_mut(&mut self, _: TableId) -> DbResult<&mut Table> {
            panic!("test connection has no catalog tables")
        }
        fn take_index(&mut self, _: IndexId) -> DbResult<Index> {
            panic!("test connection has no catalog indexes")
        }
        fn unlink_foreign_keys(&mut self, _: &mut Schema, _: TableId, _: &[FKey]) {
            panic!("test connection has no foreign keys")
        }
        fn clear_vtab(&mut self, _: TableId) {
            panic!("test connection has no connected virtual tables")
        }
        fn reset_views(&mut self, _: &mut Schema) {
            panic!("test connection has no views")
        }
    }

    impl SchemaCleanup for Lifecycle {
        fn release_trigger(&mut self, _: TriggerId) -> DbResult<()> {
            panic!("test connection has no triggers")
        }
    }

    impl ConnectionLifecycle for Lifecycle {
        fn disconnect_all_vtabs(
            &mut self,
            _: &[Db],
            _: &[Option<Btree>],
            _: &BtreeGuard<'_>,
            _: &mut Vec<StatementExpiration>,
        ) {
            self.0.push("disconnect");
        }

        fn rollback_vtabs(&mut self, _: &mut Vec<StatementExpiration>) {
            self.0.push("vtab rollback");
        }
        fn schema_reset_deferred(&self) -> bool {
            false
        }
        fn unlock_pending_vtabs(&mut self) {
            self.0.push("unlock");
        }
        fn connection_closed(&mut self, _: ConnectionId) {
            self.0.push("closed");
        }
        fn release_modules(&mut self) {
            self.0.push("modules");
        }
        fn close_extensions(&mut self) {
            self.0.push("extensions");
        }
    }

    fn open_for_test(flags: u32, host: &mut Lifecycle) -> OpenOutcome {
        open_database(None, flags, None, host, |_, _| sqlite3_test_ext_init())
    }

    fn test_connection(host: &mut Lifecycle) -> Connection {
        let result = open_for_test(6, host);
        assert_eq!(result.code, ResultCode::OK);
        result.connection.unwrap()
    }

    #[test]
    fn open_connection_file_control_uses_live_busy_handler() {
        use super::super::part_02::{sqlite3_file_control, FileControlRequest};
        use vfs::os::FileControl;

        let mut host = Lifecycle::default();
        let mut db = open_for_test(6 | OPEN_FULL_MUTEX, &mut host)
            .connection
            .unwrap();
        db.busy.count = -1;
        let mut version = u32::MAX;
        sqlite3_file_control(
            &mut db,
            Some(b"MAIN"),
            FileControlRequest::DataVersion(&mut version),
        )
        .unwrap();
        assert_ne!(version, u32::MAX);
        let error = sqlite3_file_control(
            &mut db,
            None,
            FileControlRequest::Vfs(FileControl::Custom {
                opcode: 999,
                argument: &mut (),
            }),
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode::NOTFOUND);
        assert_eq!(db.busy.count, -1);
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
    }

    #[test]
    fn backup_init_reports_source_error_when_both_database_names_are_unknown() {
        let (mut source_host, mut destination_host) = (Lifecycle::default(), Lifecycle::default());
        let mut source = test_connection(&mut source_host);
        let mut destination = test_connection(&mut destination_host);
        let error = ConnectionBackup::init(
            &mut destination,
            b"missing_destination",
            &mut source,
            b"missing_source",
        )
        .err()
        .expect("unknown backup endpoints must fail");

        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"unknown database missing_source");
        assert_eq!(sqlite3_errcode(Some(&destination)), ResultCode::ERROR);
        assert_eq!(
            sqlite3_errmsg(Some(&destination)),
            b"unknown database missing_source"
        );
        assert_eq!(sqlite3_errcode(Some(&source)), ResultCode::OK);
        assert_eq!(
            sqlite3_close(Some(&mut source), &mut source_host),
            ResultCode::OK
        );
        assert_eq!(
            sqlite3_close(Some(&mut destination), &mut destination_host),
            ResultCode::OK
        );
    }

    #[test]
    fn scalar_randomness_seeds_from_default_vfs_not_opened_vfs() {
        use core::sqliteint::FunctionResolution;
        use std::path::Path;
        use vfs::os::{Access, FullPath, VfsFile};
        use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

        if !isolated("scalar_randomness_seeds_from_default_vfs_not_opened_vfs") {
            return;
        }

        struct EntropyProbe {
            delegate: UnixVfs,
            seed: u8,
            requests: Mutex<Vec<usize>>,
        }

        impl Vfs for EntropyProbe {
            fn name(&self) -> &[u8] {
                self.delegate.name()
            }
            fn max_pathname(&self) -> usize {
                self.delegate.max_pathname()
            }
            fn open(
                &self,
                name: Option<&FileName>,
                flags: OpenFlags,
            ) -> DbResult<(Box<dyn VfsFile>, OpenFlags)> {
                self.delegate.open(name, flags)
            }
            fn access(&self, path: &Path, mode: Access) -> DbResult<bool> {
                self.delegate.access(path, mode)
            }
            fn full_pathname(&self, path: &Path, capacity: usize) -> DbResult<FullPath> {
                self.delegate.full_pathname(path, capacity)
            }
            fn randomness(&self, output: &mut [u8]) -> DbResult<usize> {
                self.requests.lock().unwrap().push(output.len());
                output.fill(self.seed);
                Ok(output.len())
            }
            fn sleep(&self, duration: Duration) -> Duration {
                self.delegate.sleep(duration)
            }
            fn current_time(&self) -> DbResult<f64> {
                self.delegate.current_time()
            }
        }

        let probe = |name, seed| {
            Arc::new(EntropyProbe {
                delegate: UnixVfs::new(name, LockingStyle::None),
                seed,
                requests: Mutex::default(),
            })
        };
        let default = probe(b"engine-random-default", 0x31);
        let named = probe(b"engine-random-named", 0x62);
        sqlite3_initialize().unwrap();
        os::vfs_register(default.clone(), true).unwrap();
        os::vfs_register(named.clone(), false).unwrap();

        let mut host = Lifecycle::default();
        let opened = open_database(
            Some(b":memory:"),
            6,
            Some(named.name()),
            &mut host,
            |_, _| sqlite3_test_ext_init(),
        );
        assert_eq!(opened.code, ResultCode::OK);
        let mut db = opened.connection.unwrap();
        assert_eq!(db.vfs.as_ref().unwrap().name(), named.name());
        default.requests.lock().unwrap().clear();
        named.requests.lock().unwrap().clear();

        let mut length = Mem::default();
        length.set_int64(8);
        let blob_args = [length.callback_value()];
        let registry = FunctionRegistry::default();
        for (name, args) in [
            (b"random".as_slice(), &[][..]),
            (b"randomblob".as_slice(), &blob_args[..]),
        ] {
            let FunctionResolution::Callable(function) =
                registry.find_function(builtins(), name, args.len() as i16, Encoding::Utf8, false)
            else {
                panic!("randomness scalar is not registered");
            };
            core::random::sqlite3_randomness(None, None).unwrap();
            Mem::default()
                .call_vdbe_scalar(
                    function,
                    args,
                    None,
                    Default::default(),
                    Some(&mut db),
                    None,
                )
                .unwrap();
            assert_eq!(mem::take(&mut *default.requests.lock().unwrap()), [44]);
            assert!(named.requests.lock().unwrap().is_empty());
        }
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
    }

    #[test]
    fn live_backup_resolves_names_copies_data_and_finishes_zombies() {
        use storage::backup::BackupStep;
        use storage::btree::BTREE_USER_VERSION;

        let (mut source_host, mut destination_host) = (Lifecycle::default(), Lifecycle::default());
        let mut source = test_connection(&mut source_host);
        let mut destination = test_connection(&mut destination_host);
        {
            let tree = source.trees[0].as_mut().unwrap();
            let guard = tree.enter(&source.locks).unwrap();
            transaction::begin_transaction(
                tree,
                &guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default(),
            )
            .unwrap();
            mutation::update_meta(tree, &guard, BTREE_USER_VERSION, 71).unwrap();
            transaction::commit(tree, &guard, transaction::CommitOptions::default()).unwrap();
        }

        let error = ConnectionBackup::init(&mut destination, b"missing", &mut source, b"main")
            .err()
            .expect("an unknown destination must fail");
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            sqlite3_errmsg(Some(&destination)),
            b"unknown database missing"
        );
        assert_eq!(source.extra_backup_pins, 0);
        assert_eq!(destination.extra_backup_pins, 0);

        let mut backup =
            Some(ConnectionBackup::init(&mut destination, b"TEMP", &mut source, b"MAIN").unwrap());
        destination.temp_schema.flags.insert(SchemaFlags::LOADED);
        assert_eq!(
            sqlite3_close(Some(&mut destination), &mut destination_host),
            ResultCode::BUSY
        );
        assert_eq!(
            sqlite3_close_v2(Some(&mut destination), &mut destination_host),
            ResultCode::OK
        );
        assert_eq!(
            sqlite3_close_v2(Some(&mut source), &mut source_host),
            ResultCode::OK
        );
        assert_eq!(source.state, OpenState::Zombie);
        assert_eq!(destination.state, OpenState::Zombie);

        let progress = backup.as_mut().unwrap();
        assert_eq!(
            progress
                .step(&mut destination, &mut source, 0, &mut destination_host)
                .unwrap(),
            BackupStep::More
        );
        assert!(progress.remaining() > 0);
        assert_eq!(
            progress
                .step(&mut destination, &mut source, -1, &mut destination_host)
                .unwrap(),
            BackupStep::Done
        );
        assert_eq!(progress.remaining(), 0);
        assert!(!destination.temp_schema.flags.contains(SchemaFlags::LOADED));
        {
            let tree = destination.trees[DbId::TEMP.index()].as_mut().unwrap();
            let guard = tree.enter(&destination.locks).unwrap();
            transaction::begin_transaction(
                tree,
                &guard,
                TransactionRequest::Read,
                None,
                BeginOptions::default(),
            )
            .unwrap();
            assert_eq!(mutation::get_meta(tree, &guard, BTREE_USER_VERSION).unwrap(), 71);
            transaction::commit(tree, &guard, transaction::CommitOptions::default()).unwrap();
        }
        ConnectionBackup::finish(
            &mut backup,
            &mut destination,
            &mut source,
            &mut destination_host,
            &mut source_host,
        )
        .unwrap();
        assert!(backup.is_none());
        assert_eq!(source.state, OpenState::Closed);
        assert_eq!(destination.state, OpenState::Closed);
    }

    #[test]
    fn finishing_busy_backup_publishes_destination_error_and_releases_both_pins() {
        let (mut source_host, mut destination_host) = (Lifecycle::default(), Lifecycle::default());
        let mut source = test_connection(&mut source_host);
        let mut destination = test_connection(&mut destination_host);
        {
            let tree = source.trees[0].as_mut().unwrap();
            let guard = tree.enter(&source.locks).unwrap();
            transaction::begin_transaction(
                tree,
                &guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default(),
            )
            .unwrap();
        }
        let mut handle =
            Some(ConnectionBackup::init(&mut destination, b"main", &mut source, b"main").unwrap());
        let error = handle
            .as_mut()
            .unwrap()
            .step(&mut destination, &mut source, -1, &mut destination_host)
            .unwrap_err();
        assert_eq!(error.code, ResultCode::BUSY);
        let error = ConnectionBackup::finish(
            &mut handle,
            &mut destination,
            &mut source,
            &mut destination_host,
            &mut source_host,
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode::BUSY);
        assert!(handle.is_none());
        assert_eq!(sqlite3_errcode(Some(&destination)), ResultCode::BUSY);
        assert_eq!(
            sqlite3_close(Some(&mut destination), &mut destination_host),
            ResultCode::OK
        );
        assert_eq!(
            sqlite3_close(Some(&mut source), &mut source_host),
            ResultCode::OK
        );
    }

    #[test]
    fn open_keeps_sick_handle_and_close_waits_for_last_statement_and_backup() {
        let mut host = Lifecycle::default();
        let invalid = open_for_test(5, &mut host);
        assert_eq!(invalid.code, ResultCode::MISUSE);
        let mut failed = invalid.connection.unwrap();
        assert_eq!(failed.view().open_state, OpenState::Sick);
        assert_eq!(
            sqlite3_errmsg(Some(&failed)),
            b"bad parameter or other API misuse"
        );
        assert_eq!(sqlite3_close(Some(&mut failed), &mut host), ResultCode::OK);
        host.0.clear();

        let mut db = test_connection(&mut host);
        let destructors = Arc::new(AtomicUsize::new(0));
        let count = destructors.clone();
        super::super::part_02::sqlite3_set_clientdata(
            &db.client_data,
            b"client",
            Some((
                Arc::new(()),
                Some(FuncDestructor::new(move || {
                    count.fetch_add(1, Relaxed);
                })),
            )),
        )
        .unwrap();
        db.statements.push(StatementExpiration::Current);
        db.extra_backup_pins = 1;
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::BUSY);
        assert_eq!(host.0, ["disconnect", "unlock", "vtab rollback"]);
        assert_eq!(db.view().open_state, OpenState::Open);
        assert_eq!(destructors.load(Relaxed), 0);

        assert_eq!(sqlite3_close_v2(Some(&mut db), &mut host), ResultCode::OK);
        assert_eq!(db.view().open_state, OpenState::Zombie);
        assert_eq!(destructors.load(Relaxed), 1);
        db.statements.clear();
        sqlite3_leave_mutex_and_close_zombie(&mut db, &mut host);
        assert_eq!(db.view().open_state, OpenState::Zombie);
        db.extra_backup_pins = 0;
        sqlite3_leave_mutex_and_close_zombie(&mut db, &mut host);
        assert_eq!(db.view().open_state, OpenState::Closed);
        assert!(host
            .0
            .ends_with(&["vtab rollback", "unlock", "closed", "modules", "extensions"]));
        assert!(db.trees[0].is_none());
    }

    #[test]
    fn out_of_memory_during_extension_init_closes_partial_connection() {
        let mut host = Lifecycle::default();
        let opened = open_database(None, 6, None, &mut host, |db, _| {
            assert!(db.trees[0].is_some());
            assert_eq!(db.view().open_state, OpenState::Open);
            Err(DbError::new(
                ResultCode::NOMEM,
                "extension allocation failed",
            ))
        });
        assert_eq!(opened.code, ResultCode::NOMEM);
        assert!(opened.connection.is_none());
        assert_eq!(
            host.0,
            [
                "disconnect",
                "unlock",
                "vtab rollback",
                "vtab rollback",
                "unlock",
                "closed",
                "modules",
                "extensions"
            ]
        );
    }

    #[test]
    fn builtin_extension_failure_uses_standard_error_even_with_busy_lookaside() {
        let mut host = Lifecycle::default();
        let mut retained = None;
        let opened = open_database(None, 6 | OPEN_EXRESCODE, None, &mut host, |db, _| {
            db.memory.configure_lookaside(64, 1)?;
            retained = Some(db.memory().memory().allocate(32)?);
            db.set_error(ResultCode::ERROR, Some(b"initializer set an error"));
            Err(DbError::new(
                ResultCode::CONSTRAINT_TRIGGER,
                "initializer failed",
            ))
        });
        assert_eq!(opened.code, ResultCode::CONSTRAINT_TRIGGER);
        let mut db = opened.connection.unwrap();
        assert_eq!(db.view().open_state, OpenState::Sick);
        assert_eq!(sqlite3_errmsg(Some(&db)), b"constraint failed");
        assert_eq!(db.memory().lookaside_status(false).0, 1);
        drop(retained);
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
    }

    #[test]
    fn automatic_extension_failure_keeps_code_and_prefixes_message() {
        if !isolated("automatic_extension_failure_keeps_code_and_prefixes_message") {
            return;
        }
        register_auto_extension(Arc::new(|_| {
            Err(DbError::from_bytes(
                IOERR_READ,
                b"cannot read \xff".as_slice(),
            ))
        }))
        .unwrap();
        let mut host = Lifecycle::default();
        let opened = open_for_test(6 | OPEN_EXRESCODE, &mut host);
        assert_eq!(opened.code, IOERR_READ);
        let mut db = opened.connection.unwrap();
        assert_eq!(db.view().open_state, OpenState::Sick);
        assert_eq!(
            sqlite3_errmsg(Some(&db)),
            b"automatic extension loading failed: cannot read \xff"
        );
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
        sqlite3_shutdown().unwrap();
    }

    #[test]
    fn automatic_extension_can_keep_live_lookaside_during_open() {
        if !isolated("automatic_extension_can_keep_live_lookaside_during_open") {
            return;
        }
        let retained = Arc::new(Mutex::new(None));
        let allocation = retained.clone();
        register_auto_extension(Arc::new(move |db| {
            sqlite3_db_config(
                db,
                DbConfig::Lookaside {
                    backing: None,
                    size: 64,
                    count: 1,
                },
            )?;
            *allocation.lock().unwrap() = Some(db.memory().memory().allocate(32)?);
            Ok(())
        }))
        .unwrap();
        let mut host = Lifecycle::default();
        let mut db = test_connection(&mut host);
        assert_eq!(db.view().open_state, OpenState::Open);
        assert_eq!(db.memory().lookaside_status(false).0, 1);
        drop(retained.lock().unwrap().take().unwrap());
        assert_eq!(db.memory().lookaside_status(false).0, 0);
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
        sqlite3_shutdown().unwrap();
    }

    #[test]
    fn zero_slot_page_cache_buffer_is_inactive_at_initialization() {
        if !isolated("zero_slot_page_cache_buffer_is_inactive_at_initialization") {
            return;
        }
        sqlite3_config(LibraryConfig::PageCacheBuffer {
            buffer: Some(Box::new([])),
            size: 0,
            count: 0,
        })
        .unwrap();
        sqlite3_initialize().unwrap();
        let mut host = Lifecycle::default();
        let mut db = test_connection(&mut host);
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
        sqlite3_shutdown().unwrap();
    }

    #[test]
    fn open16_returns_extended_initialization_error_without_a_connection() {
        if !isolated("open16_returns_extended_initialization_error_without_a_connection") {
            return;
        }
        sqlite3_config(LibraryConfig::PageCache(Some(Arc::new(InitCache(|| {
            Err(DbError::new(IOERR_READ, "cache initialization failed"))
        })))))
        .unwrap();
        let mut host = Lifecycle::default();
        let opened = open_database16(None, &mut host, |_, _| {
            panic!("extension initialization must not run")
        });
        assert_eq!(opened.code, IOERR_READ);
        assert!(opened.connection.is_none());
        sqlite3_shutdown().unwrap();

        sqlite3_config(LibraryConfig::PageCache(None)).unwrap();
        let filename: Vec<_> = b":memory:"
            .iter()
            .flat_map(|&byte| u16::from(byte).to_ne_bytes())
            .collect();
        let opened = open_database16(Some(&filename), &mut host, |db, _| {
            db.set_extended_results(true);
            Err(DbError::new(IOERR_READ, "extension initialization failed"))
        });
        assert_eq!(opened.code, ResultCode::IOERR);
        let mut db = opened.connection.unwrap();
        assert_eq!(sqlite3_extended_errcode(Some(&db)), IOERR_READ);
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
        sqlite3_shutdown().unwrap();
    }

    #[test]
    fn initialization_allows_owner_reentry_and_waits_for_other_threads() {
        if !isolated("initialization_allows_owner_reentry_and_waits_for_other_threads") {
            return;
        }
        const DEADLINE: Duration = Duration::from_secs(5);
        let (entered, reentry) = mpsc::channel();
        let (resume, paused) = mpsc::channel();
        let paused = Mutex::new(paused);
        let calls = Arc::new(AtomicUsize::new(0));
        let counter = calls.clone();
        sqlite3_config(LibraryConfig::PageCache(Some(Arc::new(InitCache(
            move || {
                assert_eq!(counter.fetch_add(1, Relaxed), 0);
                entered.send(sqlite3_initialize()).unwrap();
                paused.lock().unwrap().recv_timeout(DEADLINE).unwrap();
                Ok(())
            },
        )))))
        .unwrap();

        let owner = thread::spawn(sqlite3_initialize);
        reentry.recv_timeout(DEADLINE).unwrap().unwrap();

        let (started, waiter_started) = mpsc::channel();
        let (finished, waiter_finished) = mpsc::channel();
        let waiter = thread::spawn(move || {
            started.send(()).unwrap();
            finished.send(sqlite3_initialize()).unwrap();
        });
        waiter_started.recv_timeout(DEADLINE).unwrap();
        assert_eq!(
            waiter_finished.recv_timeout(Duration::from_millis(100)),
            Err(mpsc::RecvTimeoutError::Timeout)
        );
        resume.send(()).unwrap();
        waiter_finished.recv_timeout(DEADLINE).unwrap().unwrap();
        owner.join().unwrap().unwrap();
        waiter.join().unwrap();
        assert_eq!(calls.load(Relaxed), 1);
        sqlite3_shutdown().unwrap();
    }

    #[test]
    fn initialized_config_allows_header_query_but_not_threading_changes() {
        sqlite3_initialize().unwrap();
        let mut header = -1;
        sqlite3_config(LibraryConfig::PageCacheHeaderSize(&mut header)).unwrap();
        #[cfg(target_pointer_width = "64")]
        assert_eq!(header, 272);
        #[cfg(target_pointer_width = "32")]
        assert_eq!(header, 168);
        assert_eq!(
            sqlite3_config(LibraryConfig::MultiThread).unwrap_err().code,
            ResultCode::MISUSE
        );
    }

    #[test]
    fn uri_preserves_binary_options_and_applies_access_modes_in_order() {
        let mut flags = 6 | OPEN_URI;
        let (_, name) = sqlite3_parse_uri(None,
            b"file://localhost/a%FF%2fb?empty&%00ignored=1&x=a%00discard&x=b&cache=shared&mode=ro#lost",
            &mut flags).unwrap();
        assert_eq!(name.path.as_ref(), b"/a\xff/b");
        assert_eq!(name.parameters.len(), 5);
        assert_eq!(uri_parameter(&name, b"empty"), Some(b"".as_slice()));
        assert_eq!(uri_parameter(&name, b"x"), Some(b"a".as_slice()));
        assert_eq!(flags & OPEN_ACCESS, 1);
        assert_ne!(flags & OPEN_SHARED_CACHE, 0);

        let mut flags = 6 | OPEN_URI;
        let err = sqlite3_parse_uri(None, b"file:x?mode=ro&mode=rw", &mut flags)
            .err()
            .unwrap();
        assert_eq!(err.code, ResultCode::PERM);
        assert_eq!(flags & OPEN_ACCESS, 1);
        let err = sqlite3_parse_uri(None, b"file://LOCALHOST/x", &mut flags)
            .err()
            .unwrap();
        assert_eq!(err.message_bytes(), b"invalid uri authority: LOCALHOST");
        let err = sqlite3_parse_uri(None, b"file:x?vfs=missing-AAMF-vfs", &mut flags)
            .err()
            .unwrap();
        assert_eq!(err.message_bytes(), b"no such vfs: missing-AAMF-vfs");

        let (_, plain) = sqlite3_parse_uri(None, b"a?mode=ro#fragment", &mut flags).unwrap();
        assert_eq!(flags & OPEN_URI, 0);
        assert_eq!(plain.path.as_ref(), b"a?mode=ro#fragment");
    }

    #[test]
    fn function_any_replacement_expires_only_when_allowed_and_destroys_once() {
        let mut host = Lifecycle::default();
        let mut db = test_connection(&mut host);
        let destroyed = Arc::new(AtomicUsize::new(0));
        let counter = destroyed.clone();
        let scalar = || FunctionCallbacks::Scalar(Arc::new(|_, _| {}));
        assert_eq!(
            sqlite3_create_function_v2(
                &mut db,
                b"CUSTOM",
                2,
                5,
                scalar(),
                Some(FuncDestructor::new(move || {
                    counter.fetch_add(1, Relaxed);
                }))
            ),
            ResultCode::OK
        );
        assert_eq!(
            db.functions
                .application_functions()
                .filter(|def| def.name.as_ref() == b"custom")
                .count(),
            3
        );
        db.active_statements = 1;
        db.statements.push(StatementExpiration::Current);
        let counter = destroyed.clone();
        assert_eq!(
            sqlite3_create_function_v2(
                &mut db,
                b"custom",
                2,
                1,
                scalar(),
                Some(FuncDestructor::new(move || {
                    counter.fetch_add(1, Relaxed);
                }))
            ),
            ResultCode::BUSY
        );
        assert_eq!(destroyed.load(Relaxed), 1);
        assert_eq!(db.statements[0], StatementExpiration::Current);
        assert!(sqlite3_errmsg(Some(&db)).ends_with(b"due to active statements"));

        db.active_statements = 0;
        assert_eq!(
            sqlite3_create_function(&mut db, b"custom", 2, 1, FunctionCallbacks::Remove),
            ResultCode::OK
        );
        assert_eq!(db.statements[0], StatementExpiration::Immediate);
        assert_eq!(destroyed.load(Relaxed), 1);
        assert_eq!(
            sqlite3_create_function(&mut db, b"custom", 2, 5, FunctionCallbacks::Remove),
            ResultCode::OK
        );
        assert_eq!(destroyed.load(Relaxed), 2);
        assert_eq!(
            sqlite3_create_function(&mut db, &[b'x'; 256], 2, 1, scalar()),
            ResultCode::MISUSE
        );
        db.statements.clear();
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
    }

    #[test]
    fn preferred_builtin_controls_registration_and_overload_lookup() {
        let mut host = Lifecycle::default();
        let mut db = test_connection(&mut host);
        let scalar = || FunctionCallbacks::Scalar(Arc::new(|_, _| {}));
        assert_eq!(
            sqlite3_create_function(&mut db, b"abs", -1, 1, scalar()),
            ResultCode::OK
        );
        db.db_flags.insert(DbFlags::PREFER_BUILTIN);
        db.active_statements = 1;
        assert_eq!(
            sqlite3_create_function(&mut db, b"abs", 1, 1, scalar()),
            ResultCode::BUSY
        );

        db.active_statements = 0;
        assert_eq!(
            sqlite3_create_function(&mut db, b"abs", 1, 1, FunctionCallbacks::Remove),
            ResultCode::OK
        );
        db.active_statements = 1;
        assert_eq!(
            sqlite3_overload_function(&mut db, b"abs", 1),
            ResultCode::OK
        );
        db.active_statements = 0;
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
    }

    #[test]
    fn overload_resolves_wide_arities_only_against_variadic_functions() {
        let mut host = Lifecycle::default();
        let mut db = test_connection(&mut host);
        let scalar = || FunctionCallbacks::Scalar(Arc::new(|_, _| {}));
        assert_eq!(
            sqlite3_create_function(&mut db, b"variadic", -1, 1, scalar()),
            ResultCode::OK
        );
        assert_eq!(
            sqlite3_create_function(&mut db, b"fixed", 0, 1, scalar()),
            ResultCode::OK
        );
        for arity in [i32::from(i16::MAX) + 1, i32::MAX] {
            assert_eq!(
                sqlite3_overload_function(&mut db, b"variadic", arity),
                ResultCode::OK
            );
            assert_eq!(
                sqlite3_overload_function(&mut db, b"fixed", arity),
                ResultCode::MISUSE
            );
        }
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
    }

    #[test]
    fn v2_profile_dispatches_legacy_callback_first() {
        let mut host = Lifecycle::default();
        let mut db = test_connection(&mut host);
        let events = Arc::new(Mutex::new(Vec::new()));
        let legacy = events.clone();
        sqlite3_profile(
            &mut db,
            Some(Arc::new(move |sql, elapsed| {
                assert_eq!(sql, b"SELECT 1");
                assert_eq!(elapsed, 1_000_000);
                legacy.lock().unwrap().push("legacy");
            })),
        );
        let emit = |db: &Connection| {
            db.emit_trace(
                TraceEvent::Profile {
                    id: StatementId(7),
                    elapsed_ns: 1_000_000,
                },
                Some(b"SELECT 1"),
            )
        };
        emit(&db);
        let v2 = events.clone();
        sqlite3_trace_v2(
            &mut db,
            u32::from(TRACE_PROFILE),
            Some(Arc::new(move |event| {
                assert!(matches!(
                    event,
                    TraceEvent::Profile {
                        id: StatementId(7),
                        elapsed_ns: 1_000_000
                    }
                ));
                v2.lock().unwrap().push("v2");
            })),
        );
        emit(&db);
        sqlite3_trace_v2(&mut db, 0, None);
        emit(&db);
        assert_eq!(*events.lock().unwrap(), ["legacy", "legacy", "v2"]);
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
    }

    #[test]
    fn collation_edge_cases_and_rejected_destructor() {
        let mut host = Lifecycle::default();
        let mut db = test_connection(&mut host);
        assert_eq!(sqlite3_binary_compare(b"A\0z", b"A\0a"), Ordering::Greater);
        assert_eq!(nocase_collating_func(b"A\0z", b"a\0a"), Ordering::Equal);
        assert_eq!(
            nocase_collating_func(b"\xc3\x80", b"\xc3\xa0"),
            Ordering::Less
        );
        assert_eq!(rtrim_coll_func(b"x ", b"x"), Ordering::Equal);
        assert_eq!(rtrim_coll_func(b"x\t", b"x"), Ordering::Greater);
        let destroyed = Arc::new(AtomicUsize::new(0));
        let counter = destroyed.clone();
        db.active_statements = 1;
        assert_eq!(
            sqlite3_create_collation_v2(
                &mut db,
                b"binary",
                1,
                Some(Box::new(sqlite3_binary_compare)),
                Some(Box::new(move || {
                    counter.fetch_add(1, Relaxed);
                })),
            ),
            ResultCode::BUSY
        );
        assert_eq!(destroyed.load(Relaxed), 0);
        db.active_statements = 0;
        let counter = destroyed.clone();
        assert_eq!(
            sqlite3_create_collation_v2(
                &mut db,
                b"new",
                8,
                Some(Box::new(sqlite3_binary_compare)),
                Some(Box::new(move || {
                    counter.fetch_add(1, Relaxed);
                })),
            ),
            ResultCode::OK
        );
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
        assert_eq!(destroyed.load(Relaxed), 1);
    }

    #[test]
    fn checkpoint_reports_locked_and_clears_only_idle_interrupts() {
        let mut host = Lifecycle::default();
        let mut db = test_connection(&mut host);
        let (mut log, mut done) = (100, 100);
        sqlite3_interrupt(&db.interrupt);
        assert_eq!(
            sqlite3_wal_checkpoint_v2(&mut db, None, -2, Some(&mut log), Some(&mut done)),
            ResultCode::MISUSE
        );
        assert_eq!((log, done), (-1, -1));
        assert!(sqlite3_is_interrupted(&db.interrupt));
        assert_eq!(
            sqlite3_wal_checkpoint(&mut db, Some(b"absent")),
            ResultCode::ERROR
        );
        assert_eq!(sqlite3_errmsg(Some(&db)), b"unknown database: absent");
        assert!(!sqlite3_is_interrupted(&db.interrupt));
        {
            let tree = db.trees[0].as_mut().unwrap();
            let guard = tree.enter(&db.locks).unwrap();
            transaction::begin_transaction(
                tree,
                &guard,
                TransactionRequest::Read,
                None,
                BeginOptions::default(),
            )
            .unwrap();
        }
        assert_eq!(sqlite3_txn_state(&db, Some(b"MAIN")), 1);
        assert_eq!(
            sqlite3_wal_checkpoint(&mut db, Some(b"main")),
            ResultCode::LOCKED
        );
        sqlite3_rollback_all(&mut db, ResultCode::OK, &mut host);
        assert_eq!(sqlite3_txn_state(&db, None), 0);
        assert_eq!(sqlite3_wal_checkpoint(&mut db, None), ResultCode::OK);
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
    }

    #[test]
    fn limits_flags_and_extended_error_codes_preserve_boundary_behavior() {
        let mut host = Lifecycle::default();
        let mut db = test_connection(&mut host);
        assert_eq!(sqlite3_limit(&mut db, -1, 200), -1);
        assert_eq!(sqlite3_limit(&mut db, 0, 0), HARD_LIMITS[0]);
        assert_eq!(sqlite3_limit(&mut db, 0, -1), SQLITE_MIN_LENGTH);
        assert_eq!(sqlite3_limit(&mut db, 6, i32::MAX), HARD_LIMITS[6]);
        assert_eq!(sqlite3_limit(&mut db, 6, -1), HARD_LIMITS[6]);
        db.statements.push(StatementExpiration::Current);
        let mut on = -1;
        sqlite3_db_config(
            &mut db,
            DbConfig::Flag {
                op: 1011,
                on: -1,
                result: Some(&mut on),
            },
        )
        .unwrap();
        assert_eq!(on, 0);
        assert_eq!(db.statements[0], StatementExpiration::Current);
        sqlite3_db_config(
            &mut db,
            DbConfig::Flag {
                op: 1011,
                on: 3,
                result: Some(&mut on),
            },
        )
        .unwrap();
        assert_eq!(on, 1);
        assert!(db.flags.contains(ConnectionFlags::NO_SCHEMA_ERROR));
        assert_eq!(db.statements[0], StatementExpiration::Immediate);
        assert_eq!(
            sqlite3_set_errmsg(
                &mut db,
                ResultCode::CONSTRAINT_TRIGGER,
                Some("bad \u{1f642}".as_bytes())
            ),
            ResultCode::OK
        );
        assert_eq!(sqlite3_errcode(Some(&db)), ResultCode::CONSTRAINT);
        assert_eq!(
            sqlite3_extended_errcode(Some(&db)),
            ResultCode::CONSTRAINT_TRIGGER
        );
        db.set_extended_results(true);
        assert_eq!(sqlite3_errcode(Some(&db)), ResultCode::CONSTRAINT_TRIGGER);
        assert_eq!(
            sqlite3_errmsg16(Some(&mut db)).unwrap().as_ref(),
            &[98, 97, 100, 32, 0xd83d, 0xde42, 0]
        );
        db.statements.clear();
        assert_eq!(sqlite3_close(Some(&mut db), &mut host), ResultCode::OK);
    }

    #[test]
    fn busy_schedule_truncates_final_sleep_and_refusal_is_sticky() {
        assert_eq!(default_busy_delay(6, 2), Some(Duration::from_millis(3)));
        assert_eq!(default_busy_delay(6, 3), None);
        assert_eq!(default_busy_delay(350, 12), Some(Duration::from_millis(22)));
        assert_eq!(default_busy_delay(i32::MAX, i32::MAX), None);
        let count = Arc::new(AtomicUsize::new(0));
        let called = count.clone();
        let mut handler = BusyHandler::new(Some(Box::new(move |attempt| {
            called.fetch_add(1, Relaxed);
            attempt == 0
        })));
        assert!(sqlite3_invoke_busy_handler(&mut handler));
        assert!(!sqlite3_invoke_busy_handler(&mut handler));
        assert!(!sqlite3_invoke_busy_handler(&mut handler));
        assert_eq!(count.load(Relaxed), 2);
        handler.reset();
        assert!(sqlite3_invoke_busy_handler(&mut handler));
    }
}
