//! Extension policy and library lifetime. The C-ABI adapter owns the
//! sqlite3_api_routines thunk (including null slots for disabled APIs) and
//! converts foreign entry points into the same typed initializer as native ones.

#![forbid(unsafe_code)]
#![deny(dead_code)]

use crate::legacy::{c_string, copy_bytes, join_sql, out_of_memory};
use crate::main::part_01::{
    cancel_auto_extension, reset_auto_extensions, sqlite3_db_mutex, sqlite3_errstr,
    sqlite3_initialize, Connection,
};
use core::malloc::{global_heap, Allocation, ConnectionMemory};
use core::mutex::MutexHandle;
use core::random::{sqlite3_randomness, EntropySource};
use core::sqliteint::{ConnectionFlags, ConnectionId, DbError, DbResult, OpenState, ResultCode};
use core::util;
use core::vdbemem::FunctionHost;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use vfs::os::{self, ExtensionLibrary, Vfs, VfsEntropy, SQLITE_MAX_PATHLEN};

pub use crate::main::part_01::{register_auto_extension as sqlite3_auto_extension, AutoExtension};

const DEFAULT_ENTRY: &[u8] = b"sqlite3_extension_init";
const LIBRARY_SUFFIX: &[u8] = if cfg!(target_vendor = "apple") {
    b".dylib"
} else {
    b".so"
};
const ERROR_BUFFER_EXTRA: usize = 300;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtensionLifetime {
    Connection,
    /// The adapter maps SQLITE_OK_LOAD_PERMANENTLY to this outcome.
    Process,
}

/// One admitted connection and its library list. No borrow of either is
/// retained when an initializer calls back into the host.
pub trait ExtensionHost {
    fn connection(&mut self) -> &mut Connection;
    fn extension_libraries(&mut self) -> &mut ExtensionLibraries;
}

impl ExtensionHost for Connection {
    fn connection(&mut self) -> &mut Connection {
        self
    }

    fn extension_libraries(&mut self) -> &mut ExtensionLibraries {
        &mut self.extension_libraries
    }
}

impl FunctionHost for Connection {
    fn connection_error(&self) -> Option<DbError> {
        if self.memory().malloc_failed() {
            return Some(out_of_memory());
        }
        let code = self.error.code;
        if code == ResultCode::OK {
            return None;
        }
        let Some(message) = self.error.message() else {
            return Some(DbError::new(code, sqlite3_errstr(code)));
        };
        Some(copy_bytes(message).map_or_else(|error| error, |message| {
            DbError::from_bytes(code, message)
        }))
    }

    fn like_pattern_length_limit(&self) -> usize {
        const LIMIT_LIKE_PATTERN_LENGTH: usize = 8;
        self.limits[LIMIT_LIKE_PATTERN_LENGTH] as usize
    }

    fn random_bytes(&mut self, output: &mut [u8]) -> DbResult<()> {
        let vfs = os::vfs_find(None)?;
        let entropy = vfs.as_deref().map(VfsEntropy);
        sqlite3_randomness(
            entropy.as_ref().map(|source| source as &dyn EntropySource),
            Some(output),
        )
    }

    fn last_insert_rowid(&self) -> DbResult<i64> {
        Ok(self.last_rowid)
    }

    fn changes(&self) -> DbResult<i64> {
        Ok(self.changes.get())
    }

    fn total_changes(&self) -> DbResult<i64> {
        Ok(self.total_changes)
    }

    fn extension_loading_allowed(&self) -> bool {
        extension_loading_allowed_in_sql(self)
    }

    fn load_extension(&mut self, path: &[u8], entry: Option<&[u8]>) -> DbResult<()> {
        let admission = sqlite3_db_mutex(self).cloned();
        let _admission = admission.as_ref().map(MutexHandle::lock);
        if !self.extension_loading_allowed() {
            return Err(DbError::new(ResultCode::ERROR, "not authorized"));
        }
        load_extension(self, path, entry)
    }
}

type NativeInit = dyn FnOnce(&mut dyn ExtensionHost) -> DbResult<ExtensionLifetime> + Send;
type AdapterInit = dyn FnOnce(ConnectionId) -> DbResult<ExtensionLifetime> + Send;

enum Initializer {
    Native(Box<NativeInit>),
    Adapter(Box<AdapterInit>),
}

/// The typed payload of a VFS extension symbol. Foreign adapters capture the
/// ABI callback and its thunk here; no addresses cross into the engine.
pub struct ExtensionEntry(Initializer);

impl ExtensionEntry {
    pub fn new(
        initialize: impl FnOnce(&mut dyn ExtensionHost) -> DbResult<ExtensionLifetime> + Send + 'static,
    ) -> Self {
        Self(Initializer::Native(Box::new(initialize)))
    }

    /// `connection` identifies the adapter's own handle, not a foreign address.
    pub fn new_adapter(
        initialize: impl FnOnce(ConnectionId) -> DbResult<ExtensionLifetime> + Send + 'static,
    ) -> Self {
        Self(Initializer::Adapter(Box::new(initialize)))
    }
}

type Library = Box<dyn ExtensionLibrary>;

struct LoadingLibrary {
    library: Option<Library>,
    initialized: bool,
}

impl Drop for LoadingLibrary {
    fn drop(&mut self) {
        if let Some(library) = self.library.take() {
            if self.initialized {
                // Discarding a completion cannot unload installed callbacks.
                std::mem::forget(library);
            } else {
                os::os_dl_close(library);
            }
        }
    }
}

/// A library and its initializer, with no borrow of the connection or VM.
#[must_use]
pub struct PendingExtension {
    connection: ConnectionId,
    library: LoadingLibrary,
    initialize: Box<AdapterInit>,
}

#[must_use]
pub struct ExtensionCompletion {
    connection: ConnectionId,
    library: LoadingLibrary,
    result: DbResult<ExtensionLifetime>,
}

impl PendingExtension {
    /// Invoke foreign code only after dropping any exclusive runtime guard.
    pub fn initialize(mut self) -> ExtensionCompletion {
        self.library.initialized = true;
        let result = (self.initialize)(self.connection);
        self.library.initialized = result.is_ok();
        ExtensionCompletion {
            connection: self.connection,
            library: self.library,
            result,
        }
    }
}

pub(crate) fn begin_adapter_load(
    db: &mut Connection,
    file: &[u8],
    entry: Option<&[u8]>,
) -> DbResult<PendingExtension> {
    let result = (|| {
        check_adapter_connection(db)?;
        let (library, initialize) = open_enabled_library(db, file, entry)?;
        let library = LoadingLibrary {
            library: Some(library),
            initialized: false,
        };
        let Initializer::Adapter(initialize) = initialize.0 else {
            return Err(DbError::new(
                ResultCode::ERROR,
                "extension is not an adapter entry",
            ));
        };
        Ok(PendingExtension {
            connection: db.view().id,
            library,
            initialize,
        })
    })();
    if result.is_err() {
        load_api_exit(db, result)
    } else {
        result
    }
}

pub(crate) fn complete_adapter_load(
    db: &mut Connection,
    mut completed: ExtensionCompletion,
) -> DbResult<()> {
    let result = (|| {
        check_adapter_connection(db)?;
        if db.view().id != completed.connection {
            return Err(adapter_misuse(
                "extension completion belongs to another connection",
            ));
        }
        let library = completed
            .library
            .library
            .take()
            .expect("completion owns a library");
        let memory = db.memory().memory();
        finish_library(library, completed.result, |library| {
            db.extension_libraries.remember(&memory, library)
        })
    })();
    load_api_exit(db, result)
}

fn check_adapter_connection(db: &Connection) -> DbResult<()> {
    if db.view().open_state == OpenState::Open {
        Ok(())
    } else {
        Err(adapter_misuse("extension load requires an open connection"))
    }
}

fn adapter_misuse(message: &'static str) -> DbError {
    let error = DbError::new(ResultCode::MISUSE, message);
    crate::main::part_01::report(&error);
    error
}

#[derive(Default)]
pub struct ExtensionLibraries {
    handles: Vec<Library>,
    // Account for the handle array in the connection allocator, including
    // lookaside and SQLite allocation faults.
    allocation: Option<Allocation>,
}

impl ExtensionLibraries {
    fn remember(&mut self, memory: &ConnectionMemory, library: Library) -> DbResult<()> {
        let allocation = self.reserve_handle(memory);
        match allocation {
            Ok(allocation) => {
                self.handles.push(library);
                self.allocation = Some(allocation);
                Ok(())
            }
            Err(error) => {
                // Initialization already ran and may have registered callbacks.
                // As in SQLite, do not unload their code on this failure path.
                std::mem::forget(library);
                Err(error)
            }
        }
    }

    fn reserve_handle(&mut self, memory: &ConnectionMemory) -> DbResult<Allocation> {
        let bytes = self
            .handles
            .len()
            .checked_add(1)
            .and_then(|count| count.checked_mul(size_of::<usize>()))
            .ok_or_else(out_of_memory);
        let allocation = memory.allocate(bytes.inspect_err(|_| {
            memory.oom_fault();
        })?)?;
        self.handles.try_reserve_exact(1).inspect_err(|_| {
            memory.oom_fault();
        })?;
        Ok(allocation)
    }
}

impl Drop for ExtensionLibraries {
    fn drop(&mut self) {
        sqlite3_close_extensions(self);
    }
}

/// Run at final connection teardown, after destroying extension callbacks
/// and registrations, not when close_v2 first marks a handle as a zombie.
pub fn sqlite3_close_extensions(extensions: &mut ExtensionLibraries) {
    for library in std::mem::take(&mut extensions.handles) {
        os::os_dl_close(library);
    }
    extensions.allocation = None;
}

pub fn sqlite3_enable_load_extension(db: &mut Connection, enabled: bool) -> ResultCode {
    let admission = sqlite3_db_mutex(db).cloned();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let flags = ConnectionFlags::LOAD_EXTENSION.union(ConnectionFlags::LOAD_EXTENSION_FUNC);
    if enabled {
        db.flags.insert(flags);
    } else {
        db.flags.remove(flags);
    }
    ResultCode::OK
}

pub fn extension_loading_allowed_in_sql(db: &Connection) -> bool {
    db.flags.contains(ConnectionFlags::LOAD_EXTENSION_FUNC)
}

/// The public load operation checks the C-API authorization bit. The SQL
/// function additionally checks its separate authorization bit before calling.
pub fn sqlite3_load_extension(
    host: &mut dyn ExtensionHost,
    file: &[u8],
    entry: Option<&[u8]>,
) -> DbResult<()> {
    let admission = sqlite3_db_mutex(host.connection()).cloned();
    let _admission = admission.as_ref().map(MutexHandle::lock);
    let result = load_extension(host, file, entry);
    load_api_exit(host.connection(), result)
}

fn load_api_exit<T>(db: &mut Connection, result: DbResult<T>) -> DbResult<T> {
    let input = result
        .as_ref()
        .err()
        .map_or(ResultCode::OK, |error| error.code);
    let oom = db.memory().malloc_failed() || input == ResultCode::IOERR_NOMEM;
    let code = db.allocator().api_exit(input);
    if oom {
        util::error(&mut db.error, ResultCode::NOMEM, || 0);
    }
    match result {
        Err(mut error) => {
            error.code = code;
            Err(error)
        }
        Ok(_) if oom => Err(out_of_memory()),
        Ok(value) => Ok(value),
    }
}

fn load_extension(host: &mut dyn ExtensionHost, file: &[u8], entry: Option<&[u8]>) -> DbResult<()> {
    let db = host.connection();
    let (library, initialize) = open_enabled_library(db, file, entry)?;
    let memory = db.memory().memory();
    initialize_library(host, &memory, library, initialize)
}

fn open_enabled_library(
    db: &Connection,
    file: &[u8],
    entry: Option<&[u8]>,
) -> DbResult<(Library, ExtensionEntry)> {
    if !db.flags.contains(ConnectionFlags::LOAD_EXTENSION) {
        return Err(DbError::new(ResultCode::ERROR, "not authorized"));
    }
    open_library(db.vfs.as_deref(), c_string(file), entry.map(c_string))
}

fn initialize_library(
    host: &mut dyn ExtensionHost,
    memory: &ConnectionMemory,
    library: Library,
    initialize: ExtensionEntry,
) -> DbResult<()> {
    let Initializer::Native(initialize) = initialize.0 else {
        os::os_dl_close(library);
        return Err(DbError::new(
            ResultCode::ERROR,
            "adapter entry requires staged loading",
        ));
    };
    let result = initialize(host);
    finish_library(library, result, |library| {
        host.extension_libraries().remember(memory, library)
    })
}

fn finish_library(
    library: Library,
    result: DbResult<ExtensionLifetime>,
    remember: impl FnOnce(Library) -> DbResult<()>,
) -> DbResult<()> {
    match result {
        Ok(ExtensionLifetime::Connection) => remember(library),
        Ok(ExtensionLifetime::Process) => {
            std::mem::forget(library);
            Ok(())
        }
        Err(error) => {
            let message = join_sql(&[
                b"error during initialization: ",
                c_string(error.message_bytes()),
            ]);
            os::os_dl_close(library);
            Err(extension_error(message))
        }
    }
}

fn open_library(
    vfs: Option<&dyn Vfs>,
    file: &[u8],
    entry: Option<&[u8]>,
) -> DbResult<(Library, ExtensionEntry)> {
    let Some(vfs) = vfs.filter(|_| !file.is_empty() && file.len() <= SQLITE_MAX_PATHLEN) else {
        return Err(loader_error(file, None, None));
    };
    let library = match os::os_dl_open(vfs, byte_path(file)) {
        Ok(library) => library,
        Err(error) => {
            let length = file.len() + LIBRARY_SUFFIX.len();
            let mut allocation = global_heap().allocate(length + 1)?;
            let bytes = allocation.as_mut();
            bytes[..file.len()].copy_from_slice(file);
            bytes[file.len()..length].copy_from_slice(LIBRARY_SUFFIX);
            if length > SQLITE_MAX_PATHLEN {
                return Err(loader_error(file, None, Some(&error)));
            }
            os::os_dl_open(vfs, byte_path(&bytes[..length]))
                .map_err(|error| loader_error(file, None, Some(&error)))?
        }
    };
    match find_entry(library.as_ref(), file, entry) {
        Ok(initialize) => Ok((library, initialize)),
        Err(error) => {
            os::os_dl_close(library);
            Err(error)
        }
    }
}

fn byte_path(bytes: &[u8]) -> &Path {
    Path::new(OsStr::from_bytes(bytes))
}

fn symbol(library: &dyn ExtensionLibrary, name: &[u8]) -> DbResult<ExtensionEntry> {
    os::os_dl_sym(library, name)?
        .downcast::<ExtensionEntry>()
        .map(|symbol| *symbol)
        .map_err(|_| {
            DbError::new(
                ResultCode::ERROR,
                "incompatible SQLite extension entry point",
            )
        })
}

fn find_entry(
    library: &dyn ExtensionLibrary,
    file: &[u8],
    entry: Option<&[u8]>,
) -> DbResult<ExtensionEntry> {
    if let Some(name) = entry {
        return symbol(library, name).map_err(|error| loader_error(file, Some(name), Some(&error)));
    }
    if let Ok(initialize) = symbol(library, DEFAULT_ENTRY) {
        return Ok(initialize);
    }
    let mut allocation = global_heap().allocate(file.len() + 30)?;
    let buffer = allocation.as_mut();
    let name = derived_entry(buffer, file, false);
    if let Ok(initialize) = symbol(library, name) {
        return Ok(initialize);
    }
    let name = derived_entry(buffer, file, true);
    symbol(library, name).map_err(|error| loader_error(file, Some(name), Some(&error)))
}

fn derived_entry<'a>(buffer: &'a mut [u8], file: &[u8], digits: bool) -> &'a [u8] {
    let base = file.rsplit(|&byte| byte == b'/').next().unwrap_or(file);
    let base = match base.get(..3) {
        Some(prefix) if prefix.eq_ignore_ascii_case(b"lib") => &base[3..],
        _ => base,
    };
    let mut end = 8;
    buffer[..end].copy_from_slice(b"sqlite3_");
    for byte in base.iter().copied().take_while(|&byte| byte != b'.') {
        if byte.is_ascii_alphabetic() || (digits && byte.is_ascii_digit()) {
            buffer[end] = byte.to_ascii_lowercase();
            end += 1;
        }
    }
    buffer[end..end + 5].copy_from_slice(b"_init");
    &buffer[..end + 5]
}

fn loader_error(file: &[u8], entry: Option<&[u8]>, detail: Option<&DbError>) -> DbError {
    let message = (|| {
        let length = file
            .len()
            .checked_add(entry.map_or(0, <[u8]>::len))
            .and_then(|length| length.checked_add(ERROR_BUFFER_EXTRA))
            .ok_or_else(out_of_memory)?;
        let mut allocation = global_heap().allocate(length)?;
        if let Some(detail) = detail.filter(|err| !err.message_bytes().is_empty()) {
            let buffer = &mut allocation.as_mut()[..length - 1];
            os::os_dl_error(Some(detail), buffer);
            copy_bytes(c_string(buffer))
        } else if let Some(entry) = entry {
            join_sql(&[
                b"no entry point [",
                entry,
                b"] in shared library [",
                file,
                b"]",
            ])
        } else {
            join_sql(&[
                b"unable to open shared library [",
                &file[..file.len().min(SQLITE_MAX_PATHLEN)],
                b"]",
            ])
        }
    })();
    extension_error(message)
}

fn extension_error(message: DbResult<Vec<u8>>) -> DbError {
    match message {
        Ok(message) => DbError::from_bytes(ResultCode::ERROR, message),
        // Failure to allocate the optional diagnostic does not change SQLITE_ERROR.
        Err(error) if error.code == ResultCode::NOMEM => DbError::new(ResultCode::ERROR, ""),
        Err(error) => error,
    }
}

// Keep one process-wide list. Connection open already invokes that list after
// built-ins, releasing its registry guard before each initializer.
pub fn sqlite3_cancel_auto_extension(extension: &AutoExtension) -> bool {
    sqlite3_initialize().is_ok() && cancel_auto_extension(extension)
}

pub fn sqlite3_reset_auto_extension() {
    if sqlite3_initialize().is_ok() {
        reset_auto_extensions();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::callback::SchemaCleanup;
    use crate::main::part_01::{
        sqlite3_autovacuum_pages, sqlite3_close, sqlite3_db_config, sqlite3_errcode, sqlite3_errmsg,
        sqlite3_open, ConnectionLifecycle, DbConfig, OpenHost,
    };
    use compiler::build::catalog::SchemaObjects;
    use core::global::SQLITE3_BUILTIN_FUNCTIONS;
    use core::malloc::{DbMemory, Heap};
    use core::sqliteint::{
        ConnectionId, Db, Encoding, FKey, FuncDef, FuncDestructor, FunctionEncoding,
        FunctionRegistry, FunctionResolution, Index, IndexId, Schema, Table, TableId, TriggerId,
        Value,
    };
    use core::vdbemem::{ByteLength, ByteSource, Mem};
    use fts3_fts4::fts3::part_02::Fts3ModuleRegistry;
    use fts3_fts4::fts3_tokenize_vtab::Fts3TokenizeModule;
    use fts3_fts4::fts3_tokenizer::{Fts3Registry, TokenizerModuleRef, TokenizerSqlHost};
    use fts3_fts4::fts3int::{Fts3AuxRegistry, Fts3SharedRegistry};
    use fts5::table::callbacks::{Fts5ApiHandle, Fts5InitHost};
    use fts5::vocab::{Fts5VocabModule, Fts5VocabRegistry};
    use std::any::Any;
    use std::borrow::Cow;
    use std::convert::Infallible;
    use std::fs::File;
    use std::sync::{Arc, Mutex};
    use storage::{btmutex::BtreeGuard, btree::Btree};
    use vfs::os::os_unix::{LockingStyle, UnixLocking, UnixPlatform, UnixVfs};
    use vm::vdbeaux::part_02::StatementExpiration;

    const SQLITE_DBCONFIG_ENABLE_LOAD_EXTENSION: i32 = 1005;

    #[derive(Default)]
    struct Probe {
        paths: Mutex<Vec<Vec<u8>>>,
        symbols: Mutex<Vec<Vec<u8>>>,
        closed: Mutex<Vec<usize>>,
        on_initialize: Option<fn(&mut dyn ExtensionHost)>,
        adapter: Option<fn(ConnectionId) -> DbResult<ExtensionLifetime>>,
    }

    #[derive(Clone)]
    struct TestLibrary {
        probe: Arc<Probe>,
        matching_symbol: &'static [u8],
        id: usize,
    }

    impl ExtensionLibrary for TestLibrary {
        fn symbol(&self, name: &[u8]) -> DbResult<Box<dyn Any + Send>> {
            self.probe.symbols.lock().unwrap().push(name.to_vec());
            if name == self.matching_symbol {
                if let Some(initialize) = self.probe.adapter {
                    return Ok(Box::new(ExtensionEntry::new_adapter(initialize)));
                }
                let on_initialize = self.probe.on_initialize;
                Ok(Box::new(ExtensionEntry::new(move |host| {
                    if let Some(initialize) = on_initialize {
                        initialize(host);
                    }
                    Ok(ExtensionLifetime::Connection)
                })))
            } else {
                Err(DbError::new(ResultCode::ERROR, ""))
            }
        }

        fn close(self: Box<Self>) {
            self.probe.closed.lock().unwrap().push(self.id);
        }
    }

    struct TestLoader {
        matching_path: Vec<u8>,
        library: TestLibrary,
    }

    impl UnixPlatform for TestLoader {
        fn database_locking(
            &self,
            _: &Path,
            _: &File,
            _: LockingStyle,
            _: bool,
        ) -> DbResult<Box<dyn UnixLocking>> {
            unreachable!("extension loader does not open databases")
        }

        fn open_extension(&self, path: &Path) -> DbResult<Library> {
            let bytes = path.as_os_str().as_bytes();
            self.library
                .probe
                .paths
                .lock()
                .unwrap()
                .push(bytes.to_vec());
            if bytes == self.matching_path {
                Ok(Box::new(self.library.clone()))
            } else {
                Err(DbError::from_bytes(
                    ResultCode::ERROR,
                    b"cannot open \xff".as_slice(),
                ))
            }
        }
    }

    fn vfs(matching_path: Vec<u8>, matching_symbol: &'static [u8]) -> (UnixVfs, Arc<Probe>) {
        vfs_with_probe(matching_path, matching_symbol, Probe::default())
    }

    #[test]
    fn sql_load_extension_uses_the_live_connection_and_closes_the_library() {
        let (vfs, probe) = vfs(b"adapter".to_vec(), DEFAULT_ENTRY);
        let mut runtime = crate::ConnectionRuntime::open(Some(b":memory:"))
            .connection
            .unwrap();
        runtime.connection_mut().vfs = Some(Arc::new(vfs));
        let sql = b"SELECT load_extension('adapter')";
        assert_eq!(
            runtime.exec(Some(sql), None).unwrap_err().message_bytes(),
            b"not authorized"
        );
        assert!(probe.paths.lock().unwrap().is_empty());

        assert_eq!(
            sqlite3_enable_load_extension(runtime.connection_mut(), true),
            ResultCode::OK
        );
        runtime.exec(Some(sql), None).unwrap();
        assert_eq!(*probe.symbols.lock().unwrap(), [DEFAULT_ENTRY.to_vec()]);
        assert!(probe.closed.lock().unwrap().is_empty());
        assert_eq!(runtime.close(), ResultCode::OK);
        assert_eq!(*probe.closed.lock().unwrap(), [1]);
    }

    #[test]
    fn staged_extension_reenters_before_completion_and_keeps_its_library_until_close() {
        use crate::ConnectionRuntime;
        use std::cell::RefCell;

        thread_local! {
            static RUNTIME: RefCell<Option<ConnectionRuntime>> = const { RefCell::new(None) };
        }

        let file = b"adapter";
        let (vfs, probe) = vfs_with_probe(
            file.to_vec(),
            DEFAULT_ENTRY,
            Probe {
                adapter: Some(|connection| {
                    RUNTIME.with_borrow_mut(|runtime| {
                        let runtime = runtime.as_mut().unwrap();
                        assert_eq!(runtime.connection().view().id, connection);
                        runtime.exec(Some(b"CREATE TABLE loaded(value)"), None)
                    })?;
                    Ok(ExtensionLifetime::Connection)
                }),
                ..Probe::default()
            },
        );
        let mut runtime = ConnectionRuntime::open(Some(b":memory:"))
            .connection
            .unwrap();
        runtime.connection_mut().vfs = Some(Arc::new(vfs));
        sqlite3_enable_load_extension(runtime.connection_mut(), true);
        let admission = sqlite3_db_mutex(runtime.connection()).cloned();
        let _admission = admission.as_ref().map(MutexHandle::lock);

        let pending = runtime.begin_extension_load(file, None).unwrap();
        RUNTIME.replace(Some(runtime));
        let complete = pending.initialize();
        let mut runtime = RUNTIME.take().unwrap();
        runtime.finish_extension_load(complete).unwrap();
        runtime
            .exec(Some(b"INSERT INTO loaded VALUES(1)"), None)
            .unwrap();
        assert!(probe.closed.lock().unwrap().is_empty());
        assert_eq!(runtime.close(), ResultCode::OK);
        assert_eq!(*probe.closed.lock().unwrap(), [1]);
    }

    #[test]
    fn staged_extension_reports_initialization_failure_and_closes_the_library() {
        use crate::ConnectionRuntime;

        let file = b"adapter";
        let (vfs, probe) = vfs_with_probe(
            file.to_vec(),
            DEFAULT_ENTRY,
            Probe {
                adapter: Some(|_| Err(DbError::new(ResultCode::ERROR, "adapter failure"))),
                ..Probe::default()
            },
        );
        let mut runtime = ConnectionRuntime::open(Some(b":memory:"))
            .connection
            .unwrap();
        runtime.connection_mut().vfs = Some(Arc::new(vfs));
        sqlite3_enable_load_extension(runtime.connection_mut(), true);
        let admission = sqlite3_db_mutex(runtime.connection()).cloned();
        let _admission = admission.as_ref().map(MutexHandle::lock);
        let completion = runtime
            .begin_extension_load(file, None)
            .unwrap()
            .initialize();
        let error = runtime.finish_extension_load(completion).unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"error during initialization: adapter failure"
        );
        assert_eq!(*probe.closed.lock().unwrap(), [1]);
    }

    fn vfs_with_probe(
        matching_path: Vec<u8>,
        matching_symbol: &'static [u8],
        probe: Probe,
    ) -> (UnixVfs, Arc<Probe>) {
        let probe = Arc::new(probe);
        let vfs = UnixVfs::default().with_platform(Arc::new(TestLoader {
            matching_path,
            library: TestLibrary {
                probe: probe.clone(),
                matching_symbol,
                id: 1,
            },
        }));
        (vfs, probe)
    }

    // Built-in extension registration is unrelated to these tests; no SQL
    // from those modules should run while opening the empty database.
    struct Registrations;

    impl Fts3Registry for Registrations {
        fn register_scalar(&mut self, _: FuncDef) -> DbResult<()> {
            Ok(())
        }
        fn register_tokenize_module(&mut self, _: Fts3TokenizeModule) -> DbResult<()> {
            Ok(())
        }
    }

    impl Fts3AuxRegistry for Registrations {
        fn register_aux_module(&mut self, _: Fts3SharedRegistry) -> DbResult<()> {
            Ok(())
        }
    }

    impl Fts3ModuleRegistry for Registrations {
        fn overload_function(&mut self, _: &[u8], _: i16) -> DbResult<()> {
            Ok(())
        }
        fn register_fts_module(&mut self, _: &[u8], _: Fts3SharedRegistry) -> DbResult<()> {
            Ok(())
        }
        fn unregister_module(&mut self, _: &[u8]) {}
        fn unregister_scalar(&mut self, _: &[u8], _: i16) {}
    }

    impl TokenizerSqlHost for Registrations {
        fn tokenizer_enabled(&self) -> bool {
            false
        }
        fn pointer_blob_size(&self) -> usize {
            size_of::<usize>()
        }
        fn decode_pointer_blob(&self, _: &[u8]) -> DbResult<Option<TokenizerModuleRef>> {
            unreachable!()
        }
        fn encode_pointer_blob(&self, _: Option<&TokenizerModuleRef>) -> DbResult<Vec<u8>> {
            unreachable!()
        }
    }

    impl Fts5VocabRegistry for Registrations {
        fn register_vocab(&mut self, _: Fts5VocabModule) -> DbResult<()> {
            Ok(())
        }
    }

    impl Fts5InitHost for Registrations {
        fn register_fts5_module(&mut self, _: i32, _: Fts5ApiHandle) -> DbResult<()> {
            Ok(())
        }
        fn overload_function(&mut self, _: &[u8], _: i16) -> DbResult<()> {
            Ok(())
        }
        fn register_scalar(&mut self, _: FuncDef) -> DbResult<()> {
            Ok(())
        }
    }

    impl rtree::Registry for Registrations {
        type Host = Self;

        fn register_scalar(
            &mut self,
            _: &[u8],
            _: i16,
            _: FunctionEncoding,
            _: rtree::RtreeScalar,
            _: Option<Arc<FuncDestructor>>,
        ) -> DbResult<()> {
            Ok(())
        }
        fn register_module(&mut self, _: &[u8], _: rtree::RtreeModule<Self>) -> DbResult<()> {
            Ok(())
        }
    }

    impl rtree::SqlHost for Registrations {
        type Statement = Infallible;
        type Blob = Infallible;

        fn token_length(&self, _: &[u8]) -> usize {
            unreachable!()
        }
        fn declare_rtree(&mut self, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }
        fn execute_batch(&mut self, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }
        fn prepare(&mut self, _: &[u8], _: rtree::Prepare) -> DbResult<Self::Statement> {
            unreachable!()
        }
        fn step(
            &mut self,
            stmt: &mut Self::Statement,
            _: &[rtree::SqlParam<'_>],
        ) -> DbResult<Option<Vec<Value>>> {
            match *stmt {}
        }
        fn reset(&mut self, stmt: &mut Self::Statement) -> DbResult<()> {
            match *stmt {}
        }
        fn finalize(&mut self, stmt: Self::Statement) -> DbResult<()> {
            match stmt {}
        }
        fn mask_statement_code(&self, _: ResultCode) -> ResultCode {
            unreachable!()
        }
        fn database_encoding(&self) -> Encoding {
            unreachable!()
        }
        fn column_count(&self, stmt: &Self::Statement) -> usize {
            match *stmt {}
        }
        fn column_name<'a>(
            &'a self,
            stmt: &'a Self::Statement,
            _: usize,
        ) -> DbResult<Option<&'a [u8]>> {
            match *stmt {}
        }
        fn last_insert_rowid(&self) -> i64 {
            unreachable!()
        }
        fn has_table(&mut self, _: &[u8], _: &[u8]) -> DbResult<bool> {
            unreachable!()
        }
        fn open_node_blob(&mut self, _: &[u8], _: &[u8], _: i64) -> DbResult<Self::Blob> {
            unreachable!()
        }
        fn reopen_node_blob(&mut self, blob: &mut Self::Blob, _: i64) -> DbResult<()> {
            match *blob {}
        }
        fn blob_len(&self, blob: &Self::Blob) -> usize {
            match *blob {}
        }
        fn read_blob(&mut self, blob: &mut Self::Blob, _: &mut [u8]) -> DbResult<()> {
            match *blob {}
        }
        fn close_blob(&mut self, blob: Self::Blob) {
            match blob {}
        }
    }

    struct OpenFixture;

    impl SchemaObjects for OpenFixture {
        fn release_table(&mut self, _: TableId) -> DbResult<Option<Table>> {
            unreachable!()
        }
        fn table_mut(&mut self, _: TableId) -> DbResult<&mut Table> {
            unreachable!()
        }
        fn take_index(&mut self, _: IndexId) -> DbResult<Index> {
            unreachable!()
        }
        fn unlink_foreign_keys(&mut self, _: &mut Schema, _: TableId, _: &[FKey]) {
            unreachable!()
        }
        fn clear_vtab(&mut self, _: TableId) {
            unreachable!()
        }
        fn reset_views(&mut self, _: &mut Schema) {
            unreachable!()
        }
    }

    impl SchemaCleanup for OpenFixture {
        fn release_trigger(&mut self, _: TriggerId) -> DbResult<()> {
            unreachable!()
        }
    }

    impl ConnectionLifecycle for OpenFixture {
        fn disconnect_all_vtabs(
            &mut self,
            _: &[Db],
            _: &[Option<Btree>],
            _: &BtreeGuard<'_>,
            _: &mut Vec<StatementExpiration>,
        ) {
        }
        fn rollback_vtabs(&mut self, _: &mut Vec<StatementExpiration>) {}
        fn schema_reset_deferred(&self) -> bool {
            false
        }
        fn unlock_pending_vtabs(&mut self) {}
        fn connection_closed(&mut self, _: ConnectionId) {}
        fn release_modules(&mut self) {}
        fn close_extensions(&mut self) {}
    }

    impl OpenHost for OpenFixture {
        type Extensions<'a> = Registrations;

        fn tokenizer_host(&mut self, _: &Connection) -> Arc<dyn TokenizerSqlHost> {
            Arc::new(Registrations)
        }
        fn extension_registrations(&mut self, _: &mut Connection) -> Self::Extensions<'_> {
            Registrations
        }
    }

    struct TestConnection {
        db: Connection,
        fixture: OpenFixture,
    }

    impl TestConnection {
        fn open(vfs: UnixVfs) -> Self {
            let mut fixture = OpenFixture;
            let outcome = sqlite3_open(Some(b":memory:"), &mut fixture);
            assert_eq!(outcome.code, ResultCode::OK);
            let mut db = outcome.connection.unwrap();
            db.vfs = Some(Arc::new(vfs));
            Self { db, fixture }
        }

        fn close(mut self) {
            assert_eq!(
                sqlite3_close(Some(&mut self.db), &mut self.fixture),
                ResultCode::OK
            );
        }
    }

    #[test]
    fn public_load_checks_authorization_before_opening_and_keeps_sql_permission_separate() {
        let file = b"libsample".as_slice();
        let (vfs, probe) = vfs(file.to_vec(), DEFAULT_ENTRY);
        let mut host = TestConnection::open(vfs);
        let denied = sqlite3_load_extension(&mut host.db, file, None).unwrap_err();
        assert_eq!(denied.code, ResultCode::ERROR);
        assert_eq!(denied.message_bytes(), b"not authorized");
        assert!(probe.paths.lock().unwrap().is_empty());
        assert!(!extension_loading_allowed_in_sql(&host.db));

        let set_c_api_permission = |db: &mut Connection, on| {
            let mut enabled = -1;
            sqlite3_db_config(
                db,
                DbConfig::Flag {
                    op: SQLITE_DBCONFIG_ENABLE_LOAD_EXTENSION,
                    on,
                    result: Some(&mut enabled),
                },
            )
            .unwrap();
            assert_eq!(enabled, on);
        };
        set_c_api_permission(&mut host.db, 1);
        assert!(!extension_loading_allowed_in_sql(&host.db));
        sqlite3_load_extension(&mut host.db, file, None).unwrap();
        let builtins = SQLITE3_BUILTIN_FUNCTIONS.get().unwrap();
        let registry = FunctionRegistry::default();
        let FunctionResolution::Callable(load) =
            registry.find_function(builtins, b"load_extension", 1, Encoding::Utf8, false)
        else {
            panic!("load_extension is not registered");
        };
        let mut path = Mem::default();
        path.set_text(
            Some(ByteSource::Transient(file)),
            ByteLength::Exact(file.len()),
        )
        .unwrap();
        let mut result = Mem::default();
        let denied = result
            .call_vdbe_scalar(
                load,
                &[path.callback_value()],
                None,
                Default::default(),
                Some(&mut host.db),
                None,
            )
            .unwrap_err();
        assert_eq!(denied.message_bytes(), b"not authorized");

        set_c_api_permission(&mut host.db, 0);
        assert_eq!(
            sqlite3_enable_load_extension(&mut host.db, true),
            ResultCode::OK
        );
        assert!(extension_loading_allowed_in_sql(&host.db));
        result
            .call_vdbe_scalar(
                load,
                &[path.callback_value()],
                None,
                Default::default(),
                Some(&mut host.db),
                None,
            )
            .unwrap();
        let FunctionResolution::Callable(changes) =
            registry.find_function(builtins, b"changes", 0, Encoding::Utf8, false)
        else {
            panic!("changes is not registered");
        };
        host.db.changes.set(21);
        result
            .call_vdbe_scalar(
                changes,
                &[],
                None,
                Default::default(),
                Some(&mut host.db),
                None,
            )
            .unwrap();
        assert_eq!(result.as_integer(), Some(21));
        assert_eq!(
            sqlite3_enable_load_extension(&mut host.db, false),
            ResultCode::OK
        );
        assert!(!extension_loading_allowed_in_sql(&host.db));
        let denied = sqlite3_load_extension(&mut host.db, file, None).unwrap_err();
        assert_eq!(denied.code, ResultCode::ERROR);
        assert_eq!(denied.message_bytes(), b"not authorized");
        assert_eq!(*probe.paths.lock().unwrap(), [file, file]);
        assert_eq!(
            *probe.symbols.lock().unwrap(),
            [DEFAULT_ENTRY, DEFAULT_ENTRY]
        );
        let libraries = probe.clone();
        assert_eq!(
            sqlite3_autovacuum_pages(
                &mut host.db,
                None,
                Some(FuncDestructor::new(move || {
                    assert!(libraries.closed.lock().unwrap().is_empty());
                })),
            ),
            ResultCode::OK
        );
        host.close();
        assert_eq!(*probe.closed.lock().unwrap(), [1, 1]);
    }

    #[test]
    fn public_load_clears_a_previous_diagnostic_on_sticky_oom() {
        let file = b"libsample";
        let (vfs, probe) = vfs_with_probe(
            file.to_vec(),
            DEFAULT_ENTRY,
            Probe {
                on_initialize: Some(|host| {
                    assert!(host.connection().memory().memory().oom_fault());
                }),
                ..Probe::default()
            },
        );
        let mut host = TestConnection::open(vfs);
        sqlite3_enable_load_extension(&mut host.db, true);
        util::error_with_msg(
            &mut host.db.error,
            ResultCode::ERROR,
            || 0,
            |_| Ok(Some(Cow::Borrowed(b"previous diagnostic"))),
        )
        .unwrap();
        assert_eq!(sqlite3_errmsg(Some(&host.db)), b"previous diagnostic");

        let error = sqlite3_load_extension(&mut host.db, file, None).unwrap_err();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert!(!host.db.memory().malloc_failed());
        assert_eq!(sqlite3_errcode(Some(&host.db)), ResultCode::NOMEM);
        assert_eq!(sqlite3_errmsg(Some(&host.db)), b"out of memory");
        host.close();
        assert!(probe.closed.lock().unwrap().is_empty());
    }

    #[test]
    fn retries_platform_suffix_and_uses_original_basename_for_symbol_search() {
        let file = b"/dir.with.dot/LiBEx-AM\xffPle5.4";
        let suffixed = [file.as_slice(), LIBRARY_SUFFIX].concat();
        let (vfs, probe) = vfs(suffixed.clone(), b"sqlite3_example5_init");
        let (library, _) = open_library(Some(&vfs), file, None).unwrap();
        assert_eq!(*probe.paths.lock().unwrap(), [file.to_vec(), suffixed]);
        assert_eq!(
            *probe.symbols.lock().unwrap(),
            [
                DEFAULT_ENTRY.to_vec(),
                b"sqlite3_example_init".to_vec(),
                b"sqlite3_example5_init".to_vec()
            ]
        );
        os::os_dl_close(library);
        assert_eq!(*probe.closed.lock().unwrap(), [1]);
    }

    #[test]
    fn explicit_missing_symbol_does_not_try_another_and_closes_the_library() {
        let (vfs, probe) = vfs(b"libsample".to_vec(), DEFAULT_ENTRY);
        let error = open_library(Some(&vfs), b"libsample", Some(b""))
            .err()
            .expect("an explicit empty name must fail");
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"no entry point [] in shared library [libsample]"
        );
        assert_eq!(*probe.symbols.lock().unwrap(), [Vec::<u8>::new()]);
        assert_eq!(*probe.closed.lock().unwrap(), [1]);
    }

    #[test]
    fn empty_and_oversize_paths_never_reach_the_vfs_and_suffix_respects_limit() {
        let (vfs, probe) = vfs(b"unused".to_vec(), DEFAULT_ENTRY);
        let oversized = vec![b'x'; SQLITE_MAX_PATHLEN + 1];
        let error = open_library(Some(&vfs), b"", None).err().unwrap();
        assert_eq!(error.message_bytes(), b"unable to open shared library []");
        let error = open_library(Some(&vfs), &oversized, None).err().unwrap();
        assert_eq!(
            error.message_bytes(),
            [
                b"unable to open shared library [".as_slice(),
                &oversized[..SQLITE_MAX_PATHLEN],
                b"]"
            ]
            .concat()
        );
        assert!(probe.paths.lock().unwrap().is_empty());

        let longest = &oversized[..SQLITE_MAX_PATHLEN];
        let error = open_library(Some(&vfs), longest, None).err().unwrap();
        assert_eq!(error.message_bytes(), b"cannot open \xff");
        assert_eq!(*probe.paths.lock().unwrap(), [longest]);

        let exactly_with_suffix = &longest[..SQLITE_MAX_PATHLEN - LIBRARY_SUFFIX.len()];
        let error = open_library(Some(&vfs), exactly_with_suffix, None)
            .err()
            .unwrap();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            &probe.paths.lock().unwrap()[1..],
            [
                exactly_with_suffix.to_vec(),
                [exactly_with_suffix, LIBRARY_SUFFIX].concat()
            ]
        );
    }

    #[derive(Default)]
    struct Lifecycle(ExtensionLibraries);

    impl ExtensionHost for Lifecycle {
        fn connection(&mut self) -> &mut Connection {
            unreachable!("only the post-lookup initializer is exercised")
        }

        fn extension_libraries(&mut self) -> &mut ExtensionLibraries {
            &mut self.0
        }
    }

    #[test]
    fn initializer_failure_closes_immediately_and_tracks_only_connection_lifetime_handles() {
        let mut host = Lifecycle::default();
        let memory = DbMemory::default().memory();
        let probe = Arc::new(Probe::default());
        let library = |id| {
            Box::new(TestLibrary {
                probe: probe.clone(),
                matching_symbol: b"",
                id,
            })
        };
        let error = initialize_library(
            &mut host,
            &memory,
            library(0),
            ExtensionEntry::new(|host| {
                assert!(host.extension_libraries().handles.is_empty());
                Err(DbError::from_bytes(
                    ResultCode::CONSTRAINT_TRIGGER,
                    b"failure \xff".as_slice(),
                ))
            }),
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"error during initialization: failure \xff"
        );
        assert_eq!(*probe.closed.lock().unwrap(), [0]);

        for (id, lifetime) in [
            (1, ExtensionLifetime::Connection),
            (2, ExtensionLifetime::Process),
            (3, ExtensionLifetime::Connection),
        ] {
            initialize_library(
                &mut host,
                &memory,
                library(id),
                ExtensionEntry::new(move |_| Ok(lifetime)),
            )
            .unwrap();
        }
        assert_eq!(*probe.closed.lock().unwrap(), [0]);
        sqlite3_close_extensions(&mut host.0);
        drop(host);
        assert_eq!(*probe.closed.lock().unwrap(), [0, 1, 3]);
    }

    #[test]
    fn handle_allocation_failure_keeps_initialized_library_resident_and_sets_sticky_oom() {
        let mut host = Lifecycle::default();
        let heap = Heap::new(false);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        let memory = db.memory();
        let probe = Arc::new(Probe::default());
        let library = |id| {
            Box::new(TestLibrary {
                probe: probe.clone(),
                matching_symbol: b"",
                id,
            })
        };
        initialize_library(
            &mut host,
            &memory,
            library(1),
            ExtensionEntry::new(|_| Ok(ExtensionLifetime::Connection)),
        )
        .unwrap();
        heap.set_allocation_fault(Some(Arc::new(|_| true)));
        let error = initialize_library(
            &mut host,
            &memory,
            library(2),
            ExtensionEntry::new(|_| Ok(ExtensionLifetime::Connection)),
        )
        .unwrap_err();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert!(db.malloc_failed());
        assert_eq!(db.allocator().api_exit(ResultCode::OK), ResultCode::NOMEM);
        assert!(!db.malloc_failed());
        sqlite3_close_extensions(&mut host.0);
        assert_eq!(*probe.closed.lock().unwrap(), [1]);
    }

    #[test]
    fn automatic_registration_is_idempotent_by_identity() {
        let extension: AutoExtension = Arc::new(|_| Ok(()));
        sqlite3_auto_extension(extension.clone()).unwrap();
        sqlite3_auto_extension(extension.clone()).unwrap();
        assert!(sqlite3_cancel_auto_extension(&extension));
        assert!(!sqlite3_cancel_auto_extension(&extension));
    }
}
