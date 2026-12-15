//! C connection ownership and connection-level entry points.

use crate::library::{
    alloc_string, c_bytes, c_utf16, code, initialize_platform, log, misuse, sqlite3_errstr,
    terminated, CallbackArg,
};
use crate::mutex::CMutex;
use crate::sqlite3::{
    sqlite3, sqlite3_file, sqlite3_mutex, sqlite3_vfs, DestructorCallback, SQLITE_DBCONFIG_ENABLE_COMMENTS,
    SQLITE_DBCONFIG_ENABLE_FKEY, SQLITE_FCNTL_CHUNK_SIZE,
    SQLITE_FCNTL_DATA_VERSION, SQLITE_FCNTL_EXTERNAL_READER, SQLITE_FCNTL_GET_LOCKPROXYFILE,
    SQLITE_FCNTL_FILE_POINTER, SQLITE_FCNTL_HAS_MOVED, SQLITE_FCNTL_JOURNAL_POINTER,
    SQLITE_FCNTL_LAST_ERRNO, SQLITE_FCNTL_LOCKSTATE, SQLITE_FCNTL_MMAP_SIZE,
    SQLITE_FCNTL_PERSIST_WAL, SQLITE_FCNTL_POWERSAFE_OVERWRITE, SQLITE_FCNTL_PRAGMA,
    SQLITE_FCNTL_RESERVE_BYTES, SQLITE_FCNTL_RESET_CACHE, SQLITE_FCNTL_SET_LOCKPROXYFILE,
    SQLITE_FCNTL_SIZE_HINT, SQLITE_FCNTL_SIZE_LIMIT, SQLITE_FCNTL_TEMPFILENAME, SQLITE_FCNTL_VFSNAME,
    SQLITE_FCNTL_VFS_POINTER, SQLITE_OPEN_CREATE, SQLITE_OPEN_READWRITE,
};
use core::mutex::{MutexGuard as AdmissionGuard, MutexHandle};
use crate::statement::FileControlStatement;
use core::malloc::DbMemory;
use core::sqliteint::{
    BusyHandler, DbError, DbResult, FuncDestructor, InterruptFlag, ResultCode, StatementId, Table,
    SQLITE_N_LIMIT,
};
use engine::main::part_01 as main;
use engine::main::part_02::{self, DatabaseLookup, FileControlRequest, TableColumnMetadata};
use engine::{ConnectionRuntime, PragmaFileControl, RuntimeOpening, RuntimeOpenOutcome};
use std::borrow::Cow;
use std::cell::{Cell, RefCell, RefMut};
use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_uint, c_void, OsStr};
use std::ops::{Deref, DerefMut};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, Weak};
use storage::pager::PagerFilenames;
use vfs::os::{FileControl, LockLevel};

#[path = "fts5.rs"]
mod fts5;
#[path = "filename.rs"]
pub(super) mod filename;
#[path = "tokenizer.rs"]
mod tokenizer;
#[path = "c_vfs.rs"]
pub(super) mod c_vfs;
#[path = "virtual_table.rs"]
pub(super) mod virtual_table;
use tokenizer::TokenizerHost;

pub(super) struct Handle {
    runtime: Mutex<Option<ConnectionRuntime>>,
    opening: AtomicBool,
    pub(super) hooks: Mutex<crate::hooks::HookArgs>,
    pub(super) statements: Mutex<Vec<CallbackArg>>,
    pub(super) session_hooks: OnceLock<Arc<session::sqlite3session::part_01::SessionHooks>>,
    fts5: OnceLock<fts5::Api>,
    filenames: Mutex<filename::Cache>,
    pager_files: Mutex<c_vfs::PagerCFiles>,
    schema_names: Mutex<HashMap<c_int, SchemaName>>,
    error_message: Mutex<Vec<u8>>,
    error_message16: Mutex<Vec<u16>>,
    column_metadata: Mutex<[Option<Vec<u8>>; 2]>,
    lock_proxy_path: Mutex<Vec<u8>>,
    client_data: Arc<CClientData>,
    admission: Option<CMutex>,
    interrupt: Arc<InterruptFlag>,
    length_limit: AtomicI32,
    changes: main::ChangeCount,
    tokenizer: Arc<TokenizerHost>,
}

struct SchemaName {
    bytes: Vec<u8>,
    readonly: c_int,
    txn_state: c_int,
    filenames: DbResult<Option<Weak<PagerFilenames>>>,
}

fn snapshot_schema<'a>(
    names: &'a HashMap<c_int, SchemaName>,
    schema: Option<&[u8]>,
) -> Option<&'a SchemaName> {
    match schema {
        None => names.get(&0),
        Some(schema) => names
            .iter()
            .filter(|&(index, cached)| {
                cached.bytes[..cached.bytes.len() - 1].eq_ignore_ascii_case(schema)
                    || (*index == 0 && schema.eq_ignore_ascii_case(b"main"))
            })
            .max_by_key(|&(index, _)| index)
            .map(|(_, cached)| cached),
    }
}

#[derive(Default)]
struct CClientData {
    values: part_02::ClientData,
    installed: AtomicBool,
}

impl CClientData {
    fn install(self: &Arc<Self>, connection: &main::Connection) -> DbResult<()> {
        // Run C destructors at the native close boundary, before extension
        // libraries unload, without exposing the borrowed runtime to them.
        let data = Arc::clone(self);
        part_02::sqlite3_set_clientdata(
            &connection.client_data,
            b"sqlite-capi client data",
            Some((
                Arc::clone(self) as part_02::ClientValue,
                Some(FuncDestructor::new(move || {
                    data.values.clear();
                    data.installed.store(false, Ordering::Relaxed);
                })),
            )),
        )?;
        self.installed.store(true, Ordering::Relaxed);
        Ok(())
    }
}

pub(super) struct LockedState<'a> {
    pub(super) runtime: RuntimeAccess<'a>,
    _admission: Option<AdmissionGuard<'a>>,
}

pub(super) enum RuntimeAccess<'a> {
    Locked(MutexGuard<'a, Option<ConnectionRuntime>>),
    Callback(RefMut<'a, ConnectionRuntime>),
}

impl Deref for RuntimeAccess<'_> {
    type Target = ConnectionRuntime;

    fn deref(&self) -> &ConnectionRuntime {
        match self {
            Self::Locked(runtime) => runtime.as_ref().expect("published C connection"),
            Self::Callback(runtime) => runtime,
        }
    }
}

impl DerefMut for RuntimeAccess<'_> {
    fn deref_mut(&mut self) -> &mut ConnectionRuntime {
        match self {
            Self::Locked(runtime) => runtime.as_mut().expect("published C connection"),
            Self::Callback(runtime) => runtime,
        }
    }
}

pub(super) trait CallbackRuntime {
    fn borrow_runtime(&self) -> RefMut<'_, ConnectionRuntime>;
}

impl CallbackRuntime for RefCell<&mut ConnectionRuntime> {
    fn borrow_runtime(&self) -> RefMut<'_, ConnectionRuntime> {
        RefMut::map(self.borrow_mut(), |runtime| &mut **runtime)
    }
}

struct CallbackScope<'a> {
    db: *mut sqlite3,
    runtime: &'a dyn CallbackRuntime,
    previous: *const (),
}

const DB_CONFIG_FLAGS: usize =
    (SQLITE_DBCONFIG_ENABLE_COMMENTS - SQLITE_DBCONFIG_ENABLE_FKEY + 1) as usize;

struct FileControlStatus {
    counters: [DbResult<(i64, i64)>; core::status::SQLITE_DBSTATUS_MAX as usize + 1],
    config_flags: [c_int; DB_CONFIG_FLAGS],
}

#[derive(Clone, Copy)]
struct FileControlSnapshot {
    owner: *const Handle,
    sqlite3_errcode: c_int,
    sqlite3_extended_errcode: c_int,
    sqlite3_error_offset: c_int,
    sqlite3_system_errno: c_int,
    message: *const c_char,
    auto_commit: bool,
    total_changes: i64,
    last_insert_rowid: i64,
    limits: [i32; SQLITE_N_LIMIT],
    statements: *const [FileControlStatement],
    runtime: *const ConnectionRuntime,
    status: *const FileControlStatus,
    previous: *const Self,
}

thread_local! {
    static CALLBACK_SCOPE: Cell<*const ()> = const { Cell::new(ptr::null()) };
    static FILE_CONTROL_STATE: Cell<*const FileControlSnapshot> = const { Cell::new(ptr::null()) };
}

struct RestoreFileControlState(*const FileControlSnapshot);

impl Drop for RestoreFileControlState {
    fn drop(&mut self) {
        FILE_CONTROL_STATE.set(self.0);
    }
}

/// Loan the live runtime to synchronous C API calls without releasing the
/// outer connection's admission or aliasing its outstanding mutable borrow.
///
/// The callback must not let any runtime borrow escape this call.
pub(super) unsafe fn with_callback_runtime<T>(
    db: *mut sqlite3,
    runtime: &mut ConnectionRuntime,
    callback: impl FnOnce() -> T,
) -> T {
    unsafe { with_callback_access(db, &RefCell::new(runtime), callback) }
}

pub(super) unsafe fn with_callback_access<T>(
    db: *mut sqlite3,
    runtime: &dyn CallbackRuntime,
    callback: impl FnOnce() -> T,
) -> T {
    struct Restore(*const ());
    impl Drop for Restore {
        fn drop(&mut self) {
            CALLBACK_SCOPE.set(self.0);
        }
    }

    let scope = CallbackScope {
        db,
        runtime,
        previous: CALLBACK_SCOPE.get(),
    };
    let _restore = Restore(CALLBACK_SCOPE.replace(ptr::from_ref(&scope).cast()));
    callback()
}

impl Handle {
    fn new(runtime: &ConnectionRuntime, opening: bool, tokenizer: Arc<TokenizerHost>) -> Self {
        Self {
            runtime: Mutex::new(None),
            opening: AtomicBool::new(opening),
            hooks: Mutex::default(),
            statements: Mutex::default(),
            session_hooks: OnceLock::new(),
            fts5: OnceLock::new(),
            filenames: Mutex::default(),
            pager_files: Mutex::default(),
            schema_names: Mutex::default(),
            error_message: Mutex::default(),
            error_message16: Mutex::default(),
            column_metadata: Mutex::default(),
            lock_proxy_path: Mutex::default(),
            client_data: Arc::default(),
            admission: main::sqlite3_db_mutex(runtime.connection())
                .cloned()
                .map(CMutex::borrowed),
            interrupt: Arc::clone(&runtime.connection().interrupt),
            length_limit: AtomicI32::new(runtime.connection().limits[0]),
            changes: runtime.connection().changes.clone(),
            tokenizer,
        }
    }

    pub(super) fn set_tokenizer_enabled(&self, enabled: bool) {
        self.tokenizer.set_enabled(enabled);
    }

    pub(super) fn length_limit(&self) -> usize {
        self.length_limit.load(Ordering::Relaxed) as usize
    }

    /// A non-null pointer must be a live handle originally returned to C.
    pub(super) unsafe fn get<'a>(db: *mut sqlite3) -> Option<&'a Self> {
        unsafe { db.cast::<Self>().as_ref() }
    }

    pub(super) fn admit(&self) -> Option<AdmissionGuard<'_>> {
        self.admission.as_ref().map(CMutex::lock).map(MutexHandle::lock)
    }

    pub(super) fn lock(&self) -> LockedState<'_> {
        let admission = self.admit();
        let db = ptr::from_ref(self).cast_mut().cast();
        let mut current = CALLBACK_SCOPE.get();
        // Each stack node is live until its synchronous callback returns.
        while let Some(scope) = unsafe { current.cast::<CallbackScope<'_>>().as_ref() } {
            if scope.db == db {
                return LockedState {
                    runtime: RuntimeAccess::Callback(scope.runtime.borrow_runtime()),
                    _admission: admission,
                };
            }
            current = scope.previous;
        }
        LockedState {
            runtime: RuntimeAccess::Locked(self.runtime.lock().expect("C connection state")),
            _admission: admission,
        }
    }

    /// Retain the connection allocation independently of the original C owner.
    /// `db` must still have a live owner and have come from Arc::into_raw.
    pub(super) unsafe fn retain(db: *mut sqlite3) -> Arc<Self> {
        let ptr = db.cast::<Self>();
        unsafe {
            Arc::increment_strong_count(ptr);
            Arc::from_raw(ptr)
        }
    }

    fn cached_errmsg(&self, connection: &main::Connection) -> DbResult<*const c_char> {
        let rc = main::sqlite3_extended_errcode(Some(connection));
        let message = main::sqlite3_errmsg(Some(connection));
        if message == main::sqlite3_errstr(rc).as_bytes() {
            return Ok(sqlite3_errstr(rc.0));
        }
        let mut buffer = self.error_message.lock().expect("C error message");
        if buffer.strip_suffix(&[0]) != Some(message) {
            let additional = (message.len() + 1).saturating_sub(buffer.len());
            buffer.try_reserve_exact(additional)?;
            buffer.clear();
            buffer.extend_from_slice(message);
            buffer.push(0);
        }
        Ok(buffer.as_ptr().cast())
    }

    fn file_control_snapshot(&self) -> Option<FileControlSnapshot> {
        let mut current = FILE_CONTROL_STATE.get();
        while let Some(scope) = unsafe { current.as_ref() } {
            if ptr::eq(scope.owner, self) {
                return Some(*scope);
            }
            current = scope.previous;
        }
        None
    }

    pub(super) fn in_file_control_callback(&self) -> bool {
        self.file_control_snapshot().is_some()
    }

    pub(super) fn file_control_config_flag(&self, op: c_int) -> Option<c_int> {
        let snapshot = self.file_control_snapshot()?;
        // The status snapshot lives until the synchronous xFileControl returns.
        let status = unsafe { &*snapshot.status };
        status.config_flags.get((op - SQLITE_DBCONFIG_ENABLE_FKEY) as usize).copied()
    }

    pub(super) fn with_file_control_statement<T>(
        &self,
        id: StatementId,
        read: impl FnOnce(&FileControlStatement) -> T,
    ) -> Option<T> {
        let scope = self.file_control_snapshot()?;
        // The statement snapshots belong to the active synchronous control.
        let statements = unsafe { &*scope.statements };
        statements.iter().find(|stmt| stmt.id == id).map(read)
    }

    pub(super) fn with_file_control_runtime<T>(
        &self,
        read: impl FnOnce(&ConnectionRuntime) -> T,
    ) -> Option<T> {
        let scope = self.file_control_snapshot()?;
        // The runtime is shared-borrowed for the entire synchronous VFS call.
        Some(read(unsafe { &*scope.runtime }))
    }

    fn file_control(
        &self,
        runtime: &mut ConnectionRuntime,
        schema: Option<&[u8]>,
        request: FileControlRequest<'_>,
    ) -> DbResult<()> {
        let FileControlRequest::Vfs(control) = request else {
            return part_02::sqlite3_file_control(runtime.connection_mut(), schema, request);
        };
        // The pager lends its file mutably to xFileControl. Publish read-only
        // state without lending the callback the active runtime or file.
        let statements = crate::statement::snapshot_file_control_statements(self, runtime)?;
        let mut config_flags = [0; DB_CONFIG_FLAGS];
        for (index, result) in config_flags.iter_mut().enumerate() {
            main::sqlite3_db_config(
                runtime.connection_mut(),
                main::DbConfig::Flag {
                    op: SQLITE_DBCONFIG_ENABLE_FKEY + index as c_int,
                    on: -1,
                    result: Some(result),
                },
            )?;
        }

        let status = FileControlStatus {
            counters: std::array::from_fn(|op| {
                db_status(runtime.connection_mut(), op as c_int, false)
            }),
            config_flags,
        };
        let mut busy = std::mem::replace(&mut runtime.connection_mut().busy, BusyHandler::new(None));
        let count = busy.count;
        let result = self.dispatch_file_control(runtime, schema, control, &mut busy, &statements, &status);
        busy.count = count;
        runtime.connection_mut().busy = busy;
        result
    }

    fn file_pointer(
        &self,
        runtime: &ConnectionRuntime,
        schema: Option<&[u8]>,
        journal: bool,
    ) -> DbResult<*mut sqlite3_file> {
        let connection = runtime.connection();
        let tree = part_02::db_name_to_btree(connection, schema)
            .ok_or_else(|| DbError::new(ResultCode::ERROR, "file control database is not open"))?;
        let guard = tree.enter(&connection.locks)?;
        if !journal && self.in_file_control_callback() {
            // xFileControl already has the foreign file mutably lent to it.
            if let Some(file) = c_vfs::foreign_main_file(tree.pager_filenames()?.as_ref()) {
                return Ok(file);
            }
        }
        let file = tree.pager_io_handle(&guard, journal)?;
        self.pager_files
            .lock()
            .expect("C pager file cache")
            .pointer(file)
    }

    fn dispatch_file_control(
        &self,
        runtime: &ConnectionRuntime,
        schema: Option<&[u8]>,
        control: FileControl<'_>,
        busy: &mut BusyHandler,
        statements: &[FileControlStatement],
        status: &FileControlStatus,
    ) -> DbResult<()> {
        let connection = runtime.connection();
        let tree = part_02::db_name_to_btree(connection, schema)
            .ok_or_else(|| DbError::new(ResultCode::ERROR, "file control database is not open"))?;
        let guard = tree.enter(&connection.locks)?;
        let databases = connection.databases();
        {
            let mut names = self.schema_names.lock().expect("C schema names");
            names.retain(|&index, _| (index as usize) < databases.len());
            for (index, slot) in databases.iter().enumerate() {
                let cached = Self::cache_schema_name(&mut names, index as c_int, &slot.schema_name)?;
                let tree = slot.btree.and_then(|id| connection.btree(id));
                cached.readonly =
                    tree.map_or(-1, |tree| i32::from(storage::btree::mutation::is_readonly(tree)));
                cached.txn_state = storage::btree::mutation::transaction_state(tree) as c_int;
                cached.filenames = tree
                    .map(|tree| tree.pager_filenames().map(|names| Arc::downgrade(&names)))
                    .transpose();
            }
        }
        let snapshot = FileControlSnapshot {
            owner: self,
            sqlite3_errcode: main::sqlite3_errcode(Some(connection)).0,
            sqlite3_extended_errcode: main::sqlite3_extended_errcode(Some(connection)).0,
            sqlite3_error_offset: main::sqlite3_error_offset(Some(connection)),
            sqlite3_system_errno: main::sqlite3_system_errno(Some(connection)),
            message: self.cached_errmsg(connection)?,
            auto_commit: connection.auto_commit,
            total_changes: main::sqlite3_total_changes64(connection),
            last_insert_rowid: main::sqlite3_last_insert_rowid(connection),
            limits: connection.limits,
            statements,
            runtime,
            status,
            previous: FILE_CONTROL_STATE.get(),
        };
        let _restore = RestoreFileControlState(FILE_CONTROL_STATE.replace(&snapshot));
        tree.file_control_with_busy(&guard, control, busy)
    }

    fn file_control_filenames(
        &self,
        schema: Option<&[u8]>,
    ) -> Option<DbResult<Option<Arc<PagerFilenames>>>> {
        self.file_control_snapshot()?;
        let names = self.schema_names.lock().expect("C schema names");
        Some(
            snapshot_schema(&names, schema)
                .map_or(Ok(None), |cached| cached.filenames.as_ref().map(Option::as_ref))
                .map(|names| names.map(|names| names.upgrade().expect("pager owns its filenames")))
                .map_err(DbError::clone),
        )
    }

    fn cache_schema_name<'a>(
        names: &'a mut HashMap<c_int, SchemaName>,
        index: c_int,
        name: &[u8],
    ) -> DbResult<&'a mut SchemaName> {
        if !names
            .get(&index)
            .is_some_and(|cached| cached.bytes.strip_suffix(&[0]) == Some(name))
        {
            names.try_reserve(1)?;
            names.insert(
                index,
                SchemaName {
                    bytes: terminated(name)?,
                    readonly: -1,
                    txn_state: 0,
                    filenames: Ok(None),
                },
            );
        }
        Ok(names.get_mut(&index).expect("cached schema name"))
    }

    fn lock_proxy_path(&self, path: Option<&Path>) -> DbResult<*const c_char> {
        let Some(path) = path else {
            return Ok(ptr::null());
        };
        let mut buffer = self.lock_proxy_path.lock().expect("lock proxy path");
        let path = path.as_os_str().as_bytes();
        if buffer.strip_suffix(&[0]) != Some(path) {
            *buffer = terminated(path)?;
        }
        Ok(buffer.as_ptr().cast())
    }
}

fn opened(begin: impl FnOnce(Arc<TokenizerHost>) -> RuntimeOpening) -> (c_int, *mut sqlite3) {
    if let Err(error) = initialize_platform() {
        log(error.code, error.message_bytes());
        return (error.code.0, ptr::null_mut());
    }
    let tokenizer = Arc::new(TokenizerHost::default());
    let mut opening = begin(Arc::clone(&tokenizer));
    if let Some(runtime) = opening.connection_mut() {
        let handle = Arc::new(Handle::new(runtime, true, tokenizer));
        let db = Arc::into_raw(Arc::clone(&handle)).cast_mut().cast::<sqlite3>();
        let address = CallbackArg(db.cast());
        runtime.set_scoped_function_invoker(move |runtime, call| unsafe {
            with_callback_runtime(address.get().cast(), runtime, call)
        });
        crate::extensions::set_sql_extension_invoker(db, runtime);
        let _admission = handle.admit();
        let result = handle
            .client_data
            .install(runtime.connection())
            .and_then(|()| fts5::install(&handle, address, runtime))
            .and_then(|()| unsafe {
                with_callback_runtime(db, runtime, || crate::extensions::run_auto_extensions(db))
            });
        let RuntimeOpenOutcome { code, connection } = opening.complete(result);
        if let Some(runtime) = connection {
            *handle.runtime.lock().expect("C connection state") = Some(runtime);
            handle.opening.store(false, Ordering::Release);
            return (code.0, db);
        }
        // Close cannot consume the raw owner until the open is complete.
        drop(unsafe { Arc::from_raw(db.cast::<Handle>()) });
        return (code.0, ptr::null_mut());
    }
    let RuntimeOpenOutcome { code, connection } = opening.complete(Ok(()));
    let db = connection.map_or(ptr::null_mut(), |runtime| {
        let mut handle = Handle::new(&runtime, false, tokenizer);
        *handle.runtime.get_mut().expect("C connection state") = Some(runtime);
        Arc::into_raw(Arc::new(handle)).cast_mut().cast()
    });
    (code.0, db)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_open(filename: *const c_char, db: *mut *mut sqlite3) -> c_int {
    if db.is_null() {
        return misuse("open requires a connection output pointer");
    }
    let (rc, handle) = opened(|tokenizer| {
        ConnectionRuntime::begin_open_v2(
            unsafe { c_bytes(filename) },
            (SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE) as u32,
            None,
            Some(tokenizer),
        )
    });
    unsafe { db.write(handle) };
    rc
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_open_v2(
    filename: *const c_char,
    db: *mut *mut sqlite3,
    flags: c_int,
    vfs: *const c_char,
) -> c_int {
    if db.is_null() {
        return misuse("open requires a connection output pointer");
    }
    let (rc, handle) = opened(|tokenizer| {
        ConnectionRuntime::begin_open_v2(
            unsafe { c_bytes(filename) },
            flags as u32,
            unsafe { c_bytes(vfs) },
            Some(tokenizer),
        )
    });
    unsafe { db.write(handle) };
    rc
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_open16(filename: *const c_void, db: *mut *mut sqlite3) -> c_int {
    if db.is_null() {
        return misuse("open16 requires a connection output pointer");
    }
    let (rc, handle) = opened(|tokenizer| {
        ConnectionRuntime::begin_open16(unsafe { c_utf16(filename) }, Some(tokenizer))
    });
    unsafe { db.write(handle) };
    rc
}

unsafe fn close(db: *mut sqlite3, deferred: bool) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return ResultCode::OK.0;
    };
    if handle.opening.load(Ordering::Acquire) {
        return ResultCode::BUSY.0;
    }
    let rc = {
        let mut state = handle.lock();
        if deferred {
            state.runtime.close_v2()
        } else {
            state.runtime.close()
        }
    };
    if rc == ResultCode::OK {
        // Consume only the original C owner, never the statement references.
        drop(unsafe { Arc::from_raw(db.cast::<Handle>()) });
    }
    rc.0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_close(db: *mut sqlite3) -> c_int {
    unsafe { close(db, false) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_close_v2(db: *mut sqlite3) -> c_int {
    unsafe { close(db, true) }
}

macro_rules! error_api {
    ($name:ident $($field:tt)*) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(db: *mut sqlite3) -> c_int {
            match unsafe { Handle::get(db) } {
                Some(handle) => match handle.file_control_snapshot() {
                    Some(errors) => errors.$name,
                    None => main::$name(Some(handle.lock().runtime.connection()))$($field)*,
                },
                None => main::$name(None)$($field)*,
            }
        }
    };
}

error_api!(sqlite3_errcode.0);
error_api!(sqlite3_extended_errcode.0);
error_api!(sqlite3_error_offset);
error_api!(sqlite3_system_errno);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_db_readonly(db: *mut sqlite3, schema: *const c_char) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("db_readonly requires a connection");
        return -1;
    };
    let schema = unsafe { c_bytes(schema) };
    if handle.file_control_snapshot().is_some() {
        let names = handle.schema_names.lock().expect("C schema names");
        return snapshot_schema(&names, schema).map_or(-1, |cached| cached.readonly);
    }
    part_02::sqlite3_db_readonly(handle.lock().runtime.connection(), schema)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_db_name(db: *mut sqlite3, index: c_int) -> *const c_char {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("db_name requires a connection");
        return ptr::null();
    };
    if handle.file_control_snapshot().is_some() {
        return handle
            .schema_names
            .lock()
            .expect("C schema names")
            .get(&index)
            .map_or(ptr::null(), |name| name.bytes.as_ptr().cast());
    }
    let state = handle.lock();
    let mut names = handle.schema_names.lock().expect("C schema names");
    let Some(name) = part_02::sqlite3_db_name(state.runtime.connection(), index) else {
        names.remove(&index);
        return ptr::null();
    };
    Handle::cache_schema_name(&mut names, index, name)
        .map(|cached| cached.bytes.as_ptr().cast())
        .unwrap_or_else(|error| {
            state.runtime.connection().memory().memory().oom_fault();
            log(error.code, error.message_bytes());
            ptr::null()
        })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_table_column_metadata(
    db: *mut sqlite3,
    schema: *const c_char,
    table: *const c_char,
    column: *const c_char,
    type_name: *mut *const c_char,
    collation: *mut *const c_char,
    not_null: *mut c_int,
    primary_key: *mut c_int,
    autoincrement: *mut c_int,
) -> c_int {
    let (Some(handle), Some(table)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(table) }) else {
        return misuse("table_column_metadata requires a connection and table name");
    };
    let schema = unsafe { c_bytes(schema) };
    let column = unsafe { c_bytes(column) };
    let mut metadata = TableColumnMetadata::default();
    let mut state;
    let (mut rc, connection) = if let Some(rc) = handle.with_file_control_runtime(|runtime| {
        let mut host = LoadedColumnMetadata {
            runtime,
            memory: DbMemory::new(core::malloc::global_heap().clone(), Arc::default()),
            error: core::util::ConnectionError::default(),
        };
        part_02::sqlite3_table_column_metadata(
            &runtime.connection().locks, &mut host, schema, table, column, &mut metadata,
        )
    }) {
        (rc, None)
    } else {
        state = handle.lock();
        let rc = state.runtime.table_column_metadata(schema, table, column, &mut metadata);
        (rc, Some(state.runtime.connection_mut()))
    };
    let mut buffers = handle.column_metadata.lock().expect("C column metadata");
    let terminate = |text: Option<Vec<u8>>, requested| -> DbResult<Option<Vec<u8>>> {
        let Some(mut text) = text.filter(|_| requested) else {
            return Ok(None);
        };
        text.try_reserve_exact(1)?;
        text.push(0);
        Ok(Some(text))
    };
    let strings = terminate(metadata.declared_type, !type_name.is_null()).and_then(|kind| {
        terminate(metadata.collation, !collation.is_null()).map(|collation| [kind, collation])
    });
    match strings {
        Ok(strings) => *buffers = strings,
        Err(error) => {
            *buffers = [None, None];
            if let Some(connection) = connection {
                main::sqlite3_set_errmsg(connection, error.code, None);
            } else {
                log(error.code, error.message_bytes());
            }
            rc = error.code;
        }
    }
    for (out, buffer) in [(type_name, &buffers[0]), (collation, &buffers[1])] {
        if !out.is_null() {
            let text = buffer.as_ref().map_or(ptr::null(), |text| text.as_ptr().cast());
            unsafe { out.write(text) };
        }
    }
    for (out, flag) in [
        (not_null, metadata.not_null),
        (primary_key, metadata.primary_key),
        (autoincrement, metadata.autoincrement),
    ] {
        if !out.is_null() {
            unsafe { out.write(c_int::from(rc == ResultCode::OK && flag)) };
        }
    }
    rc.0
}

struct LoadedColumnMetadata<'a> {
    runtime: &'a ConnectionRuntime,
    memory: DbMemory,
    error: core::util::ConnectionError,
}

impl part_02::ColumnMetadataHost for LoadedColumnMetadata<'_> {
    fn init_schemas(&mut self, _: &storage::btmutex::BtreeGuard<'_>) -> DbResult<()> {
        // xFileControl can read the loaded catalog but cannot run schema I/O
        // on the file that is currently executing the callback.
        Ok(())
    }

    fn find_table(
        &self,
        guard: &storage::btmutex::BtreeGuard<'_>,
        table: &[u8],
        database: Option<&[u8]>,
    ) -> DbResult<Option<&Table>> {
        part_02::ColumnMetadataHost::find_table(self.runtime, guard, table, database)
    }

    fn metadata_error_state(&mut self) -> (&mut DbMemory, &mut core::util::ConnectionError) {
        (&mut self.memory, &mut self.error)
    }

    fn last_system_error(&self) -> c_int {
        part_02::ColumnMetadataHost::last_system_error(self.runtime)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_errmsg(db: *mut sqlite3) -> *const c_char {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return sqlite3_errstr(ResultCode::NOMEM.0);
    };
    if let Some(errors) = handle.file_control_snapshot() {
        return errors.message;
    }
    let mut state = handle.lock();
    match handle.cached_errmsg(state.runtime.connection()) {
        Ok(message) => message,
        Err(error) => {
            main::sqlite3_set_errmsg(state.runtime.connection_mut(), error.code, None);
            sqlite3_errstr(error.code.0)
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_errmsg16(db: *mut sqlite3) -> *const c_void {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        let Cow::Borrowed(message) = main::sqlite3_errmsg16(None).expect("static null-db message")
        else {
            unreachable!("null-db error text is static");
        };
        return message.as_ptr().cast();
    };

    let mut state;
    let result = if let Some(snapshot) = handle.file_control_snapshot() {
        let message = unsafe { c_bytes(snapshot.message) }.expect("terminated file-control error");
        encode_callback_errmsg16(message).map(Cow::Owned)
    } else {
        state = handle.lock();
        main::sqlite3_errmsg16(Some(state.runtime.connection_mut()))
    };
    match result {
        Ok(Cow::Borrowed(message)) => message.as_ptr().cast(),
        Ok(Cow::Owned(message)) => {
            let mut buffer = handle.error_message16.lock().expect("C UTF-16 error message");
            *buffer = message;
            buffer.as_ptr().cast()
        }
        Err(_) => ptr::null(),
    }
}

fn encode_callback_errmsg16(mut message: &[u8]) -> DbResult<Vec<u16>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(message.len() + 1)?;
    while let Some(value) = core::utf::utf8_read(&mut message) {
        if value <= 0xffff {
            buffer.push(value as u16);
        } else {
            buffer.push(0xd800 | (((value - 0x10000) >> 10) & 0x3ff) as u16);
            buffer.push(0xdc00 | (value & 0x3ff) as u16);
        }
    }
    buffer.push(0);
    Ok(buffer)
}

macro_rules! counter_api {
    ($name:ident, $field:ident) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(db: *mut sqlite3) -> i64 {
            let Some(handle) = (unsafe { Handle::get(db) }) else {
                misuse("connection counter requires a connection");
                return 0;
            };
            handle.file_control_snapshot().map_or_else(
                || main::$name(handle.lock().runtime.connection()),
                |snapshot| snapshot.$field,
            )
        }
    };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_changes64(db: *mut sqlite3) -> i64 {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("connection counter requires a connection");
        return 0;
    };
    let _admission = handle.admit();
    handle.changes.get()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_changes(db: *mut sqlite3) -> c_int {
    unsafe { sqlite3_changes64(db) as c_int }
}

counter_api!(sqlite3_total_changes64, total_changes);
counter_api!(sqlite3_last_insert_rowid, last_insert_rowid);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_total_changes(db: *mut sqlite3) -> c_int {
    unsafe { sqlite3_total_changes64(db) as c_int }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_set_last_insert_rowid(db: *mut sqlite3, rowid: i64) {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        misuse("set_last_insert_rowid requires a connection");
        return;
    };
    main::sqlite3_set_last_insert_rowid(db.lock().runtime.connection_mut(), rowid);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_get_autocommit(db: *mut sqlite3) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("get_autocommit requires a connection");
    };
    let auto_commit = handle.file_control_snapshot().map_or_else(
        || handle.lock().runtime.connection().auto_commit,
        |snapshot| snapshot.auto_commit,
    );
    c_int::from(auto_commit)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_db_mutex(db: *mut sqlite3) -> *mut sqlite3_mutex {
    unsafe { Handle::get(db) }
        .and_then(|handle| handle.admission.as_ref())
        .map_or(ptr::null_mut(), |mutex| ptr::from_ref(mutex).cast_mut().cast())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_limit(db: *mut sqlite3, limit: c_int, value: c_int) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("limit requires a connection");
        return -1;
    };
    if value < 0 {
        if let Some(snapshot) = handle.file_control_snapshot() {
            return snapshot.limits.get(limit as usize).copied().unwrap_or(-1);
        }
    }
    let mut state = handle.lock();
    let connection = state.runtime.connection_mut();
    let old = main::sqlite3_limit(connection, limit, value);
    if limit == crate::sqlite3::SQLITE_LIMIT_LENGTH && value >= 0 {
        handle.length_limit.store(connection.limits[0], Ordering::Relaxed);
    }
    old
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_busy_timeout(db: *mut sqlite3, ms: c_int) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("busy_timeout requires a connection");
    };
    main::sqlite3_busy_timeout(handle.lock().runtime.connection_mut(), ms);
    ResultCode::OK.0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_setlk_timeout(db: *mut sqlite3, ms: c_int, flags: c_int) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("setlk_timeout requires a connection");
    };
    main::sqlite3_setlk_timeout(handle.lock().runtime.connection_mut(), ms, flags).0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_interrupt(db: *mut sqlite3) {
    if let Some(handle) = unsafe { Handle::get(db) } {
        main::sqlite3_interrupt(&handle.interrupt);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_is_interrupted(db: *mut sqlite3) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("is_interrupted requires a connection");
        return 0;
    };
    c_int::from(main::sqlite3_is_interrupted(&handle.interrupt))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_txn_state(db: *mut sqlite3, schema: *const c_char) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("txn_state requires a connection");
        return -1;
    };
    let schema = unsafe { c_bytes(schema) };
    if handle.file_control_snapshot().is_some() {
        let names = handle.schema_names.lock().expect("C schema names");
        return if schema.is_some() {
            snapshot_schema(&names, schema).map_or(-1, |cached| cached.txn_state)
        } else {
            names
                .values()
                .map(|cached| cached.txn_state)
                .max()
                .unwrap_or(-1)
        };
    }
    main::sqlite3_txn_state(handle.lock().runtime.connection(), schema)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_db_cacheflush(db: *mut sqlite3) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("db_cacheflush requires a connection");
    };
    code(main::sqlite3_db_cacheflush(handle.lock().runtime.connection_mut()))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_db_release_memory(db: *mut sqlite3) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("db_release_memory requires a connection");
    };
    code(main::sqlite3_db_release_memory(handle.lock().runtime.connection()))
}

fn db_status(db: &main::Connection, op: c_int, reset: bool) -> DbResult<(i64, i64)> {
    use core::status::{self, LookasideEvent};
    use storage::btree::mutation;

    match op {
        status::SQLITE_DBSTATUS_LOOKASIDE_USED => {
            let (current, highwater) = db.memory().lookaside_status(reset);
            Ok((current.into(), highwater.into()))
        }
        status::SQLITE_DBSTATUS_LOOKASIDE_HIT..=status::SQLITE_DBSTATUS_LOOKASIDE_MISS_FULL => {
            let event = match op {
                status::SQLITE_DBSTATUS_LOOKASIDE_HIT => LookasideEvent::Hit,
                status::SQLITE_DBSTATUS_LOOKASIDE_MISS_SIZE => LookasideEvent::MissSize,
                _ => LookasideEvent::MissFull,
            };
            Ok((0, db.memory().lookaside_event(event, reset).into()))
        }
        status::SQLITE_DBSTATUS_CACHE_USED | status::SQLITE_DBSTATUS_CACHE_USED_SHARED => {
            let guard = db.locks.enter_all();
            let mut total = 0;
            for tree in db.databases().iter().filter_map(|slot| db.btree(slot.btree?)) {
                let bytes = i64::from(mutation::pager_diagnostics(tree, &guard)?.memory_used);
                total += if op == status::SQLITE_DBSTATUS_CACHE_USED_SHARED {
                    bytes / mutation::connection_count(tree) as i64
                } else {
                    bytes
                };
            }
            Ok((total, 0))
        }
        status::SQLITE_DBSTATUS_DEFERRED_FKS => Ok((
            i64::from(db.deferred_constraints > 0 || db.deferred_immediate_constraints > 0),
            0,
        )),
        _ if (0..=status::SQLITE_DBSTATUS_MAX).contains(&op) => Err(DbError::new(
            ResultCode::ERROR,
            "connection status counter is not exposed by the native runtime",
        )),
        _ => Err(DbError::new(ResultCode::ERROR, "invalid connection status ID")),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_db_status64(
    db: *mut sqlite3,
    op: c_int,
    current: *mut i64,
    highwater: *mut i64,
    reset: c_int,
) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("db_status requires a connection");
    };
    if current.is_null() || highwater.is_null() {
        return misuse("db_status requires both output pointers");
    }
    let result = if let Some(snapshot) = db.file_control_snapshot() {
        if reset != 0 {
            return ResultCode::LOCKED.0;
        }
        // The status array lives for the duration of the synchronous xFileControl.
        unsafe { &*snapshot.status }
            .counters
            .get(op as usize)
            .cloned()
            .unwrap_or_else(|| Err(DbError::new(ResultCode::ERROR, "invalid connection status ID")))
    } else {
        let state = db.lock();
        db_status(state.runtime.connection(), op, reset != 0)
    };
    match result {
        Ok((value, peak)) => {
            unsafe {
                current.write(value);
                highwater.write(peak);
            }
            ResultCode::OK.0
        }
        Err(error) => {
            log(error.code, error.message_bytes());
            error.code.0
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_db_status(
    db: *mut sqlite3,
    op: c_int,
    current: *mut c_int,
    highwater: *mut c_int,
    reset: c_int,
) -> c_int {
    if current.is_null() || highwater.is_null() {
        return misuse("db_status requires both output pointers");
    }
    let (mut value, mut peak) = (0, 0);
    let rc = unsafe { sqlite3_db_status64(db, op, &mut value, &mut peak, reset) };
    if rc == ResultCode::OK.0 {
        unsafe {
            current.write((value & 0x7fff_ffff) as c_int);
            highwater.write((peak & 0x7fff_ffff) as c_int);
        }
    }
    rc
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_set_errmsg(db: *mut sqlite3, rc: c_int, message: *const c_char) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return misuse("set_errmsg requires a connection");
    };
    main::sqlite3_set_errmsg(
        handle.lock().runtime.connection_mut(), ResultCode(rc), unsafe { c_bytes(message) },
    ).0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_enable_load_extension(db: *mut sqlite3, enabled: c_int) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("enable_load_extension requires a connection");
    };
    engine::loadext::sqlite3_enable_load_extension(db.lock().runtime.connection_mut(), enabled != 0)
        .0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_extended_result_codes(db: *mut sqlite3, enabled: c_int) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("extended_result_codes requires a connection");
    };
    db.lock().runtime.connection_mut().set_extended_results(enabled != 0);
    ResultCode::OK.0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_overload_function(
    db: *mut sqlite3,
    name: *const c_char,
    arity: c_int,
) -> c_int {
    let (Some(handle), Some(name)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(name) }) else {
        return misuse("overload_function requires a connection and function name");
    };
    main::sqlite3_overload_function(handle.lock().runtime.connection_mut(), name, arity).0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_get_clientdata(
    db: *mut sqlite3,
    name: *const c_char,
) -> *mut c_void {
    let (Some(handle), Some(name)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(name) }) else {
        misuse("get_clientdata requires a connection and key");
        return ptr::null_mut();
    };
    let _admission = handle.admit();
    part_02::sqlite3_get_clientdata(&handle.client_data.values, name)
        .and_then(|value| value.downcast::<CallbackArg>().ok())
        .map_or(ptr::null_mut(), |value| value.get())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_set_clientdata(
    db: *mut sqlite3,
    name: *const c_char,
    arg: *mut c_void,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let value = (!arg.is_null()).then(|| {
        let arg = CallbackArg(arg);
        (Arc::new(arg) as part_02::ClientValue, arg.destructor(destroy))
    });
    let (Some(handle), Some(name)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(name) }) else {
        return misuse("set_clientdata requires a connection and key");
    };
    // Replacement can run C destructors without a runtime borrow.
    let _admission = handle.admit();
    if !handle.client_data.installed.load(Ordering::Relaxed) {
        return misuse("set_clientdata requires an open connection");
    }
    code(part_02::sqlite3_set_clientdata(&handle.client_data.values, name, value))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_file_control(
    db: *mut sqlite3,
    schema: *const c_char,
    op: c_int,
    arg: *mut c_void,
) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("file_control requires a connection");
    };
    let schema = unsafe { c_bytes(schema) };
    if matches!(op, SQLITE_FCNTL_FILE_POINTER | SQLITE_FCNTL_JOURNAL_POINTER) {
        if arg.is_null() {
            return misuse("file_control requires a file pointer output");
        }
        let lookup = |runtime: &ConnectionRuntime| {
            db.file_pointer(runtime, schema, op == SQLITE_FCNTL_JOURNAL_POINTER)
        };
        let result = db.with_file_control_runtime(lookup)
            .unwrap_or_else(|| lookup(&db.lock().runtime));
        return code(result.map(|file| unsafe { arg.cast::<*mut sqlite3_file>().write(file) }));
    }
    let callback_read = if matches!(op, SQLITE_FCNTL_DATA_VERSION | SQLITE_FCNTL_VFS_POINTER) {
        db.with_file_control_runtime(|runtime| {
            let connection = runtime.connection();
            let tree = part_02::db_name_to_btree(connection, schema)
                .ok_or_else(|| DbError::new(ResultCode::ERROR, "file control database is not open"))?;
            if arg.is_null() {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    if op == SQLITE_FCNTL_DATA_VERSION {
                        "file_control requires a version output"
                    } else {
                        "file_control requires an argument for this operation"
                    },
                ));
            }
            // Both reads use pager metadata, not the file lent to xFileControl.
            let guard = tree.enter(&connection.locks)?;
            if op == SQLITE_FCNTL_VFS_POINTER {
                let vfs = c_vfs::c_record(tree.pager_vfs(&guard)?)?;
                unsafe { arg.cast::<*mut sqlite3_vfs>().write(vfs) };
            } else {
                let version =
                    storage::btree::mutation::pager_diagnostics(tree, &guard)?.data_version;
                unsafe { arg.cast::<c_uint>().write(version) };
            }
            Ok(())
        })
    } else {
        None
    };
    if let Some(result) = callback_read {
        return code(result.inspect_err(|error| {
            if error.code == ResultCode::MISUSE {
                log(error.code, error.message_bytes());
            }
        }));
    }
    let mut state = db.lock();
    if part_02::db_name_to_btree(state.runtime.connection(), schema).is_none() {
        return ResultCode::ERROR.0;
    }
    if matches!(
        op,
        SQLITE_FCNTL_CHUNK_SIZE
            | SQLITE_FCNTL_EXTERNAL_READER
            | SQLITE_FCNTL_GET_LOCKPROXYFILE
            | SQLITE_FCNTL_HAS_MOVED
            | SQLITE_FCNTL_LOCKSTATE
            | SQLITE_FCNTL_LAST_ERRNO
            | SQLITE_FCNTL_MMAP_SIZE
            | SQLITE_FCNTL_PERSIST_WAL
            | SQLITE_FCNTL_POWERSAFE_OVERWRITE
            | SQLITE_FCNTL_PRAGMA
            | SQLITE_FCNTL_DATA_VERSION
            | SQLITE_FCNTL_SIZE_HINT
            | SQLITE_FCNTL_SIZE_LIMIT
            | SQLITE_FCNTL_RESERVE_BYTES
            | SQLITE_FCNTL_TEMPFILENAME
            | SQLITE_FCNTL_VFSNAME
            | SQLITE_FCNTL_VFS_POINTER
    ) && arg.is_null()
    {
        return misuse("file_control requires an argument for this operation");
    }
    let mut lock = LockLevel::None;
    let mut version = 0;
    let mut output_int = 0;
    let mut name = Vec::<u8>::new();
    let mut path = None;
    let mut vfs = None;
    let mut raw_arg = CallbackArg(arg);
    let request = match op {
        SQLITE_FCNTL_LOCKSTATE => FileControlRequest::Vfs(FileControl::LockState(&mut lock)),
        SQLITE_FCNTL_LAST_ERRNO => FileControlRequest::Vfs(FileControl::LastErrno(&mut output_int)),
        SQLITE_FCNTL_MMAP_SIZE => {
            FileControlRequest::Vfs(FileControl::MmapSize(unsafe { &mut *arg.cast::<i64>() }))
        }
        SQLITE_FCNTL_DATA_VERSION => FileControlRequest::DataVersion(&mut version),
        SQLITE_FCNTL_VFS_POINTER => FileControlRequest::VfsPointer(&mut vfs),
        SQLITE_FCNTL_SIZE_HINT | SQLITE_FCNTL_SIZE_LIMIT => {
            FileControlRequest::Vfs(FileControl::Custom {
                opcode: op,
                argument: unsafe { &mut *arg.cast::<i64>() },
            })
        }
        SQLITE_FCNTL_CHUNK_SIZE
        | SQLITE_FCNTL_PERSIST_WAL
        | SQLITE_FCNTL_POWERSAFE_OVERWRITE => FileControlRequest::Vfs(FileControl::Custom {
            opcode: op,
            argument: unsafe { &mut *arg.cast::<c_int>() },
        }),
        SQLITE_FCNTL_EXTERNAL_READER | SQLITE_FCNTL_HAS_MOVED => {
            FileControlRequest::Vfs(FileControl::Custom {
                opcode: op,
                argument: &mut output_int,
            })
        }
        SQLITE_FCNTL_VFSNAME => FileControlRequest::Vfs(FileControl::Custom {
            opcode: op,
            argument: &mut name,
        }),
        SQLITE_FCNTL_TEMPFILENAME => FileControlRequest::Vfs(FileControl::Custom {
            opcode: op,
            argument: &mut path,
        }),
        SQLITE_FCNTL_GET_LOCKPROXYFILE => {
            FileControlRequest::Vfs(FileControl::GetLockProxyFile(&mut path))
        }
        SQLITE_FCNTL_SET_LOCKPROXYFILE => {
            let path = unsafe { c_bytes(arg.cast()) }.map(|bytes| Path::new(OsStr::from_bytes(bytes)));
            FileControlRequest::Vfs(FileControl::SetLockProxyFile(path))
        }
        SQLITE_FCNTL_PRAGMA => {
            let args = arg.cast::<*const c_char>();
            let Some(name) = (unsafe { c_bytes(args.add(1).read()) }) else {
                return misuse("file_control PRAGMA requires a name");
            };
            let copy = |bytes: &[u8]| {
                let mut value = Vec::new();
                value.try_reserve_exact(bytes.len())?;
                value.extend_from_slice(bytes);
                Ok::<_, std::collections::TryReserveError>(value.into_boxed_slice())
            };
            let Ok((name, argument)) = copy(name).and_then(|name| {
                let argument = unsafe { c_bytes(args.add(2).read()) }.map(copy).transpose()?;
                Ok((name, argument))
            }) else {
                return ResultCode::NOMEM.0;
            };
            let mut pragma = PragmaFileControl {
                name,
                argument,
                result: None,
            };
            let result = db.file_control(
                &mut state.runtime,
                schema,
                FileControlRequest::Vfs(FileControl::Custom {
                    opcode: op,
                    argument: &mut pragma,
                }),
            );
            if let Some(text) = pragma.result {
                let output = alloc_string(&text);
                unsafe { arg.cast::<*mut c_char>().write(output) };
                if output.is_null() {
                    return ResultCode::NOMEM.0;
                }
            }
            return code(result);
        }
        SQLITE_FCNTL_RESERVE_BYTES => {
            FileControlRequest::ReserveBytes(unsafe { &mut *arg.cast::<c_int>() })
        }
        SQLITE_FCNTL_RESET_CACHE => FileControlRequest::ResetCache,
        vfs::os::SQLITE_FCNTL_DB_UNCHANGED => FileControlRequest::Vfs(FileControl::DbUnchanged),
        _ => FileControlRequest::Vfs(FileControl::Custom {
            opcode: op,
            argument: &mut raw_arg,
        }),
    };
    let result = db.file_control(&mut state.runtime, schema, request);
    if result.is_ok() {
        unsafe {
            match op {
                SQLITE_FCNTL_LOCKSTATE => arg.cast::<c_int>().write(lock as c_int),
                SQLITE_FCNTL_LAST_ERRNO | SQLITE_FCNTL_EXTERNAL_READER | SQLITE_FCNTL_HAS_MOVED => {
                    arg.cast::<c_int>().write(output_int);
                }
                SQLITE_FCNTL_DATA_VERSION => arg.cast::<c_uint>().write(version),
                SQLITE_FCNTL_VFS_POINTER => {
                    let Some(vfs) = vfs else { return ResultCode::NOTFOUND.0 };
                    match c_vfs::c_record(vfs) {
                        Ok(vfs) => arg.cast::<*mut sqlite3_vfs>().write(vfs),
                        Err(error) => return error.code.0,
                    }
                }
                SQLITE_FCNTL_GET_LOCKPROXYFILE => {
                    let output = match db.lock_proxy_path(path.as_deref()) {
                        Ok(output) => output,
                        Err(error) => return error.code.0,
                    };
                    arg.cast::<*const c_char>().write(output);
                }
                SQLITE_FCNTL_VFSNAME | SQLITE_FCNTL_TEMPFILENAME => {
                    let bytes = path
                        .as_deref()
                        .map_or(name.as_slice(), |p| p.as_os_str().as_bytes());
                    let output = alloc_string(bytes);
                    arg.cast::<*mut c_char>().write(output);
                    if output.is_null() {
                        return ResultCode::NOMEM.0;
                    }
                }
                _ => {}
            }
        }
    }
    code(result)
}

const _: fn() = || {
    fn check<T: Send + Sync>() {}
    check::<Handle>();
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exec::sqlite3_exec;
    use crate::sqlite3::{
        SQLITE_DBSTATUS_CACHE_USED, SQLITE_DBSTATUS_CACHE_USED_SHARED, SQLITE_DBSTATUS_DEFERRED_FKS,
        SQLITE_DBSTATUS_MAX, SQLITE_ERROR, SQLITE_OK,
    };
    use crate::sqlite3ext::SQLITE3_APIS;
    use std::ffi::CStr;

    #[test]
    fn db_status_slots_report_live_pager_and_deferred_foreign_keys() {
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let status = SQLITE3_APIS.db_status.unwrap();
            let status64 = SQLITE3_APIS.db_status64.unwrap();
            let exec = |sql: &CStr| {
                assert_eq!(
                    sqlite3_exec(db, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut()),
                    SQLITE_OK
                );
            };
            exec(c"PRAGMA foreign_keys=ON;
                CREATE TABLE parent(id INTEGER PRIMARY KEY);
                CREATE TABLE child(pid REFERENCES parent DEFERRABLE INITIALLY DEFERRED);
                BEGIN; INSERT INTO child VALUES(42);");
            let (mut current, mut peak) = (-1, -1);
            let (mut wide, mut wide_peak) = (-1, -1);
            assert_eq!(status(db, SQLITE_DBSTATUS_DEFERRED_FKS, &mut current, &mut peak, 0), SQLITE_OK);
            assert_eq!((current, peak), (1, 0));
            assert_eq!(status64(db, SQLITE_DBSTATUS_CACHE_USED, &mut wide, &mut wide_peak, 0), SQLITE_OK);
            assert!(wide > 0);
            assert_eq!(wide_peak, 0);
            assert_eq!(status(db, SQLITE_DBSTATUS_CACHE_USED_SHARED, &mut current, &mut peak, 0), SQLITE_OK);
            assert_eq!((i64::from(current), i64::from(peak)), (wide, wide_peak));
            assert_eq!(status64(db, SQLITE_DBSTATUS_MAX + 1, &mut wide, &mut wide_peak, 1), SQLITE_ERROR);
            assert_eq!((wide, wide_peak), (i64::from(current), 0));
            exec(c"INSERT INTO parent VALUES(42); COMMIT;");
            assert_eq!(status64(db, SQLITE_DBSTATUS_DEFERRED_FKS, &mut wide, &mut wide_peak, 0), SQLITE_OK);
            assert_eq!((wide, wide_peak), (0, 0));
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
    }
}
