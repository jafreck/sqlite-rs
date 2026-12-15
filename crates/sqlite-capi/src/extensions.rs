//! Foreign extension entry points. The engine owns authorization and library
//! lifetime; only the C adapter converts symbols and supplies the thunk table.

use crate::connection::{with_callback_runtime, Handle};
use crate::library::{
    alloc_string, c_bytes, log, misuse, sqlite3_free, sqlite3_initialize, CallbackArg,
};
use crate::sqlite3::{sqlite3, sqlite3_syscall_ptr, SQLITE_OK_LOAD_PERMANENTLY};
use crate::sqlite3ext::{sqlite3_api_routines, sqlite3_loadext_entry, SQLITE3_APIS};
use core::sqliteint::{DbError, DbResult, ResultCode};
use engine::loadext::{ExtensionCompletion, ExtensionEntry, ExtensionLifetime, PendingExtension};
use engine::ConnectionRuntime;
use std::any::Any;
use std::cell::Cell;
use std::ffi::{c_char, c_int, c_void, CString};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::ptr::{self, NonNull};
use std::sync::{Mutex, OnceLock};
use vfs::os::ExtensionLibrary;
use vfs::os_unix::part_02::{install_builtin_extension_loader, ExtensionLoader};

type Entry =
    unsafe extern "C" fn(*mut sqlite3, *mut *mut c_char, *const sqlite3_api_routines) -> c_int;

static AUTO_EXTENSIONS: Mutex<Vec<Entry>> = Mutex::new(Vec::new());

pub(super) fn run_auto_extensions(db: *mut sqlite3) -> DbResult<()> {
    for index in 0.. {
        let entry = AUTO_EXTENSIONS
            .lock()
            .expect("auto extension registry")
            .get(index)
            .copied();
        let Some(entry) = entry else { break };
        let (code, message) = invoke(entry, db);
        if code != ResultCode::OK {
            return Err(entry_error(code, message)?);
        }
    }
    Ok(())
}

pub(super) fn clear_auto_extensions() {
    *AUTO_EXTENSIONS.lock().expect("auto extension registry") = Vec::new();
}

fn cast_entry(entry: sqlite3_syscall_ptr) -> sqlite3_loadext_entry {
    // The public C API uses an erased function type for this exact signature.
    entry.map(|entry| unsafe { std::mem::transmute::<unsafe extern "C" fn(), Entry>(entry) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_auto_extension(entry: sqlite3_syscall_ptr) -> c_int {
    let Some(entry) = cast_entry(entry) else {
        return misuse("auto_extension requires an entry point");
    };
    let rc = sqlite3_initialize();
    if rc != ResultCode::OK.0 {
        return rc;
    }
    let mut entries = AUTO_EXTENSIONS.lock().expect("auto extension registry");
    if !entries
        .iter()
        .any(|&other| std::ptr::fn_addr_eq(entry, other))
    {
        if entries.try_reserve(1).is_err() {
            return ResultCode::NOMEM.0;
        }
        entries.push(entry);
    }
    ResultCode::OK.0
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_cancel_auto_extension(entry: sqlite3_syscall_ptr) -> c_int {
    let Some(entry) = cast_entry(entry) else {
        return 0;
    };
    let mut entries = AUTO_EXTENSIONS.lock().expect("auto extension registry");
    let Some(index) = entries
        .iter()
        .position(|&other| std::ptr::fn_addr_eq(entry, other))
    else {
        return 0;
    };
    entries.swap_remove(index);
    1
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_reset_auto_extension() {
    clear_auto_extensions();
    engine::loadext::sqlite3_reset_auto_extension();
}

struct EntryMessage(*mut c_char);

impl Drop for EntryMessage {
    fn drop(&mut self) {
        unsafe { sqlite3_free(self.0.cast()) };
    }
}

fn invoke(entry: Entry, db: *mut sqlite3) -> (ResultCode, EntryMessage) {
    let mut message = EntryMessage(ptr::null_mut());
    let rc = unsafe { entry(db, &mut message.0, &SQLITE3_APIS) };
    (ResultCode(rc), message)
}

fn entry_error(code: ResultCode, message: EntryMessage) -> DbResult<DbError> {
    let Some(message) = (unsafe { c_bytes(message.0) }) else {
        return Ok(DbError::new(code, ""));
    };
    let mut text = Vec::new();
    text.try_reserve_exact(message.len())?;
    text.extend_from_slice(message);
    Ok(DbError::from_bytes(code, text))
}

thread_local! {
    static LOADING_DB: Cell<*mut sqlite3> = const { Cell::new(ptr::null_mut()) };
}

fn initialize_extension(db: *mut sqlite3, pending: PendingExtension) -> ExtensionCompletion {
    struct Restore(*mut sqlite3);
    impl Drop for Restore {
        fn drop(&mut self) {
            LOADING_DB.set(self.0);
        }
    }
    let _restore = Restore(LOADING_DB.replace(db));
    pending.initialize()
}

pub(super) fn set_sql_extension_invoker(db: *mut sqlite3, runtime: &mut ConnectionRuntime) {
    let db = CallbackArg(db.cast());
    runtime.set_scoped_extension_invoker(move |runtime, pending| {
        let db = db.get().cast();
        unsafe { with_callback_runtime(db, runtime, || initialize_extension(db, pending)) }
    });
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_load_extension(
    db: *mut sqlite3,
    file: *const c_char,
    entry: *const c_char,
    error: *mut *mut c_char,
) -> c_int {
    if !error.is_null() {
        unsafe { error.write(ptr::null_mut()) };
    }
    let (Some(handle), Some(file)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(file) }) else {
        return misuse("load_extension requires a connection and filename");
    };
    // Hold admission, but not the runtime data guard, while the extension
    // calls back into the connection. Retain the allocation across the callback.
    let _retained = unsafe { Handle::retain(db) };
    let _admission = handle.admit();
    let pending = handle
        .lock()
        .runtime
        .begin_extension_load(file, unsafe { c_bytes(entry) });
    let result = pending.and_then(|pending| {
        let completed = initialize_extension(db, pending);
        handle.lock().runtime.finish_extension_load(completed)
    });
    match result {
        Ok(()) => ResultCode::OK.0,
        Err(failure) => {
            if !error.is_null() {
                unsafe { error.write(alloc_string(failure.message_bytes())) };
            }
            failure.code.0
        }
    }
}

#[cfg_attr(target_os = "linux", link(name = "dl"))]
unsafe extern "C" {
    fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
    fn dlclose(handle: *mut c_void) -> c_int;
}

struct Loader;

struct Library(NonNull<c_void>);

// The OS loader handles may be moved between threads and are never dereferenced.
unsafe impl Send for Library {}

fn loader_error(fallback: &'static str) -> DbError {
    let Some(message) = (unsafe { c_bytes(dlerror()) }) else {
        return DbError::new(ResultCode::ERROR, fallback);
    };
    let mut copy = Vec::new();
    if copy.try_reserve_exact(message.len()).is_err() {
        return DbError::new(ResultCode::NOMEM, "out of memory");
    }
    copy.extend_from_slice(message);
    DbError::from_bytes(ResultCode::ERROR, copy)
}

pub(super) unsafe extern "C" fn vfs_dl_open(
    _vfs: *mut crate::sqlite3::sqlite3_vfs,
    path: *const c_char,
) -> *mut c_void {
    const RTLD_NOW: c_int = 2;
    const RTLD_GLOBAL: c_int = if cfg!(target_vendor = "apple") { 8 } else { 0x100 };
    unsafe { dlopen(path, RTLD_NOW | RTLD_GLOBAL) }
}

pub(super) unsafe extern "C" fn vfs_dl_error(
    _vfs: *mut crate::sqlite3::sqlite3_vfs,
    size: c_int,
    out: *mut c_char,
) {
    if size > 0 && !out.is_null() {
        let message = unsafe { c_bytes(dlerror()) }.unwrap_or_default();
        let count = message.len().min(size as usize - 1);
        unsafe {
            ptr::copy_nonoverlapping(message.as_ptr(), out.cast(), count);
            out.add(count).write(0);
        }
    }
}

pub(super) unsafe extern "C" fn vfs_dl_sym(
    _vfs: *mut crate::sqlite3::sqlite3_vfs,
    handle: *mut c_void,
    name: *const c_char,
) -> crate::sqlite3::sqlite3_syscall_ptr {
    let symbol = unsafe { dlsym(handle, name) };
    (!symbol.is_null()).then(|| unsafe {
        std::mem::transmute::<*mut c_void, unsafe extern "C" fn()>(symbol)
    })
}

pub(super) unsafe extern "C" fn vfs_dl_close(
    _vfs: *mut crate::sqlite3::sqlite3_vfs,
    handle: *mut c_void,
) {
    if unsafe { dlclose(handle) } != 0 {
        let error = loader_error("could not close extension library");
        log(error.code, error.message_bytes());
    }
}

pub(super) unsafe fn native_extension_entry(symbol: unsafe extern "C" fn()) -> ExtensionEntry {
    // The named symbol must be a SQLite extension initializer.
    let entry = unsafe { std::mem::transmute::<unsafe extern "C" fn(), Entry>(symbol) };
    ExtensionEntry::new_adapter(move |_| {
        let db = LOADING_DB.get();
        if db.is_null() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "missing extension connection",
            ));
        }
        let (code, message) = invoke(entry, db);
        match code.0 {
            0 => Ok(ExtensionLifetime::Connection),
            SQLITE_OK_LOAD_PERMANENTLY => Ok(ExtensionLifetime::Process),
            _ => Err(entry_error(code, message)?),
        }
    })
}

impl ExtensionLoader for Loader {
    fn open(&self, path: &Path) -> DbResult<Box<dyn ExtensionLibrary>> {
        let path = CString::new(path.as_os_str().as_bytes())
            .map_err(|_| DbError::new(ResultCode::ERROR, "invalid extension filename"))?;
        let handle = NonNull::new(unsafe { vfs_dl_open(ptr::null_mut(), path.as_ptr()) })
            .ok_or_else(|| loader_error("could not open extension library"))?;
        Ok(Box::new(Library(handle)))
    }
}

impl ExtensionLibrary for Library {
    fn symbol(&self, name: &[u8]) -> DbResult<Box<dyn Any + Send>> {
        let name = CString::new(name)
            .map_err(|_| DbError::new(ResultCode::ERROR, "invalid extension entry name"))?;
        let symbol = unsafe { vfs_dl_sym(ptr::null_mut(), self.0.as_ptr(), name.as_ptr()) }
            .ok_or_else(|| loader_error("extension entry point not found"))?;
        Ok(Box::new(unsafe { native_extension_entry(symbol) }))
    }

    fn close(self: Box<Self>) {
        drop(self);
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        unsafe { vfs_dl_close(ptr::null_mut(), self.0.as_ptr()) };
    }
}

pub(super) fn install_loader() -> DbResult<()> {
    static INSTALLED: OnceLock<DbResult<()>> = OnceLock::new();
    INSTALLED
        .get_or_init(|| install_builtin_extension_loader(std::sync::Arc::new(Loader)))
        .clone()
}
