//! C connection ownership and connection-level entry points.

use crate::library::{c_bytes, code, initialize_platform, log, misuse, sqlite3_errstr};
use crate::sqlite3::{
    sqlite3, SQLITE_FCNTL_DATA_VERSION, SQLITE_FCNTL_LAST_ERRNO, SQLITE_FCNTL_LOCKSTATE,
    SQLITE_FCNTL_MMAP_SIZE, SQLITE_FCNTL_RESERVE_BYTES, SQLITE_FCNTL_RESET_CACHE,
    SQLITE_FCNTL_SIZE_LIMIT,
};
use core::mutex::{MutexGuard as AdmissionGuard, MutexHandle};
use core::sqliteint::{InterruptFlag, ResultCode};
use engine::main::part_01 as main;
use engine::main::part_02::{self, FileControlRequest};
use engine::{ConnectionRuntime, RuntimeOpenOutcome};
use std::ffi::{c_char, c_int, c_uint, c_void};
use std::ops::{Deref, DerefMut};
use std::ptr;
use std::sync::{Arc, Mutex, MutexGuard};
use vfs::os::{FileControl, LockLevel};

pub(super) struct Handle {
    state: Mutex<State>,
    admission: Option<MutexHandle>,
    interrupt: Arc<InterruptFlag>,
    changes: main::ChangeCount,
}

pub(super) struct State {
    pub(super) runtime: ConnectionRuntime,
    pub(super) hooks: crate::hooks::HookArgs,
    error_message: Vec<u8>,
}

pub(super) struct LockedState<'a> {
    state: MutexGuard<'a, State>,
    _admission: Option<AdmissionGuard<'a>>,
}

impl Deref for LockedState<'_> {
    type Target = State;

    fn deref(&self) -> &State {
        &self.state
    }
}

impl DerefMut for LockedState<'_> {
    fn deref_mut(&mut self) -> &mut State {
        &mut self.state
    }
}

impl Handle {
    /// A non-null pointer must be a live handle originally returned to C.
    pub(super) unsafe fn get<'a>(db: *mut sqlite3) -> Option<&'a Self> {
        unsafe { db.cast::<Self>().as_ref() }
    }

    pub(super) fn admit(&self) -> Option<AdmissionGuard<'_>> {
        self.admission.as_ref().map(MutexHandle::lock)
    }

    pub(super) fn lock(&self) -> LockedState<'_> {
        let admission = self.admit();
        LockedState {
            state: self.state.lock().expect("C connection state"),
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
}

fn opened(open: impl FnOnce() -> RuntimeOpenOutcome) -> (c_int, *mut sqlite3) {
    if let Err(error) = initialize_platform() {
        log(error.code, error.message_bytes());
        return (error.code.0, ptr::null_mut());
    }
    let out = open();
    let db = out.connection.map_or(ptr::null_mut(), |runtime| {
        let interrupt = Arc::clone(&runtime.connection().interrupt);
        let admission = main::sqlite3_db_mutex(runtime.connection()).cloned();
        let changes = runtime.connection().changes.clone();
        Arc::into_raw(Arc::new(Handle {
            state: Mutex::new(State {
                runtime,
                hooks: Default::default(),
                error_message: Vec::new(),
            }),
            admission,
            interrupt,
            changes,
        }))
        .cast_mut()
        .cast()
    });
    (out.code.0, db)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_open(filename: *const c_char, db: *mut *mut sqlite3) -> c_int {
    if db.is_null() {
        return misuse("open requires a connection output pointer");
    }
    let (rc, handle) = opened(|| ConnectionRuntime::open(unsafe { c_bytes(filename) }));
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
    let (rc, handle) = opened(|| {
        ConnectionRuntime::open_v2(unsafe { c_bytes(filename) }, flags as u32, unsafe {
            c_bytes(vfs)
        })
    });
    unsafe { db.write(handle) };
    rc
}

unsafe fn close(db: *mut sqlite3, deferred: bool) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return ResultCode::OK.0;
    };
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
                Some(handle) => main::$name(Some(handle.lock().runtime.connection()))$($field)*,
                None => main::$name(None)$($field)*,
            }
        }
    };
}

error_api!(sqlite3_errcode.0);
error_api!(sqlite3_extended_errcode.0);
error_api!(sqlite3_error_offset);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_errmsg(db: *mut sqlite3) -> *const c_char {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        return sqlite3_errstr(ResultCode::NOMEM.0);
    };
    let mut state = handle.lock();
    let State {
        runtime,
        error_message,
        ..
    } = &mut *state;
    let connection = runtime.connection();
    let rc = main::sqlite3_extended_errcode(Some(connection));
    let message = main::sqlite3_errmsg(Some(connection));
    if message == main::sqlite3_errstr(rc).as_bytes() {
        return sqlite3_errstr(rc.0);
    }
    if error_message.strip_suffix(&[0]) != Some(message) {
        error_message.clear();
        if error_message.try_reserve_exact(message.len() + 1).is_err() {
            main::sqlite3_set_errmsg(runtime.connection_mut(), ResultCode::NOMEM, None);
            return sqlite3_errstr(ResultCode::NOMEM.0);
        }
        error_message.extend_from_slice(message);
        error_message.push(0);
    }
    error_message.as_ptr().cast()
}

macro_rules! counter_api {
    ($name:ident, $output:ty) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(db: *mut sqlite3) -> $output {
            let Some(handle) = (unsafe { Handle::get(db) }) else {
                misuse("connection counter requires a connection");
                return 0;
            };
            main::$name(handle.lock().runtime.connection())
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

counter_api!(sqlite3_total_changes, c_int);
counter_api!(sqlite3_total_changes64, i64);
counter_api!(sqlite3_last_insert_rowid, i64);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_limit(db: *mut sqlite3, limit: c_int, value: c_int) -> c_int {
    let Some(handle) = (unsafe { Handle::get(db) }) else {
        misuse("limit requires a connection");
        return -1;
    };
    main::sqlite3_limit(handle.lock().runtime.connection_mut(), limit, value)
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
pub unsafe extern "C" fn sqlite3_interrupt(db: *mut sqlite3) {
    if let Some(handle) = unsafe { Handle::get(db) } {
        main::sqlite3_interrupt(&handle.interrupt);
    }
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
pub unsafe extern "C" fn sqlite3_file_control(
    db: *mut sqlite3,
    schema: *const c_char,
    op: c_int,
    arg: *mut c_void,
) -> c_int {
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("file_control requires a connection");
    };
    let mut state = db.lock();
    let connection = state.runtime.connection_mut();
    let schema = unsafe { c_bytes(schema) };
    if matches!(
        op,
        SQLITE_FCNTL_LOCKSTATE
            | SQLITE_FCNTL_LAST_ERRNO
            | SQLITE_FCNTL_MMAP_SIZE
            | SQLITE_FCNTL_DATA_VERSION
            | SQLITE_FCNTL_SIZE_LIMIT
            | SQLITE_FCNTL_RESERVE_BYTES
    ) && arg.is_null()
    {
        return misuse("file_control requires an argument for this operation");
    }
    let mut lock = LockLevel::None;
    let mut version = 0;
    let mut errno = 0;
    let request = match op {
        SQLITE_FCNTL_LOCKSTATE => FileControlRequest::Vfs(FileControl::LockState(&mut lock)),
        SQLITE_FCNTL_LAST_ERRNO => FileControlRequest::Vfs(FileControl::LastErrno(&mut errno)),
        SQLITE_FCNTL_MMAP_SIZE => {
            FileControlRequest::Vfs(FileControl::MmapSize(unsafe { &mut *arg.cast::<i64>() }))
        }
        SQLITE_FCNTL_DATA_VERSION => FileControlRequest::DataVersion(&mut version),
        SQLITE_FCNTL_SIZE_LIMIT => FileControlRequest::Vfs(FileControl::Custom {
            opcode: op,
            argument: unsafe { &mut *arg.cast::<i64>() },
        }),
        SQLITE_FCNTL_RESERVE_BYTES => {
            FileControlRequest::ReserveBytes(unsafe { &mut *arg.cast::<c_int>() })
        }
        SQLITE_FCNTL_RESET_CACHE => FileControlRequest::ResetCache,
        _ => return ResultCode::NOTFOUND.0,
    };
    let result = part_02::sqlite3_file_control(connection, schema, request);
    if result.is_ok() {
        unsafe {
            match op {
                SQLITE_FCNTL_LOCKSTATE => arg.cast::<c_int>().write(lock as c_int),
                SQLITE_FCNTL_LAST_ERRNO => arg.cast::<c_int>().write(errno),
                SQLITE_FCNTL_DATA_VERSION => arg.cast::<c_uint>().write(version),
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
