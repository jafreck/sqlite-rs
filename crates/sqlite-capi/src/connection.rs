//! C connection ownership and connection-level entry points.

use crate::library::{c_bytes, misuse, sqlite3_errstr};
use crate::sqlite3::sqlite3;
use core::sqliteint::{InterruptFlag, ResultCode};
use engine::main::part_01 as main;
use engine::{ConnectionRuntime, RuntimeOpenOutcome};
use std::ffi::{c_char, c_int};
use std::ptr;
use std::sync::{Arc, Mutex, MutexGuard};

pub(super) struct Handle {
    state: Mutex<State>,
    interrupt: Arc<InterruptFlag>,
}

pub(super) struct State {
    pub(super) runtime: ConnectionRuntime,
    error_message: Vec<u8>,
}

impl Handle {
    /// A non-null pointer must be a live handle originally returned to C.
    pub(super) unsafe fn get<'a>(db: *mut sqlite3) -> Option<&'a Self> {
        unsafe { db.cast::<Self>().as_ref() }
    }

    pub(super) fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().expect("C connection admission")
    }

    /// Give a prepared statement its own reference to the database allocation.
    /// `db` must still have a live owner and have come from Arc::into_raw.
    pub(super) unsafe fn retain(db: *mut sqlite3) -> Arc<Self> {
        let ptr = db.cast::<Self>();
        unsafe {
            Arc::increment_strong_count(ptr);
            Arc::from_raw(ptr)
        }
    }
}

fn opened(out: RuntimeOpenOutcome) -> (c_int, *mut sqlite3) {
    let db = out.connection.map_or(ptr::null_mut(), |runtime| {
        let interrupt = Arc::clone(&runtime.connection().interrupt);
        Arc::into_raw(Arc::new(Handle {
            state: Mutex::new(State {
                runtime,
                error_message: Vec::new(),
            }),
            interrupt,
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
    let (rc, handle) = opened(ConnectionRuntime::open(unsafe { c_bytes(filename) }));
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
    let (rc, handle) = opened(ConnectionRuntime::open_v2(
        unsafe { c_bytes(filename) },
        flags as u32,
        unsafe { c_bytes(vfs) },
    ));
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

counter_api!(sqlite3_changes, c_int);
counter_api!(sqlite3_changes64, i64);
counter_api!(sqlite3_total_changes, c_int);
counter_api!(sqlite3_total_changes64, i64);
counter_api!(sqlite3_last_insert_rowid, i64);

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

const _: fn() = || {
    fn check<T: Send + Sync>() {}
    check::<Handle>();
};
