use crate::connection::{Handle, LockedState};
use crate::library::{c_bytes, code, misuse};
use crate::sqlite3::{sqlite3, sqlite3_backup, SQLITE_DONE, SQLITE_OK};
use core::sqliteint::ResultCode;
use engine::main::part_01::{sqlite3_set_errmsg, ConnectionBackup};
use std::ffi::{c_char, c_int};
use std::ptr;
use std::sync::{Arc, Mutex};
use storage::backup::BackupStep;

struct Endpoints {
    dest: Arc<Handle>,
    source: Arc<Handle>,
}

impl Endpoints {
    fn lock(&self) -> (LockedState<'_>, LockedState<'_>) {
        // Use the same order for every C handle pair.
        if Arc::as_ptr(&self.dest) < Arc::as_ptr(&self.source) {
            (self.dest.lock(), self.source.lock())
        } else {
            let source = self.source.lock();
            (self.dest.lock(), source)
        }
    }
}

struct HandleBackup {
    endpoints: Endpoints,
    backup: Mutex<Option<ConnectionBackup>>,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_backup_init(
    dest: *mut sqlite3,
    dest_name: *const c_char,
    source: *mut sqlite3,
    source_name: *const c_char,
) -> *mut sqlite3_backup {
    if dest.is_null() || source.is_null() {
        misuse("backup_init requires two connections");
        return ptr::null_mut();
    }
    if ptr::eq(dest, source) {
        let db = unsafe { Handle::get(dest) }.expect("non-null destination");
        sqlite3_set_errmsg(
            db.lock().runtime.connection_mut(),
            ResultCode::ERROR,
            Some(b"source and destination must be distinct"),
        );
        return ptr::null_mut();
    }
    let endpoints = Endpoints {
        dest: unsafe { Handle::retain(dest) },
        source: unsafe { Handle::retain(source) },
    };
    let backup = {
        let (mut dest, mut source) = endpoints.lock();
        ConnectionBackup::init(
            dest.runtime.connection_mut(),
            unsafe { c_bytes(dest_name) }.unwrap_or_default(),
            source.runtime.connection_mut(),
            unsafe { c_bytes(source_name) }.unwrap_or_default(),
        )
    };
    match backup {
        Ok(backup) => Box::into_raw(Box::new(HandleBackup {
            endpoints,
            backup: Mutex::new(Some(backup)),
        }))
        .cast(),
        // The native API publishes initialization errors on the destination.
        Err(_) => ptr::null_mut(),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_backup_step(backup: *mut sqlite3_backup, pages: c_int) -> c_int {
    let Some(handle) = (unsafe { backup.cast::<HandleBackup>().as_ref() }) else {
        return misuse("backup_step requires a backup");
    };
    let (mut dest, mut source) = handle.endpoints.lock();
    let mut backup = handle.backup.lock().expect("C backup state");
    match dest.runtime.backup_step(
        &mut source.runtime,
        backup.as_mut().expect("live backup"),
        pages,
    ) {
        Ok(BackupStep::More) => SQLITE_OK,
        Ok(BackupStep::Done) => SQLITE_DONE,
        Err(error) => error.code.0,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_backup_finish(backup: *mut sqlite3_backup) -> c_int {
    let ptr = backup.cast::<HandleBackup>();
    let Some(handle) = (unsafe { ptr.as_ref() }) else {
        return SQLITE_OK;
    };
    let (result, finished) = {
        let (mut dest, mut source) = handle.endpoints.lock();
        let mut backup = handle.backup.lock().expect("C backup state");
        let result = dest.runtime.backup_finish(&mut source.runtime, &mut backup);
        (result, backup.is_none())
    };
    if finished {
        drop(unsafe { Box::from_raw(ptr) });
    }
    code(result)
}

macro_rules! counter {
    ($api:ident, $read:ident) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $api(backup: *mut sqlite3_backup) -> c_int {
            let Some(handle) = (unsafe { backup.cast::<HandleBackup>().as_ref() }) else {
                misuse("backup counter requires a backup");
                return 0;
            };
            handle
                .backup
                .lock()
                .expect("C backup state")
                .as_ref()
                .expect("live backup")
                .$read() as c_int
        }
    };
}

counter!(sqlite3_backup_remaining, remaining);
counter!(sqlite3_backup_pagecount, pagecount);
