//! Opaque public handles for native mutex admission.

use crate::library::log;
use crate::sqlite3::sqlite3_mutex;
use core::mutex::{self, MutexHandle};
use std::ffi::c_int;
use std::ptr;
use std::sync::OnceLock;

pub(super) struct CMutex {
    lock: MutexHandle,
    owned: bool,
}

impl CMutex {
    pub(super) fn borrowed(lock: MutexHandle) -> Self {
        Self { lock, owned: false }
    }

    pub(super) fn lock(&self) -> &MutexHandle {
        &self.lock
    }
}

unsafe fn get<'a>(mutex: *mut sqlite3_mutex) -> Option<&'a CMutex> {
    unsafe { mutex.cast::<CMutex>().as_ref() }
}

#[unsafe(no_mangle)]
pub extern "C" fn sqlite3_mutex_alloc(kind: c_int) -> *mut sqlite3_mutex {
    const STATIC_COUNT: usize =
        (mutex::SQLITE_MUTEX_STATIC_VFS3 - mutex::SQLITE_MUTEX_STATIC_MAIN + 1) as usize;
    static STATIC: [OnceLock<CMutex>; STATIC_COUNT] = [const { OnceLock::new() }; STATIC_COUNT];
    let static_slot = kind
        .checked_sub(mutex::SQLITE_MUTEX_STATIC_MAIN)
        .and_then(|i| STATIC.get(i as usize));
    if let Some(lock) = static_slot.and_then(OnceLock::get) {
        return ptr::from_ref(lock).cast_mut().cast();
    }
    match mutex::sqlite3_mutex_alloc(kind) {
        Ok(lock) => {
            if let Some(slot) = static_slot {
                ptr::from_ref(slot.get_or_init(|| CMutex::borrowed(lock)))
                    .cast_mut()
                    .cast()
            } else {
                Box::into_raw(Box::new(CMutex { lock, owned: true })).cast()
            }
        }
        Err(error) => {
            log(error.code, error.message_bytes());
            ptr::null_mut()
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_mutex_free(mutex: *mut sqlite3_mutex) {
    if unsafe { get(mutex) }.is_some_and(|handle| handle.owned) {
        drop(unsafe { Box::from_raw(mutex.cast::<CMutex>()) });
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_mutex_enter(mutex: *mut sqlite3_mutex) {
    mutex::sqlite3_mutex_enter(unsafe { get(mutex) }.map(CMutex::lock));
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_mutex_try(mutex: *mut sqlite3_mutex) -> c_int {
    mutex::sqlite3_mutex_try(unsafe { get(mutex) }.map(CMutex::lock)).0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_mutex_leave(mutex: *mut sqlite3_mutex) {
    mutex::sqlite3_mutex_leave(unsafe { get(mutex) }.map(CMutex::lock));
}

