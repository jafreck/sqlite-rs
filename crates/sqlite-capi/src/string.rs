//! The C string builder owns a writable SQLite allocation until it is detached.

use crate::connection::Handle;
use crate::functions::{
    sqlite3_result_error_code, sqlite3_result_error_nomem, sqlite3_result_error_toobig,
    sqlite3_result_text,
};
use crate::library::{c_bytes, sqlite3_free, sqlite3_malloc64, sqlite3_msize, sqlite3_realloc64};
use crate::sqlite3::{
    sqlite3, sqlite3_context, sqlite3_destructor_type, sqlite3_str, SQLITE_COPY, SQLITE_FINISH,
    SQLITE_NOMEM, SQLITE_OK, SQLITE_TOOBIG, SQLITE_TRANSIENT,
};
use core::printf::{self, PrintfArg};
use core::sqliteint::{ResultCode, StrAccum};
use core::sqlitelimit::SQLITE_MAX_LENGTH;
use std::ffi::{c_char, c_int};
use std::ptr;

struct Builder {
    text: *mut c_char,
    len: usize,
    capacity: usize,
    limit: usize,
    error: c_int,
}

static OOM: u8 = 0;

fn oom() -> *mut sqlite3_str {
    ptr::from_ref(&OOM).cast_mut().cast()
}

unsafe fn builder<'a>(string: *mut sqlite3_str) -> Option<&'a mut Builder> {
    if string == oom() {
        None
    } else {
        unsafe { string.cast::<Builder>().as_mut() }
    }
}

impl Builder {
    fn detach(&mut self) -> *mut c_char {
        self.len = 0;
        self.capacity = 0;
        std::mem::replace(&mut self.text, ptr::null_mut())
    }

    fn reset(&mut self) {
        unsafe { sqlite3_free(self.detach().cast()) };
    }

    fn fail(&mut self, error: c_int) {
        self.reset();
        self.error = error;
    }

    fn append(&mut self, count: usize, fill: impl FnOnce(*mut c_char)) {
        if count == 0 || self.error != SQLITE_OK {
            return;
        }
        let Some(needed) = self.len.checked_add(count).and_then(|len| len.checked_add(1)) else {
            self.fail(SQLITE_TOOBIG);
            return;
        };
        let len = needed - 1;
        if needed > self.capacity {
            if needed > self.limit {
                self.fail(SQLITE_TOOBIG);
                return;
            }
            let size = needed
                + if needed + self.len <= self.limit {
                    self.len
                } else {
                    0
                };
            let text = unsafe { sqlite3_realloc64(self.text.cast(), size as u64) };
            if text.is_null() {
                self.fail(SQLITE_NOMEM);
                return;
            }
            self.text = text.cast();
            self.capacity = unsafe { sqlite3_msize(text) } as usize;
        }
        fill(unsafe { self.text.add(self.len) });
        unsafe { self.text.add(len).write(0) };
        self.len = len;
    }

    fn append_bytes(&mut self, bytes: &[u8]) {
        self.append(bytes.len(), |out| unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), out.cast(), bytes.len());
        });
    }
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_new(db: *mut sqlite3) -> *mut sqlite3_str {
    let limit = unsafe { Handle::get(db) }.map_or(SQLITE_MAX_LENGTH as usize, Handle::length_limit);
    let storage = sqlite3_malloc64(size_of::<Builder>() as u64).cast::<Builder>();
    if storage.is_null() {
        return oom();
    }
    unsafe {
        storage.write(Builder {
            text: ptr::null_mut(),
            len: 0,
            capacity: 0,
            limit,
            error: SQLITE_OK,
        });
    }
    storage.cast()
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_finish(string: *mut sqlite3_str) -> *mut c_char {
    let Some(state) = (unsafe { builder(string) }) else {
        return ptr::null_mut();
    };
    if !state.text.is_null() {
        unsafe { state.text.add(state.len).write(0) };
    }
    let output = state.detach();
    unsafe { sqlite3_free(string.cast()) };
    output
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_append(
    string: *mut sqlite3_str,
    text: *const c_char,
    count: c_int,
) {
    if count > 0 {
        if text.is_null() {
            crate::library::misuse("str_append requires text for a nonzero length");
            return;
        }
        if let Some(state) = unsafe { builder(string) } {
            state.append(count as usize, |out| unsafe {
                ptr::copy_nonoverlapping(text, out, count as usize)
            });
        }
    }
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_appendall(
    string: *mut sqlite3_str,
    text: *const c_char,
) {
    if let Some(text) = unsafe { c_bytes(text) } {
        unsafe {
            sqlite3_str_append(
                string,
                text.as_ptr().cast(),
                (text.len() & 0x3fff_ffff) as c_int,
            )
        };
    }
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_appendchar(
    string: *mut sqlite3_str,
    count: c_int,
    ch: c_char,
) {
    if let (Some(state), Ok(count)) = (unsafe { builder(string) }, usize::try_from(count)) {
        state.append(count, |out| unsafe {
            ptr::write_bytes(out, ch as u8, count)
        });
    }
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_reset(string: *mut sqlite3_str) {
    if let Some(state) = unsafe { builder(string) } {
        state.reset();
    }
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_errcode(string: *mut sqlite3_str) -> c_int {
    unsafe { builder(string) }.map_or(SQLITE_NOMEM, |state| state.error)
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_length(string: *mut sqlite3_str) -> c_int {
    unsafe { builder(string) }.map_or(0, |state| state.len as c_int)
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_value(string: *mut sqlite3_str) -> *mut c_char {
    unsafe { builder(string) }
        .filter(|state| state.len != 0)
        .map_or(ptr::null_mut(), |state| {
            unsafe { state.text.add(state.len).write(0) };
            state.text
        })
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_truncate(string: *mut sqlite3_str, len: c_int) {
    if let (Some(state), Ok(len)) = (unsafe { builder(string) }, usize::try_from(len)) {
        if len < state.len {
            state.len = len;
            unsafe { state.text.add(len).write(0) };
        }
    }
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_str_free(string: *mut sqlite3_str) {
    unsafe { sqlite3_free(sqlite3_str_finish(string).cast()) };
}

pub(super) unsafe fn append_format(
    string: *mut sqlite3_str,
    format: &[u8],
    arguments: &[PrintfArg<'_>],
) {
    let mut state = unsafe { builder(string) };
    let mut accumulator = match state.as_deref() {
        Some(state) if state.error == SQLITE_OK => {
            StrAccum::new(state.limit.max(state.capacity) as u32, 0)
        }
        Some(state) => StrAccum::failed(ResultCode(state.error)),
        None => StrAccum::failed(ResultCode::NOMEM),
    };
    let result =
        printf::sqlite3_str_appendf(&mut accumulator, format, arguments, &mut Default::default());
    if let Some(state) = state.as_mut().filter(|state| state.error == SQLITE_OK) {
        match result {
            Ok(()) => state.append_bytes(accumulator.text()),
            Err(error) => state.fail(error.code.0),
        }
    }
}

pub(super) unsafe fn fail_format(string: *mut sqlite3_str, code: ResultCode) {
    if let Some(state) = unsafe { builder(string) }.filter(|state| state.error == SQLITE_OK) {
        state.fail(code.0);
    }
}

pub(super) unsafe fn append_bytes(string: *mut sqlite3_str, bytes: &[u8]) {
    if let Some(state) = unsafe { builder(string) } {
        state.append_bytes(bytes);
    }
}

#[unsafe(no_mangle)]
pub(super) unsafe extern "C" fn sqlite3_result_str(
    ctx: *mut sqlite3_context,
    string: *mut sqlite3_str,
    ownership: c_int,
) {
    unsafe {
        match builder(string) {
            None => sqlite3_result_error_nomem(ctx),
            Some(state) if state.error == SQLITE_NOMEM => sqlite3_result_error_nomem(ctx),
            Some(state) if state.error == SQLITE_TOOBIG => sqlite3_result_error_toobig(ctx),
            Some(state) if state.error != SQLITE_OK => sqlite3_result_error_code(ctx, state.error),
            Some(state) if state.len == 0 => {
                state.reset();
                sqlite3_result_text(ctx, c"".as_ptr(), 0, SQLITE_TRANSIENT);
            }
            Some(state) if ownership == SQLITE_COPY => {
                sqlite3_result_text(ctx, state.text, state.len as c_int, SQLITE_TRANSIENT);
            }
            Some(state) => {
                let len = state.len as c_int;
                let text = state.detach();
                sqlite3_result_text(
                    ctx,
                    text,
                    len,
                    sqlite3_destructor_type::from_callback(sqlite3_free),
                );
            }
        }
        if ownership == SQLITE_FINISH {
            sqlite3_str_free(string);
        }
    }
}
