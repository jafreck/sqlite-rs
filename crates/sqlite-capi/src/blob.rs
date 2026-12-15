use crate::connection::Handle;
use crate::library::{c_bytes, code, misuse};
use crate::sqlite3::{sqlite3, sqlite3_blob, SQLITE_OK};
use engine::vdbeblob::{self, Incrblob};
use std::ffi::{c_char, c_int, c_void};
use std::sync::{Arc, Mutex};
use std::{ptr, slice};

struct Blob {
    db: Arc<Handle>,
    value: Mutex<Option<Incrblob>>,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_blob_open(
    db: *mut sqlite3,
    schema: *const c_char,
    table: *const c_char,
    column: *const c_char,
    rowid: i64,
    flags: c_int,
    out: *mut *mut sqlite3_blob,
) -> c_int {
    if out.is_null() {
        return misuse("blob_open requires an output pointer");
    }
    unsafe { out.write(ptr::null_mut()) };
    let (Some(handle), Some(table), Some(column)) =
        (unsafe { (Handle::get(db), c_bytes(table), c_bytes(column)) })
    else {
        return misuse("blob_open requires a connection, table, and column");
    };
    let schema = unsafe { c_bytes(schema) };
    let mut state = handle.lock();
    match vdbeblob::sqlite3_blob_open(&mut *state.runtime, schema, table, column, rowid, flags) {
        Ok(blob) => {
            let blob = Box::new(Blob {
                db: unsafe { Handle::retain(db) },
                value: Mutex::new(Some(blob)),
            });
            unsafe { out.write(Box::into_raw(blob).cast()) };
            SQLITE_OK
        }
        Err(error) => error.code.0,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_blob_close(blob: *mut sqlite3_blob) -> c_int {
    if blob.is_null() {
        return SQLITE_OK;
    }
    let blob = unsafe { Box::from_raw(blob.cast::<Blob>()) };
    let mut state = blob.db.lock();
    let mut value = blob.value.lock().expect("C BLOB state");
    code(vdbeblob::sqlite3_blob_close(&mut *state.runtime, &mut value))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_blob_bytes(blob: *mut sqlite3_blob) -> c_int {
    unsafe { blob.cast::<Blob>().as_ref() }.map_or(0, |blob| {
        let _admission = blob.db.admit();
        let value = blob.value.lock().expect("C BLOB state");
        vdbeblob::sqlite3_blob_bytes(value.as_ref())
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_blob_reopen(blob: *mut sqlite3_blob, rowid: i64) -> c_int {
    let Some(blob) = (unsafe { blob.cast::<Blob>().as_ref() }) else {
        return misuse("blob_reopen requires a BLOB handle");
    };
    let mut state = blob.db.lock();
    let mut value = blob.value.lock().expect("C BLOB state");
    code(vdbeblob::sqlite3_blob_reopen(
        &mut *state.runtime,
        value.as_mut(),
        rowid,
    ))
}

fn buffer_len(value: Option<&Incrblob>, size: c_int, offset: c_int) -> usize {
    if size > 0
        && offset >= 0
        && i64::from(offset) + i64::from(size) <= i64::from(vdbeblob::sqlite3_blob_bytes(value))
    {
        size as usize
    } else {
        0
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_blob_read(
    blob: *mut sqlite3_blob,
    out: *mut c_void,
    size: c_int,
    offset: c_int,
) -> c_int {
    let Some(blob) = (unsafe { blob.cast::<Blob>().as_ref() }) else {
        return misuse("blob_read requires a BLOB handle");
    };
    let mut state = blob.db.lock();
    let mut value = blob.value.lock().expect("C BLOB state");
    let len = buffer_len(value.as_ref(), size, offset);
    let out = if len == 0 {
        &mut []
    } else if out.is_null() {
        return misuse("blob_read requires a destination buffer");
    } else {
        unsafe { slice::from_raw_parts_mut(out.cast(), len) }
    };
    code(vdbeblob::sqlite3_blob_read(
        &mut *state.runtime,
        value.as_mut(),
        out,
        size,
        offset,
    ))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_blob_write(
    blob: *mut sqlite3_blob,
    data: *const c_void,
    size: c_int,
    offset: c_int,
) -> c_int {
    let Some(blob) = (unsafe { blob.cast::<Blob>().as_ref() }) else {
        return misuse("blob_write requires a BLOB handle");
    };
    let mut state = blob.db.lock();
    let mut value = blob.value.lock().expect("C BLOB state");
    let len = buffer_len(value.as_ref(), size, offset);
    let data = if len == 0 {
        &[]
    } else if data.is_null() {
        return misuse("blob_write requires a source buffer");
    } else {
        unsafe { slice::from_raw_parts(data.cast(), len) }
    };
    code(vdbeblob::sqlite3_blob_write(
        &mut *state.runtime,
        value.as_mut(),
        data,
        size,
        offset,
    ))
}
