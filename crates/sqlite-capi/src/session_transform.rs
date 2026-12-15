//! Connection-independent session changeset transformations.

use crate::library::{code, misuse, sqlite3_malloc64};
use crate::sqlite3::{
    sqlite3_rebaser, ChangesetInput, ChangesetOutput, SQLITE_OK, SQLITE_SESSION_CONFIG_STRMSIZE,
};
use core::sqliteint::{DbError, DbResult, ResultCode};
use session::sqlite3session::part_02::{self as native, Rebaser};
use std::ffi::{c_int, c_void};
use std::{ptr, slice};

fn invalid(message: &'static str) -> DbError {
    crate::library::log(ResultCode::MISUSE, message.as_bytes());
    DbError::new(ResultCode::MISUSE, message)
}

unsafe fn input_bytes<'a>(size: c_int, data: *const c_void) -> DbResult<&'a [u8]> {
    match size {
        0 => Ok(&[]),
        1.. if !data.is_null() => Ok(unsafe { slice::from_raw_parts(data.cast(), size as usize) }),
        _ => Err(invalid("invalid changeset input buffer")),
    }
}

unsafe fn write_output(
    size: *mut c_int,
    output: *mut *mut c_void,
    transform: impl FnOnce() -> DbResult<Vec<u8>>,
) -> c_int {
    if size.is_null() || output.is_null() {
        return misuse("changeset transformation requires both output pointers");
    }
    unsafe {
        size.write(0);
        output.write(ptr::null_mut());
    }
    code((|| {
        let bytes = transform()?;
        if bytes.is_empty() {
            return Ok(());
        }
        let len = c_int::try_from(bytes.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "changeset output is too large"))?;
        let buffer = sqlite3_malloc64(len as u64);
        if buffer.is_null() {
            return Err(DbError::new(
                ResultCode::NOMEM,
                "cannot allocate changeset output",
            ));
        }
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), buffer.cast(), bytes.len());
            size.write(len);
            output.write(buffer);
        }
        Ok(())
    })())
}

fn stream_error(rc: c_int) -> DbResult<()> {
    if rc == SQLITE_OK {
        Ok(())
    } else {
        let rc = ResultCode(rc);
        Err(DbError::new(rc, engine::main::part_01::sqlite3_errstr(rc)))
    }
}

fn reader(
    callback: ChangesetInput,
    arg: *mut c_void,
) -> DbResult<impl FnMut(&mut [u8]) -> DbResult<usize>> {
    let callback =
        callback.ok_or_else(|| invalid("changeset stream requires an input callback"))?;
    Ok(move |buffer: &mut [u8]| {
        let mut size = c_int::try_from(buffer.len()).unwrap_or(c_int::MAX);
        stream_error(unsafe { callback(arg, buffer.as_mut_ptr().cast(), &mut size) })?;
        usize::try_from(size)
            .ok()
            .filter(|&size| size <= buffer.len())
            .ok_or_else(|| invalid("invalid changeset input callback length"))
    })
}

fn writer(
    callback: ChangesetOutput,
    arg: *mut c_void,
) -> DbResult<impl FnMut(&[u8]) -> DbResult<()>> {
    let callback =
        callback.ok_or_else(|| invalid("changeset stream requires an output callback"))?;
    Ok(move |buffer: &[u8]| {
        let size = c_int::try_from(buffer.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "changeset output chunk is too large"))?;
        stream_error(unsafe { callback(arg, buffer.as_ptr().cast(), size) })
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_invert(
    size: c_int,
    data: *const c_void,
    out_size: *mut c_int,
    output: *mut *mut c_void,
) -> c_int {
    unsafe {
        write_output(out_size, output, || {
            native::sqlite3changeset_invert(input_bytes(size, data)?)
        })
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_invert_strm(
    input: ChangesetInput,
    in_arg: *mut c_void,
    output: ChangesetOutput,
    out_arg: *mut c_void,
) -> c_int {
    code((|| {
        native::sqlite3changeset_invert_strm(
            &mut reader(input, in_arg)?,
            &mut writer(output, out_arg)?,
        )
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_concat(
    a_size: c_int,
    a: *mut c_void,
    b_size: c_int,
    b: *mut c_void,
    out_size: *mut c_int,
    output: *mut *mut c_void,
) -> c_int {
    unsafe {
        write_output(out_size, output, || {
            native::sqlite3changeset_concat(input_bytes(a_size, a)?, input_bytes(b_size, b)?)
        })
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_concat_strm(
    a: ChangesetInput,
    a_arg: *mut c_void,
    b: ChangesetInput,
    b_arg: *mut c_void,
    output: ChangesetOutput,
    out_arg: *mut c_void,
) -> c_int {
    code((|| {
        native::sqlite3changeset_concat_strm(
            &mut reader(a, a_arg)?,
            &mut reader(b, b_arg)?,
            &mut writer(output, out_arg)?,
        )
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_config(op: c_int, setting: *mut c_void) -> c_int {
    if op != SQLITE_SESSION_CONFIG_STRMSIZE {
        return misuse("unknown session configuration option");
    }
    let Some(setting) = (unsafe { setting.cast::<c_int>().as_mut() }) else {
        return misuse("session configuration requires an integer setting");
    };
    code(native::sqlite3session_config(op, setting))
}

unsafe fn rebaser<'a>(handle: *mut sqlite3_rebaser) -> DbResult<&'a mut Rebaser> {
    unsafe { handle.cast::<Rebaser>().as_mut() }.ok_or_else(|| invalid("missing rebaser"))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3rebaser_create(out: *mut *mut sqlite3_rebaser) -> c_int {
    let Some(out) = (unsafe { out.as_mut() }) else {
        return misuse("rebaser creation requires an output pointer");
    };
    *out = ptr::null_mut();
    code(native::sqlite3rebaser_create().map(|rebaser| {
        *out = Box::into_raw(Box::new(rebaser)).cast();
    }))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3rebaser_configure(
    handle: *mut sqlite3_rebaser,
    size: c_int,
    data: *const c_void,
) -> c_int {
    code((|| unsafe {
        native::sqlite3rebaser_configure(rebaser(handle)?, input_bytes(size, data)?)
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3rebaser_rebase(
    handle: *mut sqlite3_rebaser,
    size: c_int,
    data: *const c_void,
    out_size: *mut c_int,
    output: *mut *mut c_void,
) -> c_int {
    unsafe {
        write_output(out_size, output, || {
            native::sqlite3rebaser_rebase(rebaser(handle)?, input_bytes(size, data)?)
        })
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3rebaser_rebase_strm(
    handle: *mut sqlite3_rebaser,
    input: ChangesetInput,
    in_arg: *mut c_void,
    output: ChangesetOutput,
    out_arg: *mut c_void,
) -> c_int {
    code((|| {
        native::sqlite3rebaser_rebase_strm(
            unsafe { rebaser(handle) }?,
            &mut reader(input, in_arg)?,
            &mut writer(output, out_arg)?,
        )
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3rebaser_delete(handle: *mut sqlite3_rebaser) {
    if !handle.is_null() {
        native::sqlite3rebaser_delete(*unsafe { Box::from_raw(handle.cast::<Rebaser>()) });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::library::sqlite3_free;
    use crate::sqlite3 as abi;

    // An insertion and its inverse for a one-column integer primary key.
    const INSERT: &[u8] = b"T\x01\x01t\0\x12\0\x01\0\0\0\0\0\0\0\x2a";
    const DELETE: &[u8] = b"T\x01\x01t\0\x09\0\x01\0\0\0\0\0\0\0\x2a";

    #[test]
    fn exported_changeset_transforms_return_sqlite_allocations() {
        let mut bytes = ptr::null_mut();
        let mut size = 0;
        unsafe {
            assert_eq!(
                abi::sqlite3changeset_invert(
                    INSERT.len() as c_int,
                    INSERT.as_ptr().cast(),
                    &mut size,
                    &mut bytes
                ),
                SQLITE_OK
            );
            assert_eq!(input_bytes(size, bytes).unwrap(), DELETE);
            let mut merged = ptr::null_mut();
            let mut merged_size = -1;
            let mut original = INSERT.to_vec();
            assert_eq!(
                abi::sqlite3changeset_concat(
                    original.len() as c_int,
                    original.as_mut_ptr().cast(),
                    size,
                    bytes,
                    &mut merged_size,
                    &mut merged,
                ),
                SQLITE_OK
            );
            assert_eq!(merged_size, 0);
            assert!(merged.is_null());
            sqlite3_free(bytes);

            let mut handle = ptr::null_mut();
            assert_eq!(abi::sqlite3rebaser_create(&mut handle), SQLITE_OK);
            assert_eq!(
                abi::sqlite3rebaser_rebase(
                    handle,
                    INSERT.len() as c_int,
                    INSERT.as_ptr().cast(),
                    &mut size,
                    &mut bytes
                ),
                SQLITE_OK
            );
            assert_eq!(input_bytes(size, bytes).unwrap(), INSERT);
            sqlite3_free(bytes);
            abi::sqlite3rebaser_delete(handle);
        }
    }

    #[test]
    fn streamed_invert_propagates_the_output_callback_error() {
        unsafe extern "C" fn read(
            data: *mut c_void,
            buffer: *mut c_void,
            size: *mut c_int,
        ) -> c_int {
            let rest = unsafe { &mut *data.cast::<&[u8]>() };
            let n = rest.len().min(unsafe { size.read() } as usize).min(3);
            unsafe {
                ptr::copy_nonoverlapping(rest.as_ptr(), buffer.cast(), n);
                size.write(n as c_int);
            }
            *rest = &rest[n..];
            SQLITE_OK
        }
        unsafe extern "C" fn reject(_: *mut c_void, data: *const c_void, size: c_int) -> c_int {
            assert_eq!(unsafe { input_bytes(size, data) }.unwrap(), DELETE);
            ResultCode::IOERR.0
        }

        let mut input = INSERT;
        assert_eq!(
            unsafe {
                abi::sqlite3changeset_invert_strm(
                    Some(read),
                    ptr::from_mut(&mut input).cast(),
                    Some(reject),
                    ptr::null_mut(),
                )
            },
            ResultCode::IOERR.0
        );
    }
}
