//! Connection-independent session changeset operations.

use crate::library::{alloc_string, c_bytes, code, misuse, sqlite3_malloc64, terminated};
use crate::sqlite3::{
    sqlite3_changegroup, sqlite3_changeset_iter, sqlite3_rebaser, sqlite3_value, ChangesetInput,
    ChangesetOutput, SQLITE_DELETE, SQLITE_DONE, SQLITE_ERROR, SQLITE_INSERT, SQLITE_OK, SQLITE_ROW,
    SQLITE_SESSION_CONFIG_STRMSIZE, SQLITE_UPDATE,
};
use core::sqliteint::{ChangeOp, DbError, DbResult, ResultCode};
use core::vdbemem::Mem;
use session::sqlite3session::part_01::{self as iter, ChangesetIterator};
use session::sqlite3session::part_02::{self as native, Changegroup, Rebaser};
use session::sqlite3session::part_03 as builder;
use session::sqlite3session::{ChangesetStartFlags, ChangesetStep};
use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_uchar, c_void};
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

fn count_i32(count: usize) -> DbResult<c_int> {
    c_int::try_from(count)
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "changeset column count is too large"))
}

#[derive(Default)]
struct Row {
    name: Option<Vec<u8>>,
    primary_key: Option<Vec<u8>>,
    values: HashMap<(bool, c_int), Box<Mem<'static>>>,
}

struct Changeset {
    iter: ChangesetIterator<'static>,
    row: Row,
}

unsafe fn changeset<'a>(handle: *mut sqlite3_changeset_iter) -> DbResult<&'a mut Changeset> {
    unsafe { handle.cast::<Changeset>().as_mut() }
        .ok_or_else(|| invalid("missing changeset iterator"))
}

unsafe fn start_changeset(
    out: *mut *mut sqlite3_changeset_iter,
    start: impl FnOnce() -> DbResult<ChangesetIterator<'static>>,
) -> c_int {
    let Some(out) = (unsafe { out.as_mut() }) else {
        return misuse("changeset start requires an output pointer");
    };
    *out = ptr::null_mut();
    code(start().map(|iter| {
        *out = Box::into_raw(Box::new(Changeset { iter, row: Row::default() })).cast();
    }))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_start(
    out: *mut *mut sqlite3_changeset_iter,
    size: c_int,
    data: *mut c_void,
) -> c_int {
    unsafe { sqlite3changeset_start_v2(out, size, data, 0) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_start_v2(
    out: *mut *mut sqlite3_changeset_iter,
    size: c_int,
    data: *mut c_void,
    flags: c_int,
) -> c_int {
    // The C contract keeps the input bytes valid and unmodified until finalize.
    unsafe {
        start_changeset(out, || {
            iter::sqlite3changeset_start_v2(input_bytes(size, data)?, ChangesetStartFlags(flags))
        })
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_start_strm(
    out: *mut *mut sqlite3_changeset_iter,
    input: ChangesetInput,
    arg: *mut c_void,
) -> c_int {
    unsafe { sqlite3changeset_start_v2_strm(out, input, arg, 0) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_start_v2_strm(
    out: *mut *mut sqlite3_changeset_iter,
    input: ChangesetInput,
    arg: *mut c_void,
    flags: c_int,
) -> c_int {
    unsafe {
        start_changeset(out, || {
            iter::sqlite3changeset_start_v2_strm(
                Box::new(reader(input, arg)?),
                ChangesetStartFlags(flags),
            )
        })
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_next(handle: *mut sqlite3_changeset_iter) -> c_int {
    let result = unsafe { changeset(handle) }.and_then(|state| {
        state.row = Row::default();
        native::sqlite3changeset_next(&mut state.iter)
    });
    match result {
        Ok(ChangesetStep::Row) => SQLITE_ROW,
        Ok(ChangesetStep::Done) => SQLITE_DONE,
        Err(error) => error.code.0,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_op(
    handle: *mut sqlite3_changeset_iter,
    table: *mut *const c_char,
    columns: *mut c_int,
    op: *mut c_int,
    indirect: *mut c_int,
) -> c_int {
    if table.is_null() || columns.is_null() || op.is_null() {
        return misuse("changeset op requires table, column count and operation outputs");
    }
    code((|| unsafe {
        let state = changeset(handle)?;
        let change = native::sqlite3changeset_op(&state.iter)?;
        let count = count_i32(change.columns)?;
        if state.row.name.is_none() {
            state.row.name = Some(terminated(change.table)?);
        }
        table.write(state.row.name.as_ref().expect("changeset table name").as_ptr().cast());
        columns.write(count);
        op.write(match change.operation {
            ChangeOp::Insert => SQLITE_INSERT,
            ChangeOp::Delete => SQLITE_DELETE,
            ChangeOp::Update => SQLITE_UPDATE,
        });
        if !indirect.is_null() {
            indirect.write(change.indirect.as_raw());
        }
        Ok(())
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_pk(
    handle: *mut sqlite3_changeset_iter,
    out: *mut *mut c_uchar,
    columns: *mut c_int,
) -> c_int {
    if out.is_null() {
        return misuse("changeset pk requires a primary key output");
    }
    code((|| unsafe {
        let state = changeset(handle)?;
        if state.row.primary_key.is_none() {
            let pk = native::sqlite3changeset_pk(&state.iter)?;
            let mut copy = Vec::new();
            copy.try_reserve_exact(pk.len())?;
            copy.extend_from_slice(pk);
            state.row.primary_key = Some(copy);
        }
        let pk = state.row.primary_key.as_mut().expect("changeset primary key");
        if !columns.is_null() {
            columns.write(count_i32(pk.len())?);
        }
        out.write(pk.as_mut_ptr());
        Ok(())
    })())
}

unsafe fn changeset_value(
    handle: *mut sqlite3_changeset_iter,
    column: c_int,
    out: *mut *mut sqlite3_value,
    new: bool,
) -> c_int {
    if out.is_null() {
        return misuse("changeset value requires an output pointer");
    }
    code((|| unsafe {
        let state = changeset(handle)?;
        let value = if new {
            native::sqlite3changeset_new(&state.iter, column)
        } else {
            native::sqlite3changeset_old(&state.iter, column)
        }?;
        let Some(value) = value else {
            out.write(ptr::null_mut());
            return Ok(());
        };
        let key = (new, column);
        if !state.row.values.contains_key(&key) {
            let value = Mem::try_from_value(value, Default::default())?;
            state.row.values.try_reserve(1)?;
            state.row.values.insert(key, Box::new(value));
        }
        let value = state.row.values.get_mut(&key).expect("changeset value");
        out.write(ptr::from_mut(&mut **value).cast());
        Ok(())
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_old(
    handle: *mut sqlite3_changeset_iter,
    column: c_int,
    out: *mut *mut sqlite3_value,
) -> c_int {
    unsafe { changeset_value(handle, column, out, false) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_new(
    handle: *mut sqlite3_changeset_iter,
    column: c_int,
    out: *mut *mut sqlite3_value,
) -> c_int {
    unsafe { changeset_value(handle, column, out, true) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_finalize(handle: *mut sqlite3_changeset_iter) -> c_int {
    if handle.is_null() {
        return SQLITE_OK;
    }
    let state = unsafe { Box::from_raw(handle.cast::<Changeset>()) };
    code(native::sqlite3changeset_finalize(state.iter))
}

unsafe fn changegroup<'a>(handle: *mut sqlite3_changegroup) -> DbResult<&'a mut Changegroup> {
    unsafe { handle.cast::<Changegroup>().as_mut() }
        .ok_or_else(|| invalid("missing changegroup"))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_new(out: *mut *mut sqlite3_changegroup) -> c_int {
    let Some(out) = (unsafe { out.as_mut() }) else {
        return misuse("changegroup creation requires an output pointer");
    };
    *out = ptr::null_mut();
    code(native::sqlite3changegroup_new().map(|group| {
        *out = Box::into_raw(Box::new(group)).cast();
    }))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_add(
    group: *mut sqlite3_changegroup,
    size: c_int,
    data: *mut c_void,
) -> c_int {
    code((|| unsafe {
        native::sqlite3changegroup_add(changegroup(group)?, input_bytes(size, data)?)
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_add_strm(
    group: *mut sqlite3_changegroup,
    input: ChangesetInput,
    arg: *mut c_void,
) -> c_int {
    code((|| {
        native::sqlite3changegroup_add_strm(
            unsafe { changegroup(group) }?,
            &mut reader(input, arg)?,
        )
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_add_change(
    group: *mut sqlite3_changegroup,
    handle: *mut sqlite3_changeset_iter,
) -> c_int {
    code((|| unsafe {
        native::sqlite3changegroup_add_change(changegroup(group)?, &changeset(handle)?.iter)
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_output(
    group: *mut sqlite3_changegroup,
    size: *mut c_int,
    out: *mut *mut c_void,
) -> c_int {
    unsafe { write_output(size, out, || native::sqlite3changegroup_output(changegroup(group)?)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_output_strm(
    group: *mut sqlite3_changegroup,
    output: ChangesetOutput,
    arg: *mut c_void,
) -> c_int {
    code((|| {
        native::sqlite3changegroup_output_strm(
            unsafe { changegroup(group) }?,
            &mut writer(output, arg)?,
        )
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_config(
    group: *mut sqlite3_changegroup,
    op: c_int,
    setting: *mut c_void,
) -> c_int {
    let Some(setting) = (unsafe { setting.cast::<c_int>().as_mut() }) else {
        return misuse("changegroup configuration requires an integer setting");
    };
    code(unsafe { changegroup(group) }
        .and_then(|group| native::sqlite3changegroup_config(group, op, setting)))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_change_begin(
    group: *mut sqlite3_changegroup,
    op: c_int,
    table: *const c_char,
    indirect: c_int,
    out: *mut *mut c_char,
) -> c_int {
    let op = match op {
        SQLITE_INSERT => ChangeOp::Insert,
        SQLITE_UPDATE => ChangeOp::Update,
        SQLITE_DELETE => ChangeOp::Delete,
        _ => return SQLITE_ERROR,
    };
    let Some(table) = (unsafe { c_bytes(table) }) else {
        return misuse("changegroup change requires a table name");
    };
    code((|| {
        let group = unsafe { changegroup(group) }?;
        if out.is_null() {
            return native::sqlite3changegroup_change_begin(group, op, table, indirect);
        }
        // A nonempty diagnostic or None means lookup failed; an unchanged
        // empty vector means SQLite leaves the caller's pointer alone.
        let mut diagnostic = Some(Vec::new());
        let result = native::sqlite3changegroup_change_begin_with_diagnostic(
            group,
            op,
            table,
            indirect,
            Some(&mut diagnostic),
        );
        match diagnostic {
            Some(message) if message.is_empty() => {}
            Some(message) => unsafe { out.write(alloc_string(&message)) },
            None => unsafe { out.write(ptr::null_mut()) },
        }
        result
    })())
}

macro_rules! changegroup_field {
    ($name:ident $(, $value:ident: $ty:ty)?) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            group: *mut sqlite3_changegroup,
            new: c_int,
            column: c_int,
            $($value: $ty,)?
        ) -> c_int {
            code(unsafe { changegroup(group) }
                .and_then(|group| native::$name(group, new != 0, column $(, $value)?)))
        }
    };
}

changegroup_field!(sqlite3changegroup_change_int64, value: i64);
changegroup_field!(sqlite3changegroup_change_double, value: f64);
changegroup_field!(sqlite3changegroup_change_null);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_change_text(
    group: *mut sqlite3_changegroup,
    new: c_int,
    column: c_int,
    text: *const c_char,
    size: c_int,
) -> c_int {
    code((|| unsafe {
        let text = if size < 0 {
            c_bytes(text).ok_or_else(|| invalid("missing changegroup text"))?
        } else {
            input_bytes(size, text.cast())?
        };
        native::sqlite3changegroup_change_text(changegroup(group)?, new != 0, column, text)
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_change_blob(
    group: *mut sqlite3_changegroup,
    new: c_int,
    column: c_int,
    data: *const c_void,
    size: c_int,
) -> c_int {
    if size < 0 {
        return ResultCode::RANGE.0;
    }
    code((|| unsafe {
        builder::sqlite3changegroup_change_blob(
            changegroup(group)?,
            new != 0,
            column,
            input_bytes(size, data)?,
        )
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_change_finish(
    group: *mut sqlite3_changegroup,
    discard: c_int,
    out: *mut *mut c_char,
) -> c_int {
    let result = unsafe { changegroup(group) }
        .and_then(|group| builder::sqlite3changegroup_change_finish(group, discard != 0));
    if !out.is_null() {
        let message = result
            .as_ref()
            .err()
            .filter(|error| error.code == ResultCode::ERROR && !error.message_bytes().is_empty())
            .map_or(ptr::null_mut(), |error| alloc_string(error.message_bytes()));
        unsafe { out.write(message) };
    }
    code(result)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_delete(group: *mut sqlite3_changegroup) {
    if !group.is_null() {
        native::sqlite3changegroup_delete(*unsafe { Box::from_raw(group.cast::<Changegroup>()) });
    }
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
    fn exported_changeset_iterator_and_changegroup_round_trip_live_rows() {
        unsafe {
            let mut input = INSERT.to_vec();
            let mut iter = ptr::null_mut();
            assert_eq!(
                abi::sqlite3changeset_start(
                    &mut iter, input.len() as c_int, input.as_mut_ptr().cast(),
                ),
                SQLITE_OK,
            );
            assert_eq!(abi::sqlite3changeset_next(iter), SQLITE_ROW);
            let mut table = ptr::null();
            let mut columns = 0;
            let mut op = 0;
            assert_eq!(
                abi::sqlite3changeset_op(iter, &mut table, &mut columns, &mut op, ptr::null_mut()),
                SQLITE_OK,
            );
            assert_eq!(crate::library::c_bytes(table), Some(b"t".as_slice()));
            assert_eq!((columns, op), (1, SQLITE_INSERT));
            let mut pk = ptr::null_mut();
            assert_eq!(abi::sqlite3changeset_pk(iter, &mut pk, &mut columns), SQLITE_OK);
            assert_eq!(slice::from_raw_parts(pk, columns as usize), &[1]);

            let mut value = ptr::null_mut();
            assert_eq!(abi::sqlite3changeset_new(iter, 0, &mut value), SQLITE_OK);
            assert_eq!(abi::sqlite3_value_int64(value), 42);
            let mut repeated = ptr::null_mut();
            assert_eq!(abi::sqlite3changeset_new(iter, 0, &mut repeated), SQLITE_OK);
            assert_eq!(repeated, value);
            assert_eq!(
                abi::sqlite3changeset_new(iter, columns, &mut repeated),
                abi::SQLITE_RANGE,
            );
            assert_eq!(repeated, value);
            assert_eq!(abi::sqlite3changeset_old(iter, 0, &mut repeated), abi::SQLITE_MISUSE);

            let mut group = ptr::null_mut();
            assert_eq!(abi::sqlite3changegroup_new(&mut group), SQLITE_OK);
            assert_eq!(abi::sqlite3changegroup_add_change(group, iter), SQLITE_OK);
            assert_eq!(abi::sqlite3changeset_next(iter), SQLITE_DONE);
            assert_eq!(abi::sqlite3changeset_finalize(iter), SQLITE_OK);
            let mut size = 0;
            let mut out = ptr::null_mut();
            assert_eq!(abi::sqlite3changegroup_output(group, &mut size, &mut out), SQLITE_OK);
            abi::sqlite3changegroup_delete(group);
            assert_eq!(input_bytes(size, out).unwrap(), INSERT);

            assert_eq!(
                abi::sqlite3changeset_start_v2(&mut iter, size, out, abi::SQLITE_CHANGESETSTART_INVERT),
                SQLITE_OK,
            );
            assert_eq!(abi::sqlite3changeset_next(iter), SQLITE_ROW);
            assert_eq!(abi::sqlite3changeset_old(iter, 0, &mut value), SQLITE_OK);
            assert_eq!(abi::sqlite3_value_int64(value), 42);
            assert_eq!(abi::sqlite3changeset_next(iter), SQLITE_DONE);
            assert_eq!(abi::sqlite3changeset_finalize(iter), SQLITE_OK);
            sqlite3_free(out);
        }
    }

    #[test]
    fn exported_changegroup_builder_preserves_binary_fields_and_diagnostics() {
        unsafe {
            let mut group = ptr::null_mut();
            assert_eq!(abi::sqlite3changegroup_new(&mut group), SQLITE_OK);
            let mut input = INSERT.to_vec();
            assert_eq!(
                abi::sqlite3changegroup_add(group, input.len() as c_int, input.as_mut_ptr().cast()),
                SQLITE_OK,
            );
            let mut error = ptr::null_mut();
            assert_eq!(
                abi::sqlite3changegroup_change_begin(
                    group, SQLITE_INSERT, c"missing".as_ptr(), 0, &mut error,
                ),
                SQLITE_ERROR,
            );
            assert_eq!(c_bytes(error), Some(b"no such table: missing".as_slice()));
            let missing = error;
            assert_eq!(
                abi::sqlite3changegroup_change_begin(
                    group, SQLITE_INSERT, c"t".as_ptr(), 0, &mut error,
                ),
                SQLITE_OK,
            );
            assert_eq!(error, missing);
            sqlite3_free(missing.cast());
            assert_eq!(
                abi::sqlite3changegroup_change_finish(group, 0, &mut error),
                SQLITE_ERROR,
            );
            assert_eq!(
                c_bytes(error),
                Some(b"invalid change: column 0 is undefined".as_slice()),
            );
            sqlite3_free(error.cast());

            assert_eq!(
                abi::sqlite3changegroup_change_begin(
                    group, SQLITE_INSERT, c"t".as_ptr(), 0, ptr::null_mut(),
                ),
                SQLITE_OK,
            );
            let value = b"A\0B";
            let data = value.as_ptr().cast();
            assert_eq!(abi::sqlite3changegroup_change_blob(group, 1, 0, data, -1), abi::SQLITE_RANGE);
            assert_eq!(
                abi::sqlite3changegroup_change_blob(group, 1, 0, data, value.len() as c_int),
                SQLITE_OK,
            );
            assert_eq!(abi::sqlite3changegroup_change_finish(group, 0, &mut error), SQLITE_OK);
            assert!(error.is_null());

            let (mut size, mut output) = (0, ptr::null_mut());
            assert_eq!(abi::sqlite3changegroup_output(group, &mut size, &mut output), SQLITE_OK);
            abi::sqlite3changegroup_delete(group);
            let mut iter = ptr::null_mut();
            assert_eq!(abi::sqlite3changeset_start(&mut iter, size, output), SQLITE_OK);
            let mut changes = 0;
            while abi::sqlite3changeset_next(iter) == SQLITE_ROW {
                let mut cell = ptr::null_mut();
                assert_eq!(abi::sqlite3changeset_new(iter, 0, &mut cell), SQLITE_OK);
                if abi::sqlite3_value_type(cell) == abi::SQLITE_BLOB {
                    let blob = abi::sqlite3_value_blob(cell);
                    assert_eq!(input_bytes(abi::sqlite3_value_bytes(cell), blob).unwrap(), value);
                    changes += 1;
                }
            }
            assert_eq!(changes, 1);
            assert_eq!(abi::sqlite3changeset_finalize(iter), SQLITE_OK);
            sqlite3_free(output);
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
