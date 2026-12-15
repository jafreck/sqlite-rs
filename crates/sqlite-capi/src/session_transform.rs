//! C session changeset operations.

use crate::library::{alloc_string, c_bytes, code, misuse, sqlite3_free, sqlite3_malloc64, terminated, CallbackArg};
use crate::sqlite3::{
    sqlite3, sqlite3_changegroup, sqlite3_changeset_iter, sqlite3_rebaser, sqlite3_session, sqlite3_value,
    ChangesetConflict, ChangesetFilter, ChangesetInput, ChangesetOutput, ChangesetTableFilter,
    SQLITE_DELETE, SQLITE_DONE, SQLITE_ERROR, SQLITE_INSERT, SQLITE_OK, SQLITE_ROW,
    SQLITE_SESSION_CONFIG_STRMSIZE, SQLITE_UPDATE,
};
use core::sqliteint::{ChangeOp, DbError, DbResult, ResultCode};
use core::vdbemem::Mem;
use session::sqlite3session::part_01::{self as iter, ChangesetIterator, SessionCapture, SessionHost};
use session::sqlite3session::part_02::{self as native, Changegroup, Rebaser};
use session::sqlite3session::part_03 as builder;
use session::sqlite3session::{
    ChangesetApplyFlags, ChangesetStartFlags, ChangesetStep, ConflictAction, RebaseOutcome,
    SessionTableFilter,
};
use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_uchar, c_void};
use std::sync::{Arc, Mutex};
use std::{ptr, slice};

#[path = "session_connection.rs"]
mod connection;
use connection::SessionConnection;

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
    code(transform().and_then(|bytes| allocate_output(&bytes)).map(|(len, buffer)| {
        unsafe {
            size.write(len);
            output.write(buffer);
        }
    }))
}

fn allocate_output(bytes: &[u8]) -> DbResult<(c_int, *mut c_void)> {
    if bytes.is_empty() {
        return Ok((0, ptr::null_mut()));
    }
    let len = c_int::try_from(bytes.len())
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "changeset output is too large"))?;
    let buffer = sqlite3_malloc64(len as u64);
    if buffer.is_null() {
        return Err(DbError::new(ResultCode::NOMEM, "cannot allocate changeset output"));
    }
    unsafe { ptr::copy_nonoverlapping(bytes.as_ptr(), buffer.cast(), bytes.len()) };
    Ok((len, buffer))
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

struct CaptureHandle {
    host: Arc<SessionConnection>,
    capture: Mutex<Option<SessionCapture>>,
}

unsafe fn with_capture<T>(
    session: *mut sqlite3_session,
    run: impl FnOnce(&CaptureHandle, &mut SessionCapture) -> DbResult<T>,
) -> DbResult<T> {
    let handle = unsafe { session.cast::<CaptureHandle>().as_ref() }
        .ok_or_else(|| invalid("session capture requires a valid handle"))?;
    handle.host.with_capture_admission(|| {
        let mut capture = handle
            .capture
            .try_lock()
            .map_err(|_| invalid("session capture is already in use"))?;
        run(
            handle,
            capture
                .as_mut()
                .ok_or_else(|| invalid("session capture is being deleted"))?,
        )
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_create(
    db: *mut sqlite3,
    schema: *const c_char,
    output: *mut *mut sqlite3_session,
) -> c_int {
    if output.is_null() {
        return misuse("session creation requires an output pointer");
    }
    unsafe { output.write(ptr::null_mut()) };
    code((|| {
        let host = Arc::new(unsafe { SessionConnection::new(db) }?);
        let database = unsafe { c_bytes(schema) }.unwrap_or(b"main");
        let capture_host: Arc<dyn SessionHost> = host.clone();
        let capture = iter::sqlite3session_create(&capture_host, database)?;
        let handle = Box::new(CaptureHandle {
            host,
            capture: Mutex::new(Some(capture)),
        });
        unsafe { output.write(Box::into_raw(handle).cast()) };
        Ok(())
    })())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_delete(session: *mut sqlite3_session) {
    let Some(handle) = (unsafe { session.cast::<CaptureHandle>().as_ref() }) else {
        return;
    };
    let host = Arc::clone(&handle.host);
    host.with_capture_admission(|| {
        let capture = match handle.capture.try_lock() {
            Ok(mut capture) => capture.take(),
            Err(_) => {
                misuse("session capture is already in use");
                return;
            }
        };
        if let Some(capture) = capture {
            iter::sqlite3session_delete(capture);
            drop(unsafe { Box::from_raw(session.cast::<CaptureHandle>()) });
        }
    });
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_object_config(
    session: *mut sqlite3_session,
    op: c_int,
    arg: *mut c_void,
) -> c_int {
    let Some(setting) = (unsafe { arg.cast::<c_int>().as_mut() }) else {
        return misuse("session configuration requires a setting");
    };
    code(unsafe {
        with_capture(session, |_, capture| {
            iter::sqlite3session_object_config(capture, op, setting)
        })
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_enable(
    session: *mut sqlite3_session,
    enabled: c_int,
) -> c_int {
    unsafe {
        with_capture(session, |_, capture| {
            Ok(iter::sqlite3session_enable(capture, enabled))
        })
    }
    .unwrap_or(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_indirect(
    session: *mut sqlite3_session,
    indirect: c_int,
) -> c_int {
    unsafe {
        with_capture(session, |_, capture| {
            Ok(iter::sqlite3session_indirect(capture, indirect))
        })
    }
    .unwrap_or(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_attach(
    session: *mut sqlite3_session,
    table: *const c_char,
) -> c_int {
    code(unsafe {
        with_capture(session, |_, capture| {
            iter::sqlite3session_attach(capture, c_bytes(table))
        })
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_table_filter(
    session: *mut sqlite3_session,
    filter: ChangesetTableFilter,
    arg: *mut c_void,
) {
    drop(unsafe {
        with_capture(session, |handle, capture| {
            let host = Arc::clone(&handle.host);
            let arg = CallbackArg(arg);
            let filter = filter.map(|filter| -> Box<SessionTableFilter> {
                Box::new(move |table| match terminated(table) {
                    Ok(table) => filter(arg.get(), table.as_ptr().cast()) != 0,
                    Err(error) => {
                        host.record_filter_error(error);
                        false
                    }
                })
            });
            iter::sqlite3session_table_filter(capture, filter);
            Ok(())
        })
    });
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_diff(
    session: *mut sqlite3_session,
    from: *const c_char,
    table: *const c_char,
    error: *mut *mut c_char,
) -> c_int {
    if !error.is_null() {
        unsafe { error.write(ptr::null_mut()) };
    }
    code(unsafe {
        with_capture(session, |handle, capture| {
            let from =
                c_bytes(from).ok_or_else(|| invalid("session diff requires a database name"))?;
            let table =
                c_bytes(table).ok_or_else(|| invalid("session diff requires a table name"))?;
            handle.host.capture_filter_result()?;
            let result = iter::sqlite3session_diff(capture, from, table);
            if let Err(failure) = &result {
                if !error.is_null() && failure.code == ResultCode::SCHEMA {
                    let message = alloc_string(failure.message_bytes());
                    if message.is_null() {
                        return Err(DbError::new(
                            ResultCode::NOMEM,
                            "cannot allocate session diff error",
                        ));
                    }
                    error.write(message);
                }
            }
            result
        })
    })
}

macro_rules! capture_output {
    ($buffered:ident, $streamed:ident) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $buffered(
            session: *mut sqlite3_session,
            size: *mut c_int,
            output: *mut *mut c_void,
        ) -> c_int {
            unsafe {
                write_output(size, output, || {
                    with_capture(session, |handle, capture| {
                        handle.host.capture_filter_result()?;
                        iter::$buffered(capture)
                    })
                })
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $streamed(
            session: *mut sqlite3_session,
            output: ChangesetOutput,
            arg: *mut c_void,
        ) -> c_int {
            code(unsafe {
                with_capture(session, |handle, capture| {
                    handle.host.capture_filter_result()?;
                    iter::$streamed(capture, &mut writer(output, arg)?)
                })
            })
        }
    };
}

capture_output!(sqlite3session_changeset, sqlite3session_changeset_strm);
capture_output!(sqlite3session_patchset, sqlite3session_patchset_strm);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_changeset_size(session: *mut sqlite3_session) -> i64 {
    unsafe {
        with_capture(session, |_, capture| {
            Ok(iter::sqlite3session_changeset_size(capture))
        })
    }
    .unwrap_or(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_isempty(session: *mut sqlite3_session) -> c_int {
    unsafe {
        with_capture(session, |_, capture| {
            Ok(iter::sqlite3session_isempty(capture).into())
        })
    }
    .unwrap_or(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3session_memory_used(session: *mut sqlite3_session) -> i64 {
    unsafe {
        with_capture(session, |_, capture| {
            Ok(iter::sqlite3session_memory_used(capture))
        })
    }
    .unwrap_or(0)
}

fn count_i32(count: usize) -> DbResult<c_int> {
    c_int::try_from(count)
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "changeset column count is too large"))
}

#[derive(Default)]
struct Row {
    name: Option<Vec<u8>>,
    primary_key: Option<Vec<u8>>,
    values: HashMap<(ValueSource, c_int), Box<Mem<'static>>>,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum ValueSource {
    Old,
    New,
    Conflict,
}

enum IteratorState<'a> {
    Owned(Box<ChangesetIterator<'static>>),
    Borrowed(&'a ChangesetIterator<'a>),
}

struct Changeset<'a> {
    iter: IteratorState<'a>,
    row: Row,
}

impl Changeset<'_> {
    fn iter(&self) -> &ChangesetIterator<'_> {
        match &self.iter {
            IteratorState::Owned(iter) => iter,
            IteratorState::Borrowed(iter) => iter,
        }
    }
}

unsafe fn changeset<'a>(handle: *mut sqlite3_changeset_iter) -> DbResult<&'a mut Changeset<'a>> {
    unsafe { handle.cast::<Changeset<'a>>().as_mut() }
        .ok_or_else(|| invalid("missing changeset iterator"))
}

fn with_callback_iterator<T>(
    iter: &ChangesetIterator<'_>,
    callback: impl FnOnce(*mut sqlite3_changeset_iter) -> T,
) -> T {
    let mut state = Changeset { iter: IteratorState::Borrowed(iter), row: Row::default() };
    callback(ptr::from_mut(&mut state).cast())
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
        *out = Box::into_raw(Box::new(Changeset {
            iter: IteratorState::Owned(Box::new(iter)),
            row: Row::default(),
        })).cast();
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
        let IteratorState::Owned(iter) = &mut state.iter else {
            return Err(invalid("cannot advance a changeset callback iterator"));
        };
        state.row = Row::default();
        native::sqlite3changeset_next(iter)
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
        let change = native::sqlite3changeset_op(state.iter())?;
        let count = count_i32(change.columns)?;
        let (operation, indirect_value) = (change.operation, change.indirect.as_raw());
        if state.row.name.is_none() {
            state.row.name = Some(terminated(change.table)?);
        }
        table.write(state.row.name.as_ref().expect("changeset table name").as_ptr().cast());
        columns.write(count);
        op.write(match operation {
            ChangeOp::Insert => SQLITE_INSERT,
            ChangeOp::Delete => SQLITE_DELETE,
            ChangeOp::Update => SQLITE_UPDATE,
        });
        if !indirect.is_null() {
            indirect.write(indirect_value);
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
            let pk = native::sqlite3changeset_pk(state.iter())?;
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
    source: ValueSource,
) -> c_int {
    if out.is_null() {
        return misuse("changeset value requires an output pointer");
    }
    code((|| unsafe {
        let state = changeset(handle)?;
        let value = match source {
            ValueSource::Old => native::sqlite3changeset_old(state.iter(), column),
            ValueSource::New => native::sqlite3changeset_new(state.iter(), column),
            ValueSource::Conflict => native::sqlite3changeset_conflict(state.iter(), column).map(Some),
        }?;
        let Some(value) = value else {
            out.write(ptr::null_mut());
            return Ok(());
        };
        let key = (source, column);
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
    unsafe { changeset_value(handle, column, out, ValueSource::Old) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_new(
    handle: *mut sqlite3_changeset_iter,
    column: c_int,
    out: *mut *mut sqlite3_value,
) -> c_int {
    unsafe { changeset_value(handle, column, out, ValueSource::New) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_conflict(
    handle: *mut sqlite3_changeset_iter,
    column: c_int,
    out: *mut *mut sqlite3_value,
) -> c_int {
    unsafe { changeset_value(handle, column, out, ValueSource::Conflict) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_fk_conflicts(
    handle: *mut sqlite3_changeset_iter,
    count: *mut c_int,
) -> c_int {
    if count.is_null() {
        return misuse("changeset foreign key conflict requires an output pointer");
    }
    code(unsafe { changeset(handle) }.and_then(|state| {
        let value = native::sqlite3changeset_fk_conflicts(state.iter())?;
        unsafe { count.write(value) };
        Ok(())
    }))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_finalize(handle: *mut sqlite3_changeset_iter) -> c_int {
    if handle.is_null() {
        return SQLITE_OK;
    }
    let state = unsafe { &*handle.cast::<Changeset<'_>>() };
    if matches!(state.iter, IteratorState::Borrowed(_)) {
        return misuse("cannot finalize a changeset callback iterator");
    }
    let state = unsafe { Box::from_raw(handle.cast::<Changeset<'static>>()) };
    let IteratorState::Owned(iter) = state.iter else {
        unreachable!("checked iterator ownership");
    };
    code(native::sqlite3changeset_finalize(*iter))
}

enum ApplyInput<'a> {
    Bytes(&'a [u8]),
    Stream(&'a mut session::sqlite3session::ChangesetInput<'a>),
}

enum ApplyFilter {
    Table(ChangesetTableFilter),
    Change(ChangesetFilter),
}

struct ApplyArgs {
    filter: ApplyFilter,
    conflict: ChangesetConflict,
    arg: *mut c_void,
    rebase: *mut *mut c_void,
    rebase_size: *mut c_int,
    flags: c_int,
}

fn apply(host: &SessionConnection, input: ApplyInput<'_>, args: ApplyArgs) -> DbResult<()> {
    apply_with_output(host, input, args, |bytes| {
        allocate_output(bytes).map(|(size, buffer)| RebaseBuffer { size, buffer })
    })
}

struct RebaseBuffer {
    size: c_int,
    buffer: *mut c_void,
}

impl Drop for RebaseBuffer {
    fn drop(&mut self) {
        unsafe { sqlite3_free(self.buffer) };
    }
}

fn apply_with_output(
    host: &SessionConnection,
    input: ApplyInput<'_>,
    args: ApplyArgs,
    allocate: impl FnOnce(&[u8]) -> DbResult<RebaseBuffer>,
) -> DbResult<()> {
    let conflict = args.conflict.ok_or_else(|| invalid("changeset apply requires a conflict callback"))?;
    let mut conflict = |kind: session::sqlite3session::ConflictKind, iter: &ChangesetIterator<'_>| {
        with_callback_iterator(iter, |iter| {
            ConflictAction::from_raw(unsafe { conflict(args.arg, kind as c_int, iter) })
        })
    };
    let requested = !args.rebase.is_null() && !args.rebase_size.is_null();
    let flags = ChangesetApplyFlags(args.flags);
    let run = |flags| match args.filter {
        ApplyFilter::Table(callback) => {
            let mut filter = |table: &[u8]| {
                if host.filter_failed() {
                    return false;
                }
                match terminated(table) {
                    Ok(table) => unsafe {
                        callback.expect("table filter")(args.arg, table.as_ptr().cast()) != 0
                    },
                    Err(error) => {
                        host.record_filter_error(error);
                        false
                    }
                }
            };
            let filter = callback.map(|_| &mut filter as &mut session::sqlite3session::TableFilter<'_>);
            match input {
                ApplyInput::Bytes(data) => native::sqlite3changeset_apply_v2(
                    host, data, filter, &mut conflict, requested, flags,
                ),
                ApplyInput::Stream(input) => native::sqlite3changeset_apply_v2_strm(
                    host, input, filter, &mut conflict, requested, flags,
                ),
            }
        }
        ApplyFilter::Change(callback) => {
            let mut filter = |iter: &ChangesetIterator<'_>| {
                with_callback_iterator(iter, |iter| unsafe {
                    callback.expect("change filter")(args.arg, iter) != 0
                })
            };
            let filter = callback.map(|_| &mut filter as &mut native::ApplyFilter<'_>);
            match input {
                ApplyInput::Bytes(data) => native::sqlite3changeset_apply_v3(
                    host, data, filter, &mut conflict, requested, flags,
                ),
                ApplyInput::Stream(input) => native::sqlite3changeset_apply_v3_strm(
                    host, input, filter, &mut conflict, requested, flags,
                ),
            }
        }
    };
    let prepare = |outcome| match outcome {
        RebaseOutcome::Written(bytes) => allocate(&bytes).map(Some),
        RebaseOutcome::Untouched => Ok(None),
    };
    let output = if requested && !flags.contains(ChangesetApplyFlags::NOSAVEPOINT) {
        // Own the outer apply savepoint so the transferable buffer can be
        // allocated before commit, without changing the native row apply.
        host.with_rebase_savepoint(|| {
            run(ChangesetApplyFlags(flags.0 | ChangesetApplyFlags::NOSAVEPOINT.0)).and_then(prepare)
        })
    } else {
        run(flags).and_then(prepare)
    }?;
    if let Some(mut output) = output {
        unsafe {
            args.rebase.write(std::mem::replace(&mut output.buffer, ptr::null_mut()));
            args.rebase_size.write(output.size);
        }
    }
    Ok(())
}

macro_rules! changeset_apply {
    ($name:ident, $stream:ident, $filter_type:ty, $filter_kind:ident) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            db: *mut sqlite3,
            size: c_int,
            data: *mut c_void,
            filter: $filter_type,
            conflict: ChangesetConflict,
            arg: *mut c_void,
            rebase: *mut *mut c_void,
            rebase_size: *mut c_int,
            flags: c_int,
        ) -> c_int {
            code((|| unsafe {
                let host = SessionConnection::new(db)?;
                let input = ApplyInput::Bytes(input_bytes(size, data)?);
                apply(&host, input, ApplyArgs {
                    filter: ApplyFilter::$filter_kind(filter), conflict, arg, rebase, rebase_size, flags,
                })
            })())
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $stream(
            db: *mut sqlite3,
            input: ChangesetInput,
            in_arg: *mut c_void,
            filter: $filter_type,
            conflict: ChangesetConflict,
            arg: *mut c_void,
            rebase: *mut *mut c_void,
            rebase_size: *mut c_int,
            flags: c_int,
        ) -> c_int {
            code((|| {
                let host = unsafe { SessionConnection::new(db) }?;
                let mut read = reader(input, in_arg)?;
                apply(&host, ApplyInput::Stream(&mut read), ApplyArgs {
                    filter: ApplyFilter::$filter_kind(filter), conflict, arg, rebase, rebase_size, flags,
                })
            })())
        }
    };
}

changeset_apply!(sqlite3changeset_apply_v2, sqlite3changeset_apply_v2_strm, ChangesetTableFilter, Table);
changeset_apply!(sqlite3changeset_apply_v3, sqlite3changeset_apply_v3_strm, ChangesetFilter, Change);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_apply(
    db: *mut sqlite3,
    size: c_int,
    data: *mut c_void,
    filter: ChangesetTableFilter,
    conflict: ChangesetConflict,
    arg: *mut c_void,
) -> c_int {
    unsafe {
        sqlite3changeset_apply_v2(
            db, size, data, filter, conflict, arg, ptr::null_mut(), ptr::null_mut(), 0,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changeset_apply_strm(
    db: *mut sqlite3,
    input: ChangesetInput,
    in_arg: *mut c_void,
    filter: ChangesetTableFilter,
    conflict: ChangesetConflict,
    arg: *mut c_void,
) -> c_int {
    unsafe {
        sqlite3changeset_apply_v2_strm(
            db, input, in_arg, filter, conflict, arg, ptr::null_mut(), ptr::null_mut(), 0,
        )
    }
}

unsafe fn changegroup<'a>(handle: *mut sqlite3_changegroup) -> DbResult<&'a mut Changegroup> {
    unsafe { handle.cast::<Changegroup>().as_mut() }
        .ok_or_else(|| invalid("missing changegroup"))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3changegroup_schema(
    group: *mut sqlite3_changegroup,
    db: *mut sqlite3,
    schema: *const c_char,
) -> c_int {
    code((|| unsafe {
        let schema = c_bytes(schema).ok_or_else(|| invalid("missing changegroup schema"))?;
        let host: Arc<dyn SessionHost> = Arc::new(SessionConnection::new(db)?);
        native::sqlite3changegroup_schema(changegroup(group)?, &host, schema)
    })())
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
        native::sqlite3changegroup_add_change(changegroup(group)?, changeset(handle)?.iter())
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
    use crate::sqlite3 as abi;

    // An insertion and its inverse for a one-column integer primary key.
    const INSERT: &[u8] = b"T\x01\x01t\0\x12\0\x01\0\0\0\0\0\0\0\x2a";

    #[test]
    fn public_session_captures_rows_and_streams_the_same_changeset() {
        unsafe extern "C" fn append(arg: *mut c_void, data: *const c_void, len: c_int) -> c_int {
            let bytes = unsafe { &mut *arg.cast::<Vec<u8>>() };
            bytes.extend_from_slice(unsafe { slice::from_raw_parts(data.cast(), len as usize) });
            SQLITE_OK
        }

        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(abi::sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let exec = |sql: &std::ffi::CStr| {
                abi::sqlite3_exec(db, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut())
            };
            assert_eq!(exec(c"CREATE TABLE t(id INTEGER PRIMARY KEY); CREATE TABLE ignored(id PRIMARY KEY)"), SQLITE_OK);
            let mut capture = ptr::null_mut();
            assert_eq!(sqlite3session_create(db, c"main".as_ptr(), &mut capture), SQLITE_OK);
            let mut setting = 1_i32;
            assert_eq!(sqlite3session_object_config(capture, abi::SQLITE_SESSION_OBJCONFIG_SIZE,
                ptr::from_mut(&mut setting).cast()), SQLITE_OK);
            assert_eq!(sqlite3session_attach(capture, c"t".as_ptr()), SQLITE_OK);
            assert_eq!(sqlite3session_isempty(capture), 1);
            assert_eq!(exec(c"INSERT INTO ignored VALUES(9); INSERT INTO t VALUES(42)"), SQLITE_OK);
            assert_eq!(sqlite3session_isempty(capture), 0);
            let (mut size, mut changeset) = (-1, ptr::null_mut());
            assert_eq!(sqlite3session_changeset(capture, &mut size, &mut changeset), SQLITE_OK);
            let mut stream = Vec::<u8>::new();
            assert_eq!(sqlite3session_changeset_strm(capture, Some(append), ptr::from_mut(&mut stream).cast()), SQLITE_OK);
            assert_eq!(stream, INSERT);
            assert_eq!(slice::from_raw_parts(changeset.cast::<u8>(), size as usize), stream);
            assert!(sqlite3session_changeset_size(capture) >= i64::from(size));
            sqlite3_free(changeset);
            sqlite3session_delete(capture);
            assert_eq!(exec(c"DELETE FROM t"), SQLITE_OK);
            assert_eq!(abi::sqlite3_close(db), SQLITE_OK);
        }
    }

    #[test]
    fn schema_aware_changegroup_and_apply_use_the_live_connection() {
        #[derive(Default)]
        struct Callbacks {
            filters: usize,
            conflicts: usize,
            row: [i64; 2],
        }

        unsafe extern "C" fn filter(arg: *mut c_void, name: *const c_char) -> c_int {
            let state = unsafe { &mut *arg.cast::<Callbacks>() };
            state.filters += 1;
            c_int::from(unsafe { c_bytes(name) } == Some(b"t"))
        }

        unsafe extern "C" fn conflict(
            arg: *mut c_void,
            kind: c_int,
            iter: *mut sqlite3_changeset_iter,
        ) -> c_int {
            let state = unsafe { &mut *arg.cast::<Callbacks>() };
            assert_eq!(kind, abi::SQLITE_CHANGESET_CONFLICT);
            assert_eq!(unsafe { sqlite3changeset_next(iter) }, abi::SQLITE_MISUSE);
            assert_eq!(unsafe { sqlite3changeset_finalize(iter) }, abi::SQLITE_MISUSE);
            for (index, cell) in state.row.iter_mut().enumerate() {
                let mut value = ptr::null_mut();
                assert_eq!(
                    unsafe { sqlite3changeset_conflict(iter, index as c_int, &mut value) },
                    SQLITE_OK
                );
                *cell = unsafe { abi::sqlite3_value_int64(value) };
            }
            state.conflicts += 1;
            abi::SQLITE_CHANGESET_OMIT
        }

        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(abi::sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(
                abi::sqlite3_exec(
                    db,
                    c"CREATE TABLE t(id INTEGER PRIMARY KEY, extra INTEGER DEFAULT 7)".as_ptr(),
                    None,
                    ptr::null_mut(),
                    ptr::null_mut(),
                ),
                SQLITE_OK
            );
            let mut group = ptr::null_mut();
            assert_eq!(sqlite3changegroup_new(&mut group), SQLITE_OK);
            assert_eq!(sqlite3changegroup_schema(group, db, c"main".as_ptr()), SQLITE_OK);
            let mut input = INSERT.to_vec();
            assert_eq!(sqlite3changegroup_add(group, input.len() as c_int, input.as_mut_ptr().cast()), SQLITE_OK);
            let (mut size, mut bytes) = (0, ptr::null_mut());
            assert_eq!(sqlite3changegroup_output(group, &mut size, &mut bytes), SQLITE_OK);
            sqlite3changegroup_delete(group);

            let mut callbacks = Callbacks::default();
            let context = ptr::from_mut(&mut callbacks).cast();
            assert_eq!(
                sqlite3changeset_apply(db, size, bytes, Some(filter), Some(conflict), context),
                SQLITE_OK
            );
            assert_eq!((callbacks.filters, callbacks.conflicts), (1, 0));
            let (mut rebase_size, mut rebase) = (0, ptr::null_mut());
            assert_eq!(
                sqlite3changeset_apply_v2(
                    db, size, bytes, Some(filter), Some(conflict), context, &mut rebase, &mut rebase_size, 0,
                ),
                SQLITE_OK
            );
            assert_eq!((callbacks.filters, callbacks.conflicts), (2, 1));
            assert_eq!(callbacks.row, [42, 7]);
            assert!(rebase_size > 0 && !rebase.is_null());
            sqlite3_free(rebase);
            sqlite3_free(bytes);
            assert_eq!(abi::sqlite3_close(db), SQLITE_OK);
        }
    }
    const DELETE: &[u8] = b"T\x01\x01t\0\x09\0\x01\0\0\0\0\0\0\0\x2a";

    #[test]
    fn denied_apply_savepoint_clears_foreign_key_deferral_without_publishing_rebase() {
        unsafe extern "C" fn authorize(
            arg: *mut c_void,
            action: c_int,
            operation: *const c_char,
            _: *const c_char,
            _: *const c_char,
            _: *const c_char,
        ) -> c_int {
            let calls = unsafe { &mut *arg.cast::<Vec<Vec<u8>>>() };
            if matches!(action, abi::SQLITE_SAVEPOINT | abi::SQLITE_PRAGMA) {
                calls.push(unsafe { c_bytes(operation) }.unwrap().to_vec());
                if action == abi::SQLITE_SAVEPOINT && calls.last().unwrap() == b"BEGIN" {
                    return abi::SQLITE_DENY;
                }
            }
            SQLITE_OK
        }

        unsafe extern "C" fn omit(_: *mut c_void, _: c_int, _: *mut sqlite3_changeset_iter) -> c_int {
            abi::SQLITE_CHANGESET_OMIT
        }

        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(abi::sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(abi::sqlite3_exec(db, c"BEGIN; PRAGMA defer_foreign_keys=ON".as_ptr(), None,
                ptr::null_mut(), ptr::null_mut()), SQLITE_OK);
            let mut calls = Vec::<Vec<u8>>::new();
            let (mut size, mut output) = (-1, ptr::dangling_mut::<c_void>());
            assert_eq!(abi::sqlite3_set_authorizer(db, Some(authorize), ptr::from_mut(&mut calls).cast()), SQLITE_OK);
            assert_eq!(sqlite3changeset_apply_v2(db, INSERT.len() as c_int, INSERT.as_ptr().cast_mut().cast(),
                None, Some(omit), ptr::null_mut(), &mut output, &mut size, 0), abi::SQLITE_AUTH);
            assert_eq!(abi::sqlite3_errcode(db), abi::SQLITE_AUTH);
            assert_eq!((size, output), (-1, ptr::dangling_mut()));
            assert_eq!(calls, [b"BEGIN".as_slice(), b"defer_foreign_keys", b"ROLLBACK", b"RELEASE"]);
            assert_eq!(abi::sqlite3_set_authorizer(db, None, ptr::null_mut()), SQLITE_OK);
            let mut stmt = ptr::null_mut();
            assert_eq!(abi::sqlite3_prepare_v2(db, c"PRAGMA defer_foreign_keys".as_ptr(), -1,
                &mut stmt, ptr::null_mut()), SQLITE_OK);
            assert_eq!(abi::sqlite3_step(stmt), SQLITE_ROW);
            assert_eq!(abi::sqlite3_column_int(stmt, 0), 0);
            assert_eq!(abi::sqlite3_finalize(stmt), SQLITE_OK);
            assert_eq!(abi::sqlite3_close(db), SQLITE_OK);
        }
    }

    #[test]
    fn denied_apply_cleanup_does_not_log_session_layer_errors() {
        const CHILD: &str = "SQLITE_CAPI_DENIED_APPLY_LOG_CHILD";
        const TEST: &str =
            "sqlite3::session_transform::tests::denied_apply_cleanup_does_not_log_session_layer_errors";
        if std::env::var_os(CHILD).is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", TEST])
                .env(CHILD, "1")
                .status()
                .unwrap();
            assert!(status.success());
            return;
        }

        unsafe extern "C" fn deny(
            _: *mut c_void, action: c_int, _: *const c_char, _: *const c_char,
            _: *const c_char, _: *const c_char,
        ) -> c_int {
            if matches!(action, abi::SQLITE_SAVEPOINT | abi::SQLITE_PRAGMA) {
                abi::SQLITE_DENY
            } else {
                SQLITE_OK
            }
        }
        unsafe extern "C" fn record(arg: *mut c_void, code: c_int, message: *const c_char) {
            let events = unsafe { &mut *arg.cast::<Vec<(c_int, Vec<u8>)>>() };
            events.push((code, unsafe { c_bytes(message) }.unwrap().to_vec()));
        }
        unsafe extern "C" fn omit(_: *mut c_void, _: c_int, _: *mut sqlite3_changeset_iter) -> c_int {
            abi::SQLITE_CHANGESET_OMIT
        }
        type Log = unsafe extern "C" fn(*mut c_void, c_int, *const c_char);

        unsafe {
            let mut db = ptr::null_mut();
            let mut events = Vec::<(c_int, Vec<u8>)>::new();
            assert_eq!(abi::sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(abi::sqlite3_set_authorizer(db, Some(deny), ptr::null_mut()), SQLITE_OK);
            assert_eq!(abi::sqlite3_config(abi::SQLITE_CONFIG_LOG, Some(record as Log),
                ptr::from_mut(&mut events).cast::<c_void>()), SQLITE_OK);
            let (mut output, mut size) = (ptr::null_mut(), -1);
            assert_eq!(sqlite3changeset_apply_v2(
                db, INSERT.len() as c_int, INSERT.as_ptr().cast_mut().cast(), None, Some(omit),
                ptr::null_mut(), &mut output, &mut size, 0,
            ), abi::SQLITE_AUTH);
            assert_eq!(abi::sqlite3_config(abi::SQLITE_CONFIG_LOG, None::<Log>,
                ptr::null_mut::<c_void>()), SQLITE_OK);
            let statements = [
                b"SAVEPOINT changeset_apply".as_slice(),
                b"PRAGMA defer_foreign_keys = 0",
                b"ROLLBACK TO changeset_apply",
                b"RELEASE changeset_apply",
            ];
            assert_eq!(events.len(), statements.len(), "{events:?}");
            for ((code, message), sql) in events.iter().zip(statements) {
                assert_eq!(*code, abi::SQLITE_AUTH);
                assert_eq!(
                    message.strip_prefix(b"not authorized in \"").and_then(|s| s.strip_suffix(b"\"")),
                    Some(sql)
                );
            }
            assert_eq!(size, -1);
            assert!(output.is_null());
            assert_eq!(abi::sqlite3_close(db), SQLITE_OK);
        }
    }

    #[test]
    fn rebase_allocation_failure_rolls_back_changeset_apply() {
        unsafe extern "C" fn omit(_: *mut c_void, kind: c_int, _: *mut sqlite3_changeset_iter) -> c_int {
            assert_eq!(kind, abi::SQLITE_CHANGESET_CONFLICT);
            abi::SQLITE_CHANGESET_OMIT
        }

        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(abi::sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let exec = |sql: &std::ffi::CStr| {
                abi::sqlite3_exec(db, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut())
            };
            assert_eq!(exec(c"CREATE TABLE t(id INTEGER PRIMARY KEY); INSERT INTO t VALUES(42)"), SQLITE_OK);

            // Insert 41, then conflict on the existing 42, generating rebase bytes.
            let (header, record) = INSERT.split_at(5);
            let mut changeset = header.to_vec();
            changeset.extend(record);
            *changeset.last_mut().unwrap() = 41;
            changeset.extend(record);
            let (mut size, mut output) = (-1, ptr::null_mut());
            let host = SessionConnection::new(db).unwrap();
            let error = apply_with_output(
                &host,
                ApplyInput::Bytes(&changeset),
                ApplyArgs {
                    filter: ApplyFilter::Table(None),
                    conflict: Some(omit),
                    arg: ptr::null_mut(),
                    rebase: &mut output,
                    rebase_size: &mut size,
                    flags: 0,
                },
                |bytes| {
                    assert!(!bytes.is_empty());
                    Err(DbError::new(ResultCode::NOMEM, "cannot allocate changeset output"))
                },
            )
            .unwrap_err();
            assert_eq!(error.code, ResultCode::NOMEM);
            assert_eq!(abi::sqlite3_errcode(db), abi::SQLITE_NOMEM);
            assert_eq!((size, output), (-1, ptr::null_mut()));
            assert_eq!(abi::sqlite3_get_autocommit(db), 1);
            assert_eq!(exec(c"INSERT INTO t VALUES(41)"), SQLITE_OK);
            drop(host);
            assert_eq!(abi::sqlite3_close(db), SQLITE_OK);
        }
    }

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
