use crate::connection::Handle;
use crate::library::{c_bytes, c_utf16, log, misuse, sqlite3_free, sqlite3_malloc64, CallbackArg};
use crate::sqlite3::{
    sqlite3, sqlite3_context, sqlite3_destructor_type, sqlite3_value, Destructor, DestructorCallback,
    SqlFinal, SqlFunction, SQLITE_NULL, SQLITE_UTF16, SQLITE_UTF16BE, SQLITE_UTF16LE, SQLITE_UTF8,
    SQLITE_UTF8_ZT,
};
use core::sqliteint::{
    DbError, DbResult, Encoding, FuncDestructor, FunctionContext, FunctionFinal, FunctionStep,
    MutableFunctionContext, MutableFunctionStep, ResultCode, Value, WindowCallbacks,
    SQLITE_FUNC_ADAPTER_SCOPED, SQLITE_UTF16NATIVE,
};
use core::vdbemem::Mem;
use engine::main::part_01::{self as main, FunctionCallbacks};
use std::ffi::{c_char, c_double, c_int, c_uchar, c_uint, c_void};
use std::ptr::{self, NonNull};
use std::slice;
use std::sync::Arc;
use vm::vdbeapi;

struct Context<'a> {
    native: &'a mut dyn FunctionContext,
    arg: CallbackArg,
    db: CallbackArg,
    error: Option<DbError>,
}

pub(super) fn with_context<T>(
    native: &mut dyn FunctionContext,
    arg: CallbackArg,
    db: CallbackArg,
    call: impl FnOnce(*mut sqlite3_context) -> T,
) -> T {
    let mut context = Context { native, arg, db, error: None };
    let result = call(ptr::from_mut(&mut context).cast());
    if let Some(error) = context.error {
        context.native.set_error(error);
    }
    result
}

unsafe fn context<'a>(ctx: *mut sqlite3_context) -> &'a mut Context<'a> {
    // Only the callback may access this handle, while its invocation is active.
    unsafe { &mut *ctx.cast() }
}

fn function_step(
    callback: unsafe extern "C" fn(*mut sqlite3_context, c_int, *mut *mut sqlite3_value),
    arg: CallbackArg,
    db: CallbackArg,
) -> FunctionStep {
    let step: MutableFunctionStep = Arc::new(move |ctx: &mut dyn MutableFunctionContext<'_>| {
        let count = ctx.arguments().len();
        let mut argv = Vec::new();
        if argv.try_reserve_exact(count).is_err() {
            ctx.set_error_nomem();
            return;
        }
        argv.extend(
            ctx.arguments_mut()
                .iter_mut()
                .map(|value| ptr::from_mut(value).cast()),
        );
        // The argument cells belong to the VM and outlive this entire invocation.
        with_context(ctx, arg, db, |context| unsafe {
            callback(context, count as c_int, argv.as_mut_ptr());
        });
    });
    Arc::new(move |ctx, _| ctx.request_mutable_step(&step))
}

fn function_final(
    callback: unsafe extern "C" fn(*mut sqlite3_context),
    arg: CallbackArg,
    db: CallbackArg,
) -> FunctionFinal {
    Arc::new(move |native| {
        with_context(native, arg, db, |context| unsafe { callback(context) });
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_create_function(
    db: *mut sqlite3,
    name: *const c_char,
    argc: c_int,
    encoding: c_int,
    arg: *mut c_void,
    scalar: SqlFunction,
    step: SqlFunction,
    finalize: SqlFinal,
) -> c_int {
    unsafe { sqlite3_create_function_v2(db, name, argc, encoding, arg, scalar, step, finalize, None) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_create_function_v2(
    db: *mut sqlite3,
    name: *const c_char,
    argc: c_int,
    encoding: c_int,
    arg: *mut c_void,
    scalar: SqlFunction,
    step: SqlFunction,
    finalize: SqlFinal,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let arg = CallbackArg(arg);
    let destructor =
        destroy.map(|destroy| FuncDestructor::new(move || unsafe { destroy(arg.get()) }));
    let (Some(handle), Some(name)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(name) }) else {
        return misuse("create_function requires a connection and name");
    };
    let db = CallbackArg(db.cast());
    let callbacks = match (scalar, step, finalize) {
        (Some(scalar), None, None) => FunctionCallbacks::Scalar(function_step(scalar, arg, db)),
        (None, Some(step), Some(finalize)) => FunctionCallbacks::Aggregate {
            step: function_step(step, arg, db),
            finalize: function_final(finalize, arg, db),
        },
        (None, None, None) => FunctionCallbacks::Remove,
        _ => return misuse("invalid scalar or aggregate callback combination"),
    };
    let mut state = handle.lock();
    let scoped = if scalar.is_some() || step.is_some() {
        SQLITE_FUNC_ADAPTER_SCOPED
    } else {
        0
    };
    main::sqlite3_create_function_v2(
        state.runtime.connection_mut(),
        name,
        argc,
        (encoding as u32 & !SQLITE_FUNC_ADAPTER_SCOPED) | scoped,
        callbacks,
        destructor,
    )
    .0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_create_window_function(
    db: *mut sqlite3,
    name: *const c_char,
    argc: c_int,
    encoding: c_int,
    arg: *mut c_void,
    step: SqlFunction,
    finalize: SqlFinal,
    value: SqlFinal,
    inverse: SqlFunction,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let arg = CallbackArg(arg);
    let destructor =
        destroy.map(|destroy| FuncDestructor::new(move || unsafe { destroy(arg.get()) }));
    let (Some(handle), Some(name)) = (unsafe { Handle::get(db) }, unsafe { c_bytes(name) }) else {
        return misuse("create_window_function requires a connection and name");
    };
    let db = CallbackArg(db.cast());
    let callbacks = match (step, finalize, value, inverse) {
        (Some(step), Some(finalize), Some(value), Some(inverse)) => Some((
            function_step(step, arg, db),
            function_final(finalize, arg, db),
            Some(WindowCallbacks {
                value: function_final(value, arg, db),
                inverse: function_step(inverse, arg, db),
            }),
        )),
        (Some(step), Some(finalize), None, None) => {
            Some((function_step(step, arg, db), function_final(finalize, arg, db), None))
        }
        (None, None, None, None) => None,
        _ => return misuse("invalid window callback combination"),
    };
    let scoped = if callbacks.is_some() {
        SQLITE_FUNC_ADAPTER_SCOPED
    } else {
        0
    };
    main::sqlite3_create_window_function(
        handle.lock().runtime.connection_mut(),
        name,
        argc,
        (encoding as u32 & !SQLITE_FUNC_ADAPTER_SCOPED) | scoped,
        callbacks,
        destructor,
    )
    .0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_user_data(ctx: *mut sqlite3_context) -> *mut c_void {
    unsafe { context(ctx) }.arg.get()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_context_db_handle(ctx: *mut sqlite3_context) -> *mut sqlite3 {
    unsafe { context(ctx) }.db.get().cast()
}

struct AggregateBuffer(NonNull<c_void>);

// The VM owns this allocation and may resume on a different thread.
unsafe impl Send for AggregateBuffer {}

impl Drop for AggregateBuffer {
    fn drop(&mut self) {
        unsafe { sqlite3_free(self.0.as_ptr()) };
    }
}

struct AuxData {
    arg: CallbackArg,
    _destroy: Option<FuncDestructor>,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_get_auxdata(ctx: *mut sqlite3_context, index: c_int) -> *mut c_void {
    vdbeapi::get_auxdata(unsafe { context(ctx) }.native, index)
        .and_then(|data| data.downcast_ref::<AuxData>())
        .map_or(ptr::null_mut(), |data| data.arg.get())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_set_auxdata(
    ctx: *mut sqlite3_context,
    index: c_int,
    arg: *mut c_void,
    destroy: Option<DestructorCallback>,
) {
    let arg = CallbackArg(arg);
    let data = Box::new(AuxData {
        arg,
        _destroy: arg.destructor(destroy),
    });
    if let Err(error) = vdbeapi::set_auxdata(unsafe { context(ctx) }.native, index, data) {
        log(error.code, error.message_bytes());
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_aggregate_context(
    ctx: *mut sqlite3_context,
    size: c_int,
) -> *mut c_void {
    let ctx = &mut *unsafe { context(ctx) }.native;
    let state = ctx.aggregate_state();
    if let Some(state) = state {
        return state
            .downcast_ref::<AggregateBuffer>()
            .map_or(ptr::null_mut(), |buf| buf.0.as_ptr());
    }
    if size <= 0 {
        return ptr::null_mut();
    }
    let Some(buffer) = NonNull::new(sqlite3_malloc64(size as u64)) else {
        ctx.set_error_nomem();
        return ptr::null_mut();
    };
    unsafe { ptr::write_bytes(buffer.as_ptr().cast::<u8>(), 0, size as usize) };
    *state = Some(Box::new(AggregateBuffer(buffer)));
    buffer.as_ptr()
}

fn value_result<T>(result: DbResult<T>, failure: T) -> T {
    result.unwrap_or_else(|error| {
        // Value conversion already records allocator failure on the connection.
        if error.code != ResultCode::NOMEM {
            log(error.code, error.message_bytes());
        }
        failure
    })
}

macro_rules! value_api {
    ($api:ident, $output:ty, $default:expr, $read:expr) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $api(value: *mut sqlite3_value) -> $output {
            let value = unsafe { &mut *value.cast::<Mem<'_>>() };
            value_result(($read)(value), $default)
        }
    };
}

value_api!(sqlite3_value_type, c_int, SQLITE_NULL, |value| {
    vdbeapi::value_type(value).map(|kind| kind as c_int)
});
value_api!(sqlite3_value_double, c_double, 0.0, vdbeapi::value_double);
value_api!(sqlite3_value_int, c_int, 0, |value| Ok(vdbeapi::value_int(value)));
value_api!(sqlite3_value_int64, i64, 0, |value| Ok(
    vdbeapi::value_int64(value)
));
value_api!(sqlite3_value_bytes, c_int, 0, |value| {
    vdbeapi::value_bytes(value, Encoding::Utf8).map(|n| n as c_int)
});
value_api!(sqlite3_value_bytes16, c_int, 0, |value| {
    vdbeapi::value_bytes(value, SQLITE_UTF16NATIVE).map(|n| n as c_int)
});
value_api!(sqlite3_value_blob, *const c_void, ptr::null(), |value| {
    vdbeapi::value_blob(value).map(|bytes| bytes.map_or(ptr::null(), |bytes| bytes.as_ptr().cast()))
});
value_api!(
    sqlite3_value_text,
    *const c_uchar,
    ptr::null(),
    |value: &mut Mem<'_>| {
        value
            .terminated_text(Encoding::Utf8)
            .map(|bytes| bytes.map_or(ptr::null(), <[u8]>::as_ptr))
    }
);

macro_rules! value_text16 {
    ($api:ident, $encoding:expr) => {
        value_api!($api, *const c_void, ptr::null(), |value: &mut Mem<'_>| {
            value.terminated_text($encoding)
                .map(|bytes| bytes.map_or(ptr::null(), |bytes| bytes.as_ptr().cast()))
        });
    };
}
value_text16!(sqlite3_value_text16, SQLITE_UTF16NATIVE);
value_text16!(sqlite3_value_text16le, Encoding::Utf16Le);
value_text16!(sqlite3_value_text16be, Encoding::Utf16Be);
value_api!(sqlite3_value_encoding, c_int, 0, |value| {
    Ok(vdbeapi::value_encoding(value) as c_int)
});
value_api!(sqlite3_value_subtype, c_uint, 0, |value| Ok(vdbeapi::value_subtype(value)));
value_api!(sqlite3_value_frombind, c_int, 0, |value| Ok(vdbeapi::value_frombind(value).into()));
value_api!(sqlite3_value_nochange, c_int, 0, |value| Ok(vdbeapi::value_nochange(value).into()));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_value_dup(value: *const sqlite3_value) -> *mut sqlite3_value {
    value_result(vdbeapi::value_dup(unsafe { value.cast::<Mem<'_>>().as_ref() }), None)
        .map_or(ptr::null_mut(), |value| Box::into_raw(Box::new(value)).cast())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_value_free(value: *mut sqlite3_value) {
    if let Some(value) = NonNull::new(value.cast::<Mem<'static>>()) {
        drop(unsafe { Box::from_raw(value.as_ptr()) });
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_value_pointer(
    value: *mut sqlite3_value,
    tag: *const c_char,
) -> *mut c_void {
    let (Some(value), Some(tag)) = (
        unsafe { value.cast::<Mem<'_>>().as_ref() },
        unsafe { c_bytes(tag) },
    ) else {
        return ptr::null_mut();
    };
    vdbeapi::value_pointer(value, tag, |value: &CallbackArg| value.get()).unwrap_or(ptr::null_mut())
}

macro_rules! result_value {
    ($api:ident, $value:expr $(, $arg:ident: $ty:ty)?) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $api(ctx: *mut sqlite3_context $(, $arg: $ty)?) {
            unsafe { context(ctx) }.native.set_result($value);
        }
    };
}

result_value!(sqlite3_result_null, Value::Null);
result_value!(sqlite3_result_int, Value::Integer(i64::from(value)), value: c_int);
result_value!(sqlite3_result_int64, Value::Integer(value), value: i64);
result_value!(sqlite3_result_double, Value::Real(value), value: c_double);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_value(ctx: *mut sqlite3_context, value: *mut sqlite3_value) {
    let native = &mut *unsafe { context(ctx) }.native;
    if let Some(value) = unsafe { value.cast::<Mem<'_>>().as_ref() } {
        native.set_result_value(value.callback_value());
    } else {
        native.set_result(Value::Null);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_subtype(ctx: *mut sqlite3_context, subtype: c_uint) {
    unsafe { context(ctx) }.native.set_result_subtype(subtype as u8);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_error_nomem(ctx: *mut sqlite3_context) {
    let ctx = unsafe { context(ctx) };
    ctx.error = None;
    ctx.native.set_error_nomem();
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_error_toobig(ctx: *mut sqlite3_context) {
    let ctx = unsafe { context(ctx) };
    ctx.error = None;
    result_too_big(ctx.native);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_zeroblob64(ctx: *mut sqlite3_context, size: u64) -> c_int {
    let native = &mut *unsafe { context(ctx) }.native;
    if size > native.result_length_limit() as u64 {
        unsafe { sqlite3_result_error_toobig(ctx) };
        return ResultCode::TOOBIG.0;
    }
    native.set_result(Value::ZeroBlob(size));
    ResultCode::OK.0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_zeroblob(ctx: *mut sqlite3_context, size: c_int) {
    unsafe { sqlite3_result_zeroblob64(ctx, size.max(0) as u64) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_pointer(
    ctx: *mut sqlite3_context,
    value: *mut c_void,
    tag: *const c_char,
    destroy: Option<DestructorCallback>,
) {
    let value = CallbackArg(value);
    let destructor = value.destructor(destroy);
    let ctx = &mut *unsafe { context(ctx) }.native;
    let Some(tag) = (unsafe { c_bytes(tag) }) else {
        let message = "result_pointer requires a type tag";
        misuse(message);
        ctx.set_error(DbError::new(ResultCode::MISUSE, message));
        return;
    };
    ctx.set_result_pointer(Box::new(value), tag, destructor);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_error(
    ctx: *mut sqlite3_context,
    message: *const c_char,
    size: c_int,
) {
    let text = if let (false, Ok(size)) = (message.is_null(), usize::try_from(size)) {
        unsafe { slice::from_raw_parts(message.cast(), size) }
    } else {
        unsafe { c_bytes(message) }.unwrap_or_default()
    };
    let ctx = unsafe { context(ctx) };
    let mut owned = Vec::new();
    if owned.try_reserve_exact(text.len()).is_err() {
        ctx.native.set_error_nomem();
        return;
    }
    owned.extend_from_slice(text);
    ctx.error = Some(DbError::from_bytes(ResultCode::ERROR, owned));
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_error_code(ctx: *mut sqlite3_context, code: c_int) {
    let ctx = unsafe { context(ctx) };
    if code <= 0 {
        if let Some(error) = ctx.error.take() {
            ctx.native.set_result_transient(error.message_bytes(), Some(Encoding::Utf8));
        }
    } else if let Some(error) = &mut ctx.error {
        error.code = ResultCode(code);
    } else {
        ctx.error = Some(DbError::new(ResultCode(code), main::sqlite3_errstr(ResultCode(code))));
    }
}

fn result_too_big(ctx: &mut dyn FunctionContext) {
    ctx.set_result(Value::Null);
    ctx.set_error(DbError::new(ResultCode::TOOBIG, "string or blob too big"));
}

unsafe fn result_bytes(
    ctx: *mut sqlite3_context,
    data: *const c_void,
    size: u64,
    encoding: Option<Encoding>,
    destroy: sqlite3_destructor_type,
) {
    let ctx = &mut *unsafe { context(ctx) }.native;
    let destroy = unsafe { destroy.decode() };
    if size > c_int::MAX as u64 || (!data.is_null() && size > ctx.result_length_limit() as u64) {
        if let Destructor::Callback(destroy) = destroy {
            unsafe { destroy(data.cast_mut()) };
        }
        result_too_big(ctx);
        return;
    }
    if data.is_null() {
        ctx.set_result(Value::Null);
        return;
    }
    let destructor = match destroy {
        Destructor::Callback(destroy) => CallbackArg(data.cast_mut()).destructor(Some(destroy)),
        _ => None,
    };
    let bytes = unsafe { slice::from_raw_parts(data.cast::<u8>(), size as usize) };
    if let Some(destructor) = destructor {
        let mut owned = Vec::new();
        if owned.try_reserve_exact(bytes.len()).is_err() {
            ctx.set_error_nomem();
            return;
        }
        owned.extend_from_slice(bytes);
        ctx.set_result_managed(owned, encoding, destructor);
    } else {
        ctx.set_result_transient(bytes, encoding);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_blob(
    ctx: *mut sqlite3_context,
    data: *const c_void,
    size: c_int,
    destroy: sqlite3_destructor_type,
) {
    if size < 0 && !data.is_null() {
        if let Destructor::Callback(destroy) = unsafe { destroy.decode() } {
            unsafe { destroy(data.cast_mut()) };
        }
        unsafe { context(ctx) }.native.set_error(DbError::new(
            ResultCode::MISUSE, "blob length cannot be negative",
        ));
        return;
    }
    unsafe { result_bytes(ctx, data, size.max(0) as u64, None, destroy) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_blob64(
    ctx: *mut sqlite3_context,
    data: *const c_void,
    size: u64,
    destroy: sqlite3_destructor_type,
) {
    unsafe { result_bytes(ctx, data, size, None, destroy) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_text(
    ctx: *mut sqlite3_context,
    text: *const c_char,
    size: c_int,
    destroy: sqlite3_destructor_type,
) {
    let size = if size < 0 {
        unsafe { c_bytes(text) }.map_or(0, |bytes| bytes.len() as u64)
    } else {
        size as u64
    };
    unsafe { result_bytes(ctx, text.cast(), size, Some(Encoding::Utf8), destroy) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_result_text64(
    ctx: *mut sqlite3_context,
    text: *const c_char,
    size: u64,
    destroy: sqlite3_destructor_type,
    encoding: c_uchar,
) {
    let encoding = match c_int::from(encoding) {
        SQLITE_UTF8 | SQLITE_UTF8_ZT => Encoding::Utf8,
        SQLITE_UTF16 => SQLITE_UTF16NATIVE,
        SQLITE_UTF16LE => Encoding::Utf16Le,
        SQLITE_UTF16BE => Encoding::Utf16Be,
        _ => {
            unsafe { context(ctx) }.native.set_error(DbError::new(
                ResultCode::MISUSE,
                "invalid result text encoding",
            ));
            return;
        }
    };
    let size = if encoding == Encoding::Utf8 {
        size
    } else {
        size & !1
    };
    unsafe { result_bytes(ctx, text.cast(), size, Some(encoding), destroy) };
}

macro_rules! result_text16 {
    ($api:ident, $encoding:expr) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $api(
            ctx: *mut sqlite3_context,
            text: *const c_void,
            size: c_int,
            destroy: sqlite3_destructor_type,
        ) {
            let size = usize::try_from(size).map_or_else(
                |_| unsafe { c_utf16(text) }.map_or(0, <[u8]>::len),
                |size| size & !1,
            );
            unsafe { result_bytes(ctx, text, size as u64, Some($encoding), destroy) };
        }
    };
}
result_text16!(sqlite3_result_text16, SQLITE_UTF16NATIVE);
result_text16!(sqlite3_result_text16be, Encoding::Utf16Be);
result_text16!(sqlite3_result_text16le, Encoding::Utf16Le);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connection::{sqlite3_close, sqlite3_limit, sqlite3_open};
    use crate::sqlite3::{SQLITE_LIMIT_LENGTH, SQLITE_OK, SQLITE_STATIC, SQLITE_TOOBIG};
    use crate::statement::{sqlite3_finalize, sqlite3_prepare_v2, sqlite3_step};

    #[derive(Default)]
    struct Probe {
        released: Vec<u8>,
        count_after_first: usize,
        count_after_rejection: usize,
    }

    #[repr(C)]
    struct Input {
        bytes: [u8; 129],
        id: u8,
        probe: *mut Probe,
    }

    unsafe extern "C" fn release(data: *mut c_void) {
        let input = unsafe { Box::from_raw(data.cast::<Input>()) };
        unsafe { &mut *input.probe }.released.push(input.id);
    }

    unsafe extern "C" fn oversized_blob(
        ctx: *mut sqlite3_context,
        _argc: c_int,
        _argv: *mut *mut sqlite3_value,
    ) {
        let probe = unsafe { sqlite3_user_data(ctx) }.cast::<Probe>();
        let input = |id| {
            Box::into_raw(Box::new(Input {
                bytes: [0; 129],
                id,
                probe,
            }))
            .cast()
        };
        let first = input(1);
        let rejected = input(2);
        let destructor = sqlite3_destructor_type::from_callback(release);
        unsafe {
            sqlite3_result_blob(ctx, first, 1, destructor);
            (*probe).count_after_first = (*probe).released.len();
            sqlite3_result_blob(ctx, rejected, 129, destructor);
            (*probe).count_after_rejection = (*probe).released.len();
        }
    }

    unsafe extern "C" fn oversized_null_blob(
        ctx: *mut sqlite3_context,
        _argc: c_int,
        _argv: *mut *mut sqlite3_value,
    ) {
        unsafe { sqlite3_result_blob64(ctx, ptr::null(), u64::MAX, SQLITE_STATIC) };
    }

    #[test]
    fn oversized_blob_releases_both_inputs_and_checks_the_abi_width_for_null() {
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            sqlite3_limit(db, SQLITE_LIMIT_LENGTH, 128);
            let mut probe = Probe::default();
            for callback in [
                oversized_blob as unsafe extern "C" fn(_, _, _),
                oversized_null_blob,
            ] {
                assert_eq!(
                    sqlite3_create_function(
                        db,
                        c"make_blob".as_ptr(),
                        0,
                        SQLITE_UTF8,
                        ptr::from_mut(&mut probe).cast(),
                        Some(callback),
                        None,
                        None,
                    ),
                    SQLITE_OK
                );
                let mut stmt = ptr::null_mut();
                assert_eq!(
                    sqlite3_prepare_v2(
                        db,
                        c"SELECT make_blob()".as_ptr(),
                        -1,
                        &mut stmt,
                        ptr::null_mut(),
                    ),
                    SQLITE_OK
                );
                assert_eq!(sqlite3_step(stmt), SQLITE_TOOBIG);
                assert_eq!(sqlite3_finalize(stmt), SQLITE_TOOBIG);
            }
            assert_eq!(probe.count_after_first, 0);
            assert_eq!(probe.count_after_rejection, 2);
            assert_eq!(probe.released, [2, 1]);
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
    }
}
