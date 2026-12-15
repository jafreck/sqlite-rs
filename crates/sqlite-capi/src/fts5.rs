//! FTS5 registration records and cursor-scoped callbacks for C extensions.

use crate::connection::Handle;
use crate::functions::with_context;
use crate::library::{c_bytes, code, log, misuse, terminated, CallbackArg};
use crate::sqlite3::{
    fts5_api, fts5_extension_function, fts5_tokenizer, fts5_tokenizer_v2, DestructorCallback,
    Fts5Context, Fts5ExtensionApi, Fts5PhraseIter, Fts5QueryPhrase, Fts5Token, Fts5Tokenizer,
    Fts5TokenizerCreate, SQLITE_UTF8,
};
use core::sqliteint::{DbError, DbResult, FunctionContext, FunctionValue, ResultCode};
use engine::{main::part_01 as main, ConnectionRuntime};
use fts5::table::callbacks::Fts5ApiSlot;
use fts5::types::{
    Fts5Context as Cursor, Fts5LegacyTokenizer, Fts5LegacyTokenizerFactory, Fts5PhrasePosition,
    Fts5Registration, Fts5UserData, FTS5_EXTENSION_API_VERSION, FTS5_REGISTRATION_API_VERSION,
};
use fts5::{
    Fts5Auxiliary, Fts5Token as Token, Fts5TokenCallback, Fts5TokenizeInput as Input,
    Fts5TokenizeMode as Mode, Fts5Tokenizer as Tokenizer, Fts5TokenizerFactory,
};
use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_void};
use std::ops::ControlFlow;
use std::ptr;
use std::slice;
use std::sync::{Arc, Mutex};

#[repr(C)]
pub(super) struct Api {
    methods: fts5_api,
    db: CallbackArg,
    lookups: Mutex<HashMap<usize, Box<Lookup>>>,
}

pub(super) fn install(
    handle: &Handle,
    db: CallbackArg,
    runtime: &mut ConnectionRuntime,
) -> DbResult<()> {
    runtime.fts5_handle()?;
    let api = handle.fts5.get_or_init(|| Api {
        methods: fts5_api {
            iVersion: FTS5_REGISTRATION_API_VERSION,
            xCreateTokenizer: Some(create_tokenizer),
            xFindTokenizer: Some(find_tokenizer),
            xCreateFunction: Some(create_function),
            xCreateTokenizer_v2: Some(create_tokenizer_v2),
            xFindTokenizer_v2: Some(find_tokenizer_v2),
        },
        db,
        lookups: Mutex::default(),
    });
    let api = CallbackArg(ptr::from_ref(&api.methods).cast_mut().cast());
    // At SQL evaluation, including values supplied by sqlite3_result_pointer,
    // recognize only the documented typed C payload.
    let rc = main::sqlite3_create_function_v2(
        runtime.connection_mut(),
        b"fts5",
        1,
        SQLITE_UTF8 as u32,
        main::FunctionCallbacks::Scalar(Arc::new(move |_, args| {
            args[0].with_pointer(Fts5ApiSlot::TAG, |out: &CallbackArg| {
                if let Some(out) = unsafe { out.get().cast::<*mut fts5_api>().as_mut() } {
                    *out = api.get().cast();
                }
            });
        })),
        None,
    );
    checked(rc.0)
}

fn checked(rc: c_int) -> DbResult<()> {
    if rc == ResultCode::OK.0 {
        Ok(())
    } else {
        Err(DbError::new(
            ResultCode(rc),
            main::sqlite3_errstr(ResultCode(rc)),
        ))
    }
}

fn flow(rc: c_int) -> DbResult<ControlFlow<()>> {
    if rc == ResultCode::DONE.0 {
        Ok(ControlFlow::Break(()))
    } else {
        checked(rc)?;
        Ok(ControlFlow::Continue(()))
    }
}

fn flow_code(result: DbResult<ControlFlow<()>>) -> c_int {
    match result {
        Ok(ControlFlow::Break(())) => ResultCode::DONE.0,
        Ok(ControlFlow::Continue(())) => ResultCode::OK.0,
        Err(error) => error.code.0,
    }
}

struct ClientData {
    arg: CallbackArg,
    destroy: Option<DestructorCallback>,
}

impl Drop for ClientData {
    fn drop(&mut self) {
        if let Some(destroy) = self.destroy {
            unsafe { destroy(self.arg.get()) };
        }
    }
}

#[derive(Clone, Copy)]
enum Methods {
    Legacy(fts5_tokenizer),
    V2(fts5_tokenizer_v2),
}

impl Methods {
    fn create(self) -> Fts5TokenizerCreate {
        match self {
            Self::Legacy(methods) => methods.xCreate,
            Self::V2(methods) => methods.xCreate,
        }
    }

    fn delete(self) -> Option<unsafe extern "C" fn(*mut Fts5Tokenizer)> {
        match self {
            Self::Legacy(methods) => methods.xDelete,
            Self::V2(methods) => methods.xDelete,
        }
    }
}

struct TokenizerData {
    client: ClientData,
    methods: Methods,
}

struct Factory(CallbackArg, Methods);

struct Instance(CallbackArg, Methods);

impl Factory {
    fn open(&self, args: &[&[u8]]) -> DbResult<Instance> {
        let mut strings = Vec::new();
        strings.try_reserve_exact(args.len())?;
        for arg in args {
            strings.push(terminated(arg)?);
        }
        let mut argv = Vec::new();
        argv.try_reserve_exact(args.len())?;
        argv.extend(strings.iter().map(|arg| arg.as_ptr().cast()));
        let mut instance = ptr::null_mut();
        let create = self.1.create().expect("registered tokenizer constructor");
        checked(unsafe {
            create(
                self.0.get(),
                argv.as_mut_ptr(),
                argv.len() as c_int,
                &mut instance,
            )
        })?;
        if instance.is_null() {
            return Err(DbError::new(
                ResultCode::ERROR,
                "tokenizer returned no instance",
            ));
        }
        Ok(Instance(CallbackArg(instance.cast()), self.1))
    }
}

impl Fts5LegacyTokenizerFactory for Factory {
    fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Fts5LegacyTokenizer>> {
        Ok(Box::new(self.open(args)?))
    }
}

impl Fts5TokenizerFactory for Factory {
    fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Tokenizer>> {
        Ok(Box::new(self.open(args)?))
    }
}

impl Drop for Instance {
    fn drop(&mut self) {
        unsafe { self.1.delete().expect("registered tokenizer destructor")(self.0.get().cast()) };
    }
}

fn length(n: usize) -> DbResult<c_int> {
    c_int::try_from(n).map_err(|_| DbError::new(ResultCode::TOOBIG, "FTS5 input too large"))
}

unsafe fn bytes<'a>(data: *const c_char, n: c_int) -> Option<&'a [u8]> {
    (!data.is_null() && n >= 0).then(|| unsafe { slice::from_raw_parts(data.cast(), n as usize) })
}

unsafe extern "C" fn emit_token(
    context: *mut c_void,
    flags: c_int,
    text: *const c_char,
    n: c_int,
    start: c_int,
    end: c_int,
) -> c_int {
    let emit = unsafe { &mut *context.cast::<&mut Fts5TokenCallback<'_>>() };
    let Some(text) = (unsafe { bytes(text, n) }) else {
        return misuse("FTS5 tokenizer returned invalid token bytes");
    };
    if start < 0 || end < start {
        return misuse("FTS5 tokenizer returned invalid token offsets");
    }
    flow_code(emit(Token {
        text,
        start: start as usize,
        end: end as usize,
        flags,
    }))
}

impl Tokenizer for Instance {
    fn tokenize(
        &self,
        input: Input<'_>,
        mut emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        let context = ptr::from_mut(&mut emit).cast();
        let instance = self.0.get().cast();
        let text = input.text.as_ptr().cast();
        let n = length(input.text.len())?;
        let mode = input.mode as c_int;
        flow(unsafe {
            match self.1 {
                Methods::Legacy(m) => m.xTokenize.expect("registered tokenizer callback")(
                    instance,
                    context,
                    mode,
                    text,
                    n,
                    Some(emit_token),
                ),
                Methods::V2(m) => {
                    let (locale, len) = match input.locale {
                        None => (ptr::null(), 0),
                        Some(locale) => (locale.as_ptr().cast(), length(locale.len())?),
                    };
                    m.xTokenize.expect("registered tokenizer callback")(
                        instance,
                        context,
                        mode,
                        text,
                        n,
                        locale,
                        len,
                        Some(emit_token),
                    )
                }
            }
        })
    }
}

impl Fts5LegacyTokenizer for Instance {
    fn tokenize(
        &self,
        mode: Mode,
        text: &[u8],
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        Tokenizer::tokenize(
            self,
            Input {
                mode,
                text,
                locale: None,
            },
            emit,
        )
    }
}

fn reject<T: ?Sized>(
    rejected: fts5::table::callbacks::Fts5RejectedRegistration<T>,
    disarm: impl FnOnce(Box<Fts5UserData>),
) -> DbError {
    if let Some(data) = rejected.registration.user_data {
        disarm(data);
    }
    rejected.error
}

unsafe fn api<'a>(api: *mut fts5_api) -> &'a Api {
    unsafe { &*api.cast::<Api>() }
}

impl Api {
    fn handle(&self) -> &Handle {
        unsafe { Handle::get(self.db.get().cast()) }.expect("FTS5 API connection owns the record")
    }

    fn register_tokenizer(
        &self,
        name: &[u8],
        arg: CallbackArg,
        methods: Methods,
        destroy: Option<DestructorCallback>,
    ) -> DbResult<()> {
        let tokenize = match methods {
            Methods::Legacy(m) => m.xTokenize.is_some(),
            Methods::V2(m) => m.xTokenize.is_some(),
        };
        if !tokenize || methods.create().is_none() || methods.delete().is_none() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "FTS5 tokenizer requires create, delete and tokenize callbacks",
            ));
        }
        self.handle().lock().runtime.with_fts5_registration(|api| {
            let user_data: Option<Box<Fts5UserData>> = Some(Box::new(TokenizerData {
                client: ClientData { arg, destroy },
                methods,
            }));
            let disarm = |data: Box<Fts5UserData>| {
                data.downcast::<TokenizerData>()
                    .expect("C tokenizer data")
                    .client
                    .destroy = None;
            };
            match methods {
                Methods::Legacy(_) => api
                    .create_tokenizer(
                        name,
                        Fts5Registration {
                            implementation: Box::new(Factory(arg, methods)),
                            user_data,
                        },
                    )
                    .map_err(|error| reject(error, disarm)),
                Methods::V2(m) => api
                    .create_tokenizer_versioned(
                        m.iVersion,
                        name,
                        Fts5Registration {
                            implementation: Box::new(Factory(arg, methods)),
                            user_data,
                        },
                    )
                    .map_err(|error| reject(error, disarm)),
            }
        })?
    }

    fn lookup(&self, name: Option<&[u8]>, v2: bool) -> DbResult<(*mut c_void, FoundTokenizer)> {
        use fts5::types::Fts5Api;
        self.handle().lock().runtime.with_fts5_registration(|api| {
            let legacy = api.find_tokenizer(name)?;
            let v2_lookup = api.find_tokenizer_v2_versioned(name)?;
            let current = if v2 {
                &v2_lookup.registration.user_data
            } else {
                &legacy.user_data
            };
            if let Some(data) = current
                .as_ref()
                .and_then(|data| data.downcast_ref::<TokenizerData>())
            {
                // The native registry retains same-version C records even if shadowed.
                match (&data.methods, v2) {
                    (Methods::Legacy(m), false) => {
                        return Ok((data.client.arg.get(), FoundTokenizer::Legacy(*m)));
                    }
                    (Methods::V2(m), true) => {
                        return Ok((data.client.arg.get(), FoundTokenizer::V2(ptr::from_ref(m))));
                    }
                    _ => {}
                }
            }
            let factory = ptr::from_ref(&*v2_lookup.registration.implementation);
            let mut lookups = self.lookups.lock().expect("FTS5 tokenizer lookups");
            let key = factory.cast::<()>().addr();
            if !lookups.contains_key(&key) {
                lookups.try_reserve(1)?;
            }
            let lookup = lookups.entry(key).or_insert_with(|| {
                Box::new(Lookup {
                    db: self.db,
                    factory,
                    v2: fts5_tokenizer_v2 {
                        iVersion: v2_lookup.version,
                        xCreate: Some(native_create),
                        xDelete: Some(native_delete),
                        xTokenize: Some(native_tokenize_v2),
                    },
                })
            });
            let arg = ptr::from_ref(&**lookup).cast_mut().cast();
            let methods = if v2 {
                FoundTokenizer::V2(ptr::from_ref(&lookup.v2))
            } else {
                FoundTokenizer::Legacy(NATIVE_LEGACY)
            };
            Ok((arg, methods))
        })?
    }
}

const NATIVE_LEGACY: fts5_tokenizer = fts5_tokenizer {
    xCreate: Some(native_create),
    xDelete: Some(native_delete),
    xTokenize: Some(native_tokenize),
};
struct Lookup {
    db: CallbackArg,
    factory: *const (dyn Fts5TokenizerFactory + Send),
    v2: fts5_tokenizer_v2,
}

enum FoundTokenizer {
    Legacy(fts5_tokenizer),
    V2(*const fts5_tokenizer_v2),
}

// The factory is pinned in the connection's registry. Its callbacks are
// callable only for the lifetime of the C connection, under its admission.
unsafe impl Send for Lookup {}

unsafe extern "C" fn native_create(
    arg: *mut c_void,
    argv: *mut *const c_char,
    argc: c_int,
    out: *mut *mut Fts5Tokenizer,
) -> c_int {
    let lookup = unsafe { &*arg.cast::<Lookup>() };
    let handle = unsafe { Handle::get(lookup.db.get().cast()) }.expect("open FTS5 connection");
    let _admission = handle.admit();
    unsafe { out.write(ptr::null_mut()) };
    code((|| {
        let mut args = Vec::new();
        if argc > 0 {
            args.try_reserve_exact(argc as usize)?;
            for &arg in unsafe { slice::from_raw_parts(argv, argc as usize) } {
                args.push(
                    unsafe { c_bytes(arg) }.ok_or_else(|| {
                        DbError::new(ResultCode::MISUSE, "null tokenizer argument")
                    })?,
                );
            }
        }
        let tokenizer = unsafe { &*lookup.factory }.create(&args)?;
        unsafe { out.write(Box::into_raw(Box::new(tokenizer)).cast()) };
        Ok(())
    })())
}

unsafe extern "C" fn native_delete(instance: *mut Fts5Tokenizer) {
    drop(unsafe { Box::from_raw(instance.cast::<Box<dyn Tokenizer>>()) });
}

fn call_token(
    callback: Fts5Token,
    arg: *mut c_void,
    token: Token<'_>,
) -> DbResult<ControlFlow<()>> {
    let callback =
        callback.ok_or_else(|| DbError::new(ResultCode::MISUSE, "missing FTS5 token callback"))?;
    flow(unsafe {
        callback(
            arg,
            token.flags,
            token.text.as_ptr().cast(),
            length(token.text.len())?,
            length(token.start)?,
            length(token.end)?,
        )
    })
}

unsafe extern "C" fn native_tokenize(
    instance: *mut Fts5Tokenizer,
    arg: *mut c_void,
    flags: c_int,
    text: *const c_char,
    n: c_int,
    callback: Fts5Token,
) -> c_int {
    unsafe { native_tokenize_v2(instance, arg, flags, text, n, ptr::null(), 0, callback) }
}

unsafe extern "C" fn native_tokenize_v2(
    instance: *mut Fts5Tokenizer,
    arg: *mut c_void,
    flags: c_int,
    text: *const c_char,
    n: c_int,
    locale: *const c_char,
    locale_len: c_int,
    callback: Fts5Token,
) -> c_int {
    let mode = match flags {
        1 => Mode::Query,
        3 => Mode::QueryPrefix,
        4 => Mode::Document,
        8 => Mode::Auxiliary,
        _ => return misuse("invalid FTS5 tokenize mode"),
    };
    let instance = unsafe { &*instance.cast::<Box<dyn Tokenizer>>() };
    flow_code(instance.tokenize(
        Input {
            mode,
            text: unsafe { bytes(text, n) }.unwrap_or_default(),
            locale: unsafe { bytes(locale, locale_len) },
        },
        &mut |token| call_token(callback, arg, token),
    ))
}

unsafe extern "C" fn create_tokenizer(
    api_ptr: *mut fts5_api,
    name: *const c_char,
    arg: *mut c_void,
    methods: *mut fts5_tokenizer,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let (Some(name), Some(methods)) = (unsafe { c_bytes(name) }, unsafe { methods.as_ref() })
    else {
        return misuse("FTS5 tokenizer registration requires a name and a method table");
    };
    code(unsafe { api(api_ptr) }.register_tokenizer(
        name,
        CallbackArg(arg),
        Methods::Legacy(*methods),
        destroy,
    ))
}

unsafe extern "C" fn create_tokenizer_v2(
    api_ptr: *mut fts5_api,
    name: *const c_char,
    arg: *mut c_void,
    methods: *mut fts5_tokenizer_v2,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let (Some(name), Some(methods)) = (unsafe { c_bytes(name) }, unsafe { methods.as_ref() })
    else {
        return misuse("FTS5 tokenizer registration requires a name and a method table");
    };
    code(unsafe { api(api_ptr) }.register_tokenizer(
        name,
        CallbackArg(arg),
        Methods::V2(*methods),
        destroy,
    ))
}

unsafe extern "C" fn find_tokenizer(
    api_ptr: *mut fts5_api,
    name: *const c_char,
    arg: *mut *mut c_void,
    out: *mut fts5_tokenizer,
) -> c_int {
    match unsafe { api(api_ptr) }.lookup(unsafe { c_bytes(name) }, false) {
        Ok((data, FoundTokenizer::Legacy(methods))) => {
            unsafe {
                arg.write(data);
                out.write(methods)
            };
            ResultCode::OK.0
        }
        Ok((_, FoundTokenizer::V2(_))) => {
            unreachable!("legacy tokenizer lookup returns a legacy table")
        }
        Err(error) => {
            unsafe {
                arg.write(ptr::null_mut());
                out.write(std::mem::zeroed())
            };
            error.code.0
        }
    }
}

unsafe extern "C" fn find_tokenizer_v2(
    api_ptr: *mut fts5_api,
    name: *const c_char,
    arg: *mut *mut c_void,
    out: *mut *mut fts5_tokenizer_v2,
) -> c_int {
    match unsafe { api(api_ptr) }.lookup(unsafe { c_bytes(name) }, true) {
        Ok((data, FoundTokenizer::V2(methods))) => {
            unsafe {
                arg.write(data);
                out.write(methods.cast_mut())
            };
            ResultCode::OK.0
        }
        Ok((_, FoundTokenizer::Legacy(_))) => {
            unreachable!("versioned tokenizer lookup returns a versioned table")
        }
        Err(error) => {
            unsafe {
                arg.write(ptr::null_mut());
                out.write(ptr::null_mut())
            };
            error.code.0
        }
    }
}

struct Auxiliary {
    db: CallbackArg,
    callback: unsafe extern "C" fn(
        *const Fts5ExtensionApi,
        *mut Fts5Context,
        *mut crate::sqlite3::sqlite3_context,
        c_int,
        *mut *mut crate::sqlite3::sqlite3_value,
    ),
}

impl<'cursor> Fts5Auxiliary<Cursor<'cursor>> for Auxiliary {
    fn call(
        &self,
        cursor: &mut Cursor<'cursor>,
        sql: &mut dyn FunctionContext,
        args: &[FunctionValue<'_>],
    ) {
        let result = (|| {
            let mut cells = Vec::new();
            let mut argv = Vec::new();
            cells.try_reserve_exact(args.len())?;
            argv.try_reserve_exact(args.len())?;
            for arg in args {
                cells.push(arg.copy_cell()?);
            }
            argv.extend(cells.iter_mut().map(|cell| ptr::from_mut(cell).cast()));
            let arg = userdata(cursor.user_data());
            with_cursor(cursor, |ctx| {
                with_context(sql, CallbackArg(arg), self.db, |sql| unsafe {
                    (self.callback)(
                        &EXTENSION_API,
                        ctx,
                        sql,
                        argv.len() as c_int,
                        argv.as_mut_ptr(),
                    )
                })
            });
            Ok::<_, DbError>(())
        })();
        if let Err(error) = result {
            if error.code == ResultCode::NOMEM {
                sql.set_error_nomem();
            } else {
                sql.set_error(error);
            }
        }
    }
}

unsafe extern "C" fn create_function(
    api_ptr: *mut fts5_api,
    name: *const c_char,
    arg: *mut c_void,
    callback: fts5_extension_function,
    destroy: Option<DestructorCallback>,
) -> c_int {
    let (Some(name), Some(callback)) = (unsafe { c_bytes(name) }, callback) else {
        return misuse("FTS5 auxiliary registration requires a name and callback");
    };
    let api = unsafe { api(api_ptr) };
    code(
        api.handle()
            .lock()
            .runtime
            .with_fts5_registration(|registry| {
                registry
                    .create_function(
                        name,
                        Fts5Registration {
                            implementation: Box::new(Auxiliary {
                                db: api.db,
                                callback,
                            }),
                            user_data: Some(Box::new(ClientData {
                                arg: CallbackArg(arg),
                                destroy,
                            })),
                        },
                    )
                    .map_err(|error| {
                        reject(error, |data| {
                            data.downcast::<ClientData>()
                                .expect("C auxiliary data")
                                .destroy = None;
                        })
                    })
            })
            .and_then(|result| result),
    )
}

struct AuxCursor<'a, 'cursor> {
    cursor: &'a mut Cursor<'cursor>,
    // Native column buffers can be reused by the next column read.
    text: HashMap<(i32, bool), Vec<u8>>,
    phrases: Vec<(i32, usize)>,
}

fn with_cursor<T>(cursor: &mut Cursor<'_>, call: impl FnOnce(*mut Fts5Context) -> T) -> T {
    let mut ctx = AuxCursor {
        cursor,
        text: HashMap::new(),
        phrases: Vec::new(),
    };
    call(ptr::from_mut(&mut ctx).cast())
}

unsafe fn cursor<'a>(ctx: *mut Fts5Context) -> &'a mut AuxCursor<'a, 'a> {
    unsafe { &mut *ctx.cast() }
}

fn userdata(data: Option<&Fts5UserData>) -> *mut c_void {
    data.and_then(|data| data.downcast_ref::<ClientData>())
        .map_or(ptr::null_mut(), |data| data.arg.get())
}

unsafe extern "C" fn user_data(ctx: *mut Fts5Context) -> *mut c_void {
    userdata(unsafe { cursor(ctx) }.cursor.user_data())
}

unsafe extern "C" fn get_aux_data(ctx: *mut Fts5Context, clear: c_int) -> *mut c_void {
    let cursor = &mut *unsafe { cursor(ctx) }.cursor;
    if clear == 0 {
        userdata(cursor.aux_data())
    } else {
        cursor
            .take_aux_data()
            .and_then(|data| data.downcast::<ClientData>().ok())
            .map_or(ptr::null_mut(), |mut data| {
                data.destroy = None;
                data.arg.get()
            })
    }
}

unsafe extern "C" fn set_aux_data(
    ctx: *mut Fts5Context,
    arg: *mut c_void,
    destroy: Option<DestructorCallback>,
) -> c_int {
    code(
        unsafe { cursor(ctx) }
            .cursor
            .set_aux_data(Some(Box::new(ClientData {
                arg: CallbackArg(arg),
                destroy,
            }))),
    )
}

macro_rules! cursor_value {
    ($name:ident, $ret:ty $(, $arg:ident: $ty:ty)?) => {
        unsafe extern "C" fn $name(ctx: *mut Fts5Context $(, $arg: $ty)?) -> $ret {
            unsafe { cursor(ctx) }.cursor.$name($($arg)?)
        }
    };
}
cursor_value!(column_count, c_int);
cursor_value!(phrase_count, c_int);
cursor_value!(phrase_size, c_int, phrase: c_int);
cursor_value!(rowid, i64);

macro_rules! cursor_output {
    ($name:ident, $ret:ty $(, $arg:ident: $ty:ty)?) => {
        unsafe extern "C" fn $name(ctx: *mut Fts5Context $(, $arg: $ty)?, out: *mut $ret) -> c_int {
            code(unsafe { cursor(ctx) }.cursor.$name($($arg)?).map(|value| unsafe { out.write(value) }))
        }
    };
}
cursor_output!(row_count, i64);
cursor_output!(column_total_size, i64, column: c_int);
cursor_output!(column_size, c_int, column: c_int);
cursor_output!(inst_count, c_int);

unsafe extern "C" fn inst(
    ctx: *mut Fts5Context,
    index: c_int,
    phrase: *mut c_int,
    column: *mut c_int,
    offset: *mut c_int,
) -> c_int {
    code(
        unsafe { cursor(ctx) }
            .cursor
            .inst(index)
            .map(|value| unsafe {
                phrase.write(value.phrase);
                column.write(value.position.column);
                offset.write(value.position.offset);
            }),
    )
}

unsafe fn output_text(
    value: Option<&[u8]>,
    out: *mut *const c_char,
    len: *mut c_int,
) -> DbResult<()> {
    let (data, n) = match value {
        Some(value) => (value.as_ptr().cast(), length(value.len())?),
        None => (ptr::null(), 0),
    };
    unsafe {
        out.write(data);
        len.write(n)
    };
    Ok(())
}

unsafe fn column_bytes(
    ctx: *mut Fts5Context,
    column: c_int,
    locale: bool,
    out: *mut *const c_char,
    n: *mut c_int,
) -> c_int {
    let ctx = unsafe { cursor(ctx) };
    code((|| {
        let key = (column, locale);
        if !ctx.text.contains_key(&key) {
            let text = if locale {
                ctx.cursor.column_locale(column)
            } else {
                ctx.cursor.column_text(column)
            }?;
            if let Some(text) = text {
                let text = terminated(text)?;
                ctx.text.try_reserve(1)?;
                ctx.text.insert(key, text);
            }
        }
        unsafe { output_text(ctx.text.get(&key).map(|s| &s[..s.len() - 1]), out, n) }
    })())
}

unsafe extern "C" fn column_text(
    ctx: *mut Fts5Context,
    column: c_int,
    out: *mut *const c_char,
    n: *mut c_int,
) -> c_int {
    unsafe { column_bytes(ctx, column, false, out, n) }
}

unsafe extern "C" fn column_locale(
    ctx: *mut Fts5Context,
    column: c_int,
    out: *mut *const c_char,
    n: *mut c_int,
) -> c_int {
    unsafe { column_bytes(ctx, column, true, out, n) }
}

unsafe extern "C" fn query_token(
    ctx: *mut Fts5Context,
    phrase: c_int,
    token: c_int,
    out: *mut *const c_char,
    n: *mut c_int,
) -> c_int {
    code(
        unsafe { cursor(ctx) }
            .cursor
            .query_token(phrase, token)
            .and_then(|text| unsafe { output_text(Some(text), out, n) }),
    )
}

unsafe extern "C" fn inst_token(
    ctx: *mut Fts5Context,
    index: c_int,
    token: c_int,
    out: *mut *const c_char,
    n: *mut c_int,
) -> c_int {
    code(
        unsafe { cursor(ctx) }
            .cursor
            .inst_token(index, token)
            .and_then(|text| unsafe { output_text(text, out, n) }),
    )
}

unsafe extern "C" fn tokenize(
    ctx: *mut Fts5Context,
    text: *const c_char,
    n: c_int,
    arg: *mut c_void,
    callback: Fts5Token,
) -> c_int {
    unsafe { tokenize_v2(ctx, text, n, ptr::null(), 0, arg, callback) }
}

unsafe extern "C" fn tokenize_v2(
    ctx: *mut Fts5Context,
    text: *const c_char,
    n: c_int,
    locale: *const c_char,
    locale_len: c_int,
    arg: *mut c_void,
    callback: Fts5Token,
) -> c_int {
    flow_code(unsafe { cursor(ctx) }.cursor.tokenize_v2(
        unsafe { bytes(text, n) },
        unsafe { bytes(locale, locale_len) },
        &mut |token| call_token(callback, arg, token),
    ))
}

unsafe extern "C" fn query_phrase(
    ctx: *mut Fts5Context,
    phrase: c_int,
    arg: *mut c_void,
    callback: Fts5QueryPhrase,
) -> c_int {
    let Some(callback) = callback else {
        return misuse("FTS5 query_phrase requires a callback");
    };
    let data = ClientData {
        arg: CallbackArg(arg),
        destroy: None,
    };
    code(
        unsafe { cursor(ctx) }
            .cursor
            .query_phrase(phrase, Some(&data), &mut |subcursor| {
                with_cursor(subcursor, |ctx| {
                    flow(unsafe { callback(&EXTENSION_API, ctx, arg) })
                })
            }),
    )
}

impl AuxCursor<'_, '_> {
    fn save_phrase(&mut self, iter: fts5::types::Fts5PhraseIter) -> DbResult<Fts5PhraseIter> {
        self.phrases.try_reserve(1)?;
        self.phrases.push((iter.phrase, iter.remaining.end));
        Ok(Fts5PhraseIter {
            a: ptr::without_provenance(iter.remaining.start),
            b: ptr::without_provenance(self.phrases.len()),
        })
    }

    fn phrase(&self, iter: &Fts5PhraseIter) -> Option<fts5::types::Fts5PhraseIter> {
        self.phrases
            .get(iter.b.addr().checked_sub(1)?)
            .map(|&(phrase, end)| fts5::types::Fts5PhraseIter {
                phrase,
                remaining: iter.a.addr()..end,
            })
    }
}

unsafe extern "C" fn phrase_first(
    ctx: *mut Fts5Context,
    phrase: c_int,
    iter: *mut Fts5PhraseIter,
    col: *mut c_int,
    off: *mut c_int,
) -> c_int {
    let ctx = unsafe { cursor(ctx) };
    code((|| {
        let (native, position) = ctx.cursor.phrase_first(phrase)?;
        let position = position.unwrap_or(Fts5PhrasePosition {
            column: -1,
            offset: -1,
        });
        unsafe {
            iter.write(ctx.save_phrase(native)?);
            col.write(position.column);
            off.write(position.offset)
        };
        Ok(())
    })())
}

unsafe extern "C" fn phrase_first_column(
    ctx: *mut Fts5Context,
    phrase: c_int,
    iter: *mut Fts5PhraseIter,
    col: *mut c_int,
) -> c_int {
    let ctx = unsafe { cursor(ctx) };
    code((|| {
        let (native, column) = ctx.cursor.phrase_first_column(phrase)?;
        unsafe {
            iter.write(ctx.save_phrase(native)?);
            col.write(column.unwrap_or(-1))
        };
        Ok(())
    })())
}

unsafe extern "C" fn phrase_next(
    ctx: *mut Fts5Context,
    iter: *mut Fts5PhraseIter,
    col: *mut c_int,
    off: *mut c_int,
) {
    let ctx = unsafe { cursor(ctx) };
    let iter = unsafe { &mut *iter };
    let next = ctx.phrase(iter).and_then(|mut native| {
        let previous = unsafe {
            Fts5PhrasePosition {
                column: col.read(),
                offset: off.read(),
            }
        };
        let next = ctx
            .cursor
            .phrase_next(&mut native, previous)
            .inspect_err(|error| log(error.code, error.message_bytes()))
            .ok()
            .flatten();
        iter.a = ptr::without_provenance(native.remaining.start);
        next
    });
    let position = next.unwrap_or(Fts5PhrasePosition {
        column: -1,
        offset: -1,
    });
    unsafe {
        col.write(position.column);
        off.write(position.offset)
    };
}

unsafe extern "C" fn phrase_next_column(
    ctx: *mut Fts5Context,
    iter: *mut Fts5PhraseIter,
    col: *mut c_int,
) {
    let ctx = unsafe { cursor(ctx) };
    let iter = unsafe { &mut *iter };
    let next = ctx.phrase(iter).and_then(|mut native| {
        let next = ctx
            .cursor
            .phrase_next_column(&mut native, unsafe { col.read() })
            .inspect_err(|error| log(error.code, error.message_bytes()))
            .ok()
            .flatten();
        iter.a = ptr::without_provenance(native.remaining.start);
        next
    });
    unsafe { col.write(next.unwrap_or(-1)) };
}

static EXTENSION_API: Fts5ExtensionApi = Fts5ExtensionApi {
    iVersion: FTS5_EXTENSION_API_VERSION,
    xUserData: Some(user_data),
    xColumnCount: Some(column_count),
    xRowCount: Some(row_count),
    xColumnTotalSize: Some(column_total_size),
    xTokenize: Some(tokenize),
    xPhraseCount: Some(phrase_count),
    xPhraseSize: Some(phrase_size),
    xInstCount: Some(inst_count),
    xInst: Some(inst),
    xRowid: Some(rowid),
    xColumnText: Some(column_text),
    xColumnSize: Some(column_size),
    xQueryPhrase: Some(query_phrase),
    xSetAuxdata: Some(set_aux_data),
    xGetAuxdata: Some(get_aux_data),
    xPhraseFirst: Some(phrase_first),
    xPhraseNext: Some(phrase_next),
    xPhraseFirstColumn: Some(phrase_first_column),
    xPhraseNextColumn: Some(phrase_next_column),
    xQueryToken: Some(query_token),
    xInstToken: Some(inst_token),
    xColumnLocale: Some(column_locale),
    xTokenize_v2: Some(tokenize_v2),
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connection::{sqlite3_close, sqlite3_open};
    use crate::exec::sqlite3_exec;
    use crate::functions::{sqlite3_context_db_handle, sqlite3_result_int, sqlite3_value_int};
    use crate::sqlite3::{sqlite3, sqlite3_context, sqlite3_value, SQLITE_NULL, SQLITE_OK, SQLITE_ROW};
    use crate::statement::{
        sqlite3_bind_pointer, sqlite3_column_int, sqlite3_column_type, sqlite3_finalize,
        sqlite3_prepare_v2, sqlite3_step,
    };
    use std::ffi::CStr;
    use std::sync::atomic::{AtomicUsize, Ordering};

    unsafe extern "C" fn open_tokenizer(
        arg: *mut c_void,
        _: *mut *const c_char,
        _: c_int,
        out: *mut *mut Fts5Tokenizer,
    ) -> c_int {
        unsafe { out.write(arg.cast()) };
        SQLITE_OK
    }

    unsafe extern "C" fn close_tokenizer(_: *mut Fts5Tokenizer) {}

    unsafe extern "C" fn whole_word(
        _: *mut Fts5Tokenizer,
        arg: *mut c_void,
        _: c_int,
        text: *const c_char,
        len: c_int,
        token: Fts5Token,
    ) -> c_int {
        unsafe { token.unwrap()(arg, 0, text, len, 0, len) }
    }

    unsafe extern "C" fn destroyed(arg: *mut c_void) {
        unsafe { &*arg.cast::<AtomicUsize>() }.fetch_add(1, Ordering::Relaxed);
    }

    unsafe extern "C" fn hits(
        api: *const Fts5ExtensionApi,
        row: *mut Fts5Context,
        sql: *mut sqlite3_context,
        argc: c_int,
        argv: *mut *mut sqlite3_value,
    ) {
        let api = unsafe { &*api };
        unsafe {
            assert_eq!(api.iVersion, 4);
            assert_eq!(
                api.xUserData.unwrap()(row),
                sqlite3_context_db_handle(sql).cast()
            );
            assert_eq!(argc, 1);
            assert_eq!(sqlite3_value_int(*argv), 40);
            let mut count = 0;
            assert_eq!(api.xInstCount.unwrap()(row, &mut count), SQLITE_OK);
            assert_eq!(count, 1);
            let mut col = -1;
            let mut off = -1;
            let mut iter = Fts5PhraseIter {
                a: ptr::null(),
                b: ptr::null(),
            };
            assert_eq!(
                api.xPhraseFirst.unwrap()(row, 0, &mut iter, &mut col, &mut off),
                SQLITE_OK
            );
            assert_eq!((col, off), (0, 0));
            api.xPhraseNext.unwrap()(row, &mut iter, &mut col, &mut off);
            assert_eq!((col, off), (-1, -1));
            let mut text = ptr::null();
            let mut len = 0;
            assert_eq!(
                api.xColumnText.unwrap()(row, 0, &mut text, &mut len),
                SQLITE_OK
            );
            assert_eq!(CStr::from_ptr(text).to_bytes(), b"two words");
            assert_eq!(len, 9);
            sqlite3_result_int(sql, count + sqlite3_value_int(*argv));
        }
    }

    unsafe fn statement(db: *mut sqlite3, sql: &CStr) -> *mut crate::sqlite3::sqlite3_stmt {
        let mut stmt = ptr::null_mut();
        assert_eq!(
            unsafe { sqlite3_prepare_v2(db, sql.as_ptr(), -1, &mut stmt, ptr::null_mut()) },
            SQLITE_OK
        );
        stmt
    }

    #[test]
    fn c_fts5_is_callable_from_a_trusted_view() {
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            assert_eq!(
                sqlite3_exec(
                    db,
                    c"PRAGMA trusted_schema=ON; CREATE VIEW ft AS SELECT fts5(NULL)".as_ptr(),
                    None,
                    ptr::null_mut(),
                    ptr::null_mut(),
                ),
                SQLITE_OK
            );
            let stmt = statement(db, c"SELECT * FROM ft");
            assert_eq!(sqlite3_step(stmt), SQLITE_ROW);
            assert_eq!(sqlite3_column_type(stmt, 0), SQLITE_NULL);
            assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);
            assert_eq!(sqlite3_close(db), SQLITE_OK);
        }
    }

    #[test]
    fn c_fts5_api_resolves_at_execution_and_dispatches_registered_callbacks() {
        let destroyed_count = AtomicUsize::new(0);
        let data = ptr::from_ref(&destroyed_count).cast_mut().cast();
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), SQLITE_OK);
            let stmt = statement(db, c"SELECT fts5(?1)");
            let mut api: *mut fts5_api = ptr::null_mut();
            assert_eq!(
                sqlite3_bind_pointer(
                    stmt,
                    1,
                    ptr::from_mut(&mut api).cast(),
                    c"fts5_api_ptr".as_ptr(),
                    None
                ),
                SQLITE_OK
            );
            assert!(api.is_null());
            assert_eq!(sqlite3_step(stmt), SQLITE_ROW);
            assert!(!api.is_null());
            assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);
            assert_eq!((*api).iVersion, 3);

            let mut arg = ptr::null_mut();
            let mut v2 = ptr::null_mut();
            assert_eq!(
                (*api).xFindTokenizer_v2.unwrap()(api, c"unicode61".as_ptr(), &mut arg, &mut v2),
                SQLITE_OK
            );
            assert_eq!((*v2).iVersion, 0);

            let mut legacy = fts5_tokenizer {
                xCreate: Some(open_tokenizer),
                xDelete: Some(close_tokenizer),
                xTokenize: Some(whole_word),
            };
            assert_eq!(
                (*api).xCreateTokenizer.unwrap()(
                    api,
                    c"whole".as_ptr(),
                    data,
                    &mut legacy,
                    Some(destroyed)
                ),
                SQLITE_OK
            );
            assert_eq!(
                (*api).xFindTokenizer.unwrap()(api, c"WHOLE".as_ptr(), &mut arg, &mut legacy),
                SQLITE_OK
            );
            assert_eq!(arg, data);
            assert_eq!(
                (*api).xFindTokenizer_v2.unwrap()(api, c"whole".as_ptr(), &mut arg, &mut v2),
                SQLITE_OK
            );
            assert_eq!((*v2).iVersion, 0);
            let mut instance = ptr::null_mut();
            assert_eq!(
                (*v2).xCreate.unwrap()(arg, ptr::null_mut(), 0, &mut instance),
                SQLITE_OK
            );
            (*v2).xDelete.unwrap()(instance);

            assert_eq!(
                (*api).xCreateFunction.unwrap()(
                    api,
                    c"c_hits".as_ptr(),
                    db.cast(),
                    Some(hits),
                    None
                ),
                SQLITE_OK
            );
            assert_eq!(
                sqlite3_exec(
                    db,
                    c"CREATE VIRTUAL TABLE docs USING fts5(body, tokenize=whole);\
                    INSERT INTO docs VALUES ('two words'), ('two');"
                        .as_ptr(),
                    None,
                    ptr::null_mut(),
                    ptr::null_mut(),
                ),
                SQLITE_OK
            );
            let stmt = statement(db, c"SELECT rank FROM docs WHERE docs MATCH '\"two words\"' AND rank MATCH 'c_hits(40)'");
            let rc = sqlite3_step(stmt);
            assert_eq!(
                rc,
                SQLITE_ROW,
                "{:?}",
                CStr::from_ptr(crate::connection::sqlite3_errmsg(db))
            );
            assert_eq!(sqlite3_column_int(stmt, 0), 41);
            assert_eq!(sqlite3_step(stmt), ResultCode::DONE.0);
            assert_eq!(sqlite3_finalize(stmt), SQLITE_OK);
            assert_eq!(destroyed_count.load(Ordering::Relaxed), 0);
            assert_eq!(sqlite3_close(db), SQLITE_OK);
            assert_eq!(destroyed_count.load(Ordering::Relaxed), 1);
        }
    }
}
