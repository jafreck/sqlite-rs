use crate::library::{CallbackArg, c_bytes, code, terminated};
use core::sqliteint::{DbError, DbResult, ResultCode};
use fts3_fts4::fts3_porter::fts3_porter_tokenizer_module;
use fts3_fts4::fts3_tokenizer::{
    ConfiguredTokenizer, Token, Tokenizer, TokenizerCursor, TokenizerInput, TokenizerInstance,
    TokenizerModule, TokenizerModuleRef, TokenizerSqlHost,
};
use fts3_fts4::fts3_tokenizer1::fts3_simple_tokenizer_module;
use fts3_fts4::fts3_unicode::fts3_unicode_tokenizer;
use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_void};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, Weak};
use std::{ptr, slice};

type TokenizerPtr = *mut *const Module;
type CursorPtr = *mut TokenizerPtr;
type Create = unsafe extern "C" fn(c_int, *const *const c_char, *mut TokenizerPtr) -> c_int;
type Next = unsafe extern "C" fn(
    CursorPtr,
    *mut *const c_char,
    *mut c_int,
    *mut c_int,
    *mut c_int,
    *mut c_int,
) -> c_int;
type LanguageId = unsafe extern "C" fn(CursorPtr, c_int) -> c_int;

#[repr(C)]
struct Module {
    version: c_int,
    create: Option<Create>,
    destroy: Option<unsafe extern "C" fn(TokenizerPtr) -> c_int>,
    open: Option<unsafe extern "C" fn(TokenizerPtr, *const c_char, c_int, *mut CursorPtr) -> c_int>,
    close: Option<unsafe extern "C" fn(CursorPtr) -> c_int>,
    next: Option<Next>,
}

#[repr(C)]
struct ModuleV1 {
    base: Module,
    language_id: Option<LanguageId>,
}

fn malformed() -> DbError {
    DbError::new(
        ResultCode::ERROR,
        "invalid FTS3 tokenizer callback or output",
    )
}

fn status(rc: c_int) -> DbResult<()> {
    if rc == 0 {
        Ok(())
    } else {
        Err(DbError::new(
            ResultCode(rc),
            "FTS3 tokenizer callback failed",
        ))
    }
}

struct ForeignModule(CallbackArg);

impl ForeignModule {
    fn pointer(&self) -> *const Module {
        self.0.get().cast()
    }

    fn methods(&self) -> &Module {
        // The legacy API requires a live module for as long as it is registered or in use.
        unsafe { &*self.pointer() }
    }
}

impl TokenizerModule for ForeignModule {
    fn version(&self) -> c_int {
        self.methods().version
    }

    fn create(&self, arguments: &[&[u8]]) -> DbResult<TokenizerInstance> {
        let methods = self.methods();
        let create = methods.create.ok_or_else(malformed)?;
        let destroy = methods.destroy.ok_or_else(malformed)?;
        let open = methods.open.ok_or_else(malformed)?;
        let close = methods.close.ok_or_else(malformed)?;
        let next = methods.next.ok_or_else(malformed)?;
        let language_id = if methods.version >= 1 {
            unsafe { (*self.pointer().cast::<ModuleV1>()).language_id }
        } else {
            None
        };
        let mut strings = Vec::new();
        let mut argv = Vec::new();
        strings.try_reserve_exact(arguments.len())?;
        argv.try_reserve_exact(arguments.len())?;
        for argument in arguments {
            strings.push(terminated(argument)?);
        }
        argv.extend(strings.iter().map(|bytes| bytes.as_ptr().cast()));
        let argc = c_int::try_from(argv.len()).map_err(|_| malformed())?;
        let argv = if argc == 0 {
            ptr::null()
        } else {
            argv.as_ptr()
        };
        let mut tokenizer = ptr::null_mut();
        status(unsafe { create(argc, argv, &mut tokenizer) })?;
        if tokenizer.is_null() {
            return Err(malformed());
        }
        unsafe { tokenizer.write(self.pointer()) };
        Ok(Box::new(ForeignTokenizer {
            tokenizer: CallbackArg(tokenizer.cast()),
            destroy,
            open,
            close,
            next,
            language_id,
        }))
    }
}

struct ForeignTokenizer {
    tokenizer: CallbackArg,
    destroy: unsafe extern "C" fn(TokenizerPtr) -> c_int,
    open: unsafe extern "C" fn(TokenizerPtr, *const c_char, c_int, *mut CursorPtr) -> c_int,
    close: unsafe extern "C" fn(CursorPtr) -> c_int,
    next: Next,
    language_id: Option<LanguageId>,
}

impl Drop for ForeignTokenizer {
    fn drop(&mut self) {
        unsafe { (self.destroy)(self.tokenizer.get().cast()) };
    }
}

impl Tokenizer for ForeignTokenizer {
    fn open(&self, input: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
        let size = input.legacy_len();
        let bytes = input.bytes().map(terminated).transpose()?;
        let text = bytes
            .as_ref()
            .map_or(ptr::null(), |bytes| bytes.as_ptr().cast());
        let tokenizer = self.tokenizer.get().cast();
        let mut cursor = ptr::null_mut();
        status(unsafe { (self.open)(tokenizer, text, size, &mut cursor) })?;
        if cursor.is_null() {
            return Err(malformed());
        }
        unsafe { cursor.write(tokenizer) };
        Ok(Box::new(ForeignCursor {
            cursor: CallbackArg(cursor.cast()),
            close: self.close,
            next: self.next,
            language_id: self.language_id,
            _input: bytes,
        }))
    }
}

struct ForeignCursor {
    cursor: CallbackArg,
    close: unsafe extern "C" fn(CursorPtr) -> c_int,
    next: Next,
    language_id: Option<LanguageId>,
    _input: Option<Vec<u8>>,
}

impl Drop for ForeignCursor {
    fn drop(&mut self) {
        unsafe { (self.close)(self.cursor.get().cast()) };
    }
}

impl ForeignCursor {
    fn read_token(&mut self, mut length: c_int) -> DbResult<Option<Token<'_>>> {
        let (mut text, mut start, mut end, mut position) = (ptr::null(), 0, 0, 0);
        let rc = unsafe {
            (self.next)(
                self.cursor.get().cast(),
                &mut text,
                &mut length,
                &mut start,
                &mut end,
                &mut position,
            )
        };
        if rc == ResultCode::DONE.0 {
            return Ok(None);
        }
        status(rc)?;
        let length = usize::try_from(length).map_err(|_| malformed())?;
        if text.is_null() && length != 0 {
            return Err(malformed());
        }
        let text = if length == 0 {
            &[]
        } else {
            unsafe { slice::from_raw_parts(text.cast(), length) }
        };
        Ok(Some(Token {
            text,
            start,
            end,
            position,
        }))
    }
}

impl TokenizerCursor for ForeignCursor {
    fn next(&mut self) -> DbResult<Option<Token<'_>>> {
        self.read_token(0)
    }

    fn next_for_snippet(&mut self) -> DbResult<Option<Token<'_>>> {
        self.read_token(-1)
    }

    fn set_language_id(&mut self, language_id: c_int) -> DbResult<()> {
        let callback = self.language_id.ok_or_else(malformed)?;
        status(unsafe { callback(self.cursor.get().cast(), language_id) })
    }
}

#[repr(C)]
struct NativeTokenizer {
    module: *const Module,
    tokenizer: ConfiguredTokenizer,
}

#[repr(C)]
struct NativeCursor {
    tokenizer: TokenizerPtr,
    cursor: Box<dyn TokenizerCursor>,
}

unsafe fn native_create(
    module: &Module,
    tokenizer: TokenizerModuleRef,
    argc: c_int,
    argv: *const *const c_char,
    output: *mut TokenizerPtr,
) -> DbResult<()> {
    let mut arguments = Vec::new();
    arguments.try_reserve_exact(argc.max(0) as usize)?;
    for index in 0..argc {
        arguments.push(unsafe { c_bytes(argv.add(index as usize).read()) }.ok_or_else(malformed)?);
    }
    let tokenizer = ConfiguredTokenizer::create(tokenizer, &arguments)?;
    unsafe { output.write(Box::into_raw(Box::new(NativeTokenizer { module, tokenizer })).cast()) };
    Ok(())
}

unsafe extern "C" fn native_destroy(tokenizer: TokenizerPtr) -> c_int {
    drop(unsafe { Box::from_raw(tokenizer.cast::<NativeTokenizer>()) });
    0
}

unsafe extern "C" fn native_open(
    tokenizer: TokenizerPtr,
    text: *const c_char,
    length: c_int,
    output: *mut CursorPtr,
) -> c_int {
    let input = if length < 0 {
        TokenizerInput::from_c_string(unsafe { c_bytes(text) })
    } else {
        TokenizerInput::from_bytes(
            (!text.is_null())
                .then(|| unsafe { slice::from_raw_parts(text.cast(), length as usize) }),
        )
    };
    let native = unsafe { &*tokenizer.cast::<NativeTokenizer>() };
    code(
        input
            .and_then(|input| native.tokenizer.open(input))
            .map(|cursor| {
                let cursor = Box::new(NativeCursor {
                    tokenizer,
                    cursor: Box::new(cursor),
                });
                unsafe { output.write(Box::into_raw(cursor).cast()) };
            }),
    )
}

unsafe extern "C" fn native_close(cursor: CursorPtr) -> c_int {
    drop(unsafe { Box::from_raw(cursor.cast::<NativeCursor>()) });
    0
}

unsafe extern "C" fn native_next(
    cursor: CursorPtr,
    text: *mut *const c_char,
    length: *mut c_int,
    start: *mut c_int,
    end: *mut c_int,
    position: *mut c_int,
) -> c_int {
    match unsafe { &mut *cursor.cast::<NativeCursor>() }.cursor.next() {
        Ok(Some(token)) => {
            unsafe {
                text.write(token.text.as_ptr().cast());
                length.write(token.text.len() as c_int);
                start.write(token.start);
                end.write(token.end);
                position.write(token.position);
            }
            0
        }
        Ok(None) => ResultCode::DONE.0,
        Err(error) => error.code.0,
    }
}

macro_rules! builtin_module {
    ($name:ident, $module:ident) => {
        static $name: ModuleV1 = {
            unsafe extern "C" fn create(
                argc: c_int,
                argv: *const *const c_char,
                output: *mut TokenizerPtr,
            ) -> c_int {
                code(unsafe { native_create(&$name.base, $module(), argc, argv, output) })
            }
            ModuleV1 {
                base: Module {
                    version: 0,
                    create: Some(create),
                    destroy: Some(native_destroy),
                    open: Some(native_open),
                    close: Some(native_close),
                    next: Some(native_next),
                },
                language_id: None,
            }
        };
    };
}

builtin_module!(SIMPLE, fts3_simple_tokenizer_module);
builtin_module!(PORTER, fts3_porter_tokenizer_module);
builtin_module!(UNICODE, fts3_unicode_tokenizer);

fn builtins() -> [(&'static Module, TokenizerModuleRef); 3] {
    [
        (&SIMPLE.base, fts3_simple_tokenizer_module()),
        (&PORTER.base, fts3_porter_tokenizer_module()),
        (&UNICODE.base, fts3_unicode_tokenizer()),
    ]
}

#[derive(Default)]
pub(super) struct TokenizerHost {
    enabled: AtomicBool,
    foreign: Mutex<HashMap<usize, Weak<dyn TokenizerModule>>>,
}

impl TokenizerHost {
    pub(super) fn set_enabled(&self, enabled: bool) {
        self.enabled.store(enabled, Ordering::Relaxed);
    }
}

fn address(pointer: *const Module) -> usize {
    pointer.expose_provenance()
}

impl TokenizerSqlHost for TokenizerHost {
    fn tokenizer_enabled(&self) -> bool {
        self.enabled.load(Ordering::Relaxed)
    }

    fn pointer_blob_size(&self) -> usize {
        size_of::<usize>()
    }

    fn decode_pointer_blob(&self, blob: &[u8]) -> DbResult<Option<TokenizerModuleRef>> {
        let id = usize::from_ne_bytes(blob.try_into().map_err(|_| malformed())?);
        if id == 0 {
            return Ok(None);
        }
        for (pointer, module) in builtins() {
            if address(pointer) == id {
                return Ok(Some(module));
            }
        }

        if !id.is_multiple_of(align_of::<Module>()) {
            return Err(malformed());
        }
        let mut foreign = self.foreign.lock().expect("C tokenizer registry");
        if let Some(module) = foreign.get(&id).and_then(Weak::upgrade) {
            return Ok(Some(module));
        }
        foreign.retain(|_, module| module.strong_count() != 0);
        foreign.try_reserve(1)?;
        let module: TokenizerModuleRef = Arc::new(ForeignModule(CallbackArg(
            ptr::with_exposed_provenance_mut::<c_void>(id),
        )));
        foreign.insert(id, Arc::downgrade(&module));
        Ok(Some(module))
    }

    fn encode_pointer_blob(&self, module: Option<&TokenizerModuleRef>) -> DbResult<Vec<u8>> {
        let id = if let Some(module) = module {
            match builtins()
                .into_iter()
                .find(|(_, native)| Arc::ptr_eq(native, module))
            {
                Some((pointer, _)) => address(pointer),
                None => self
                    .foreign
                    .lock()
                    .expect("C tokenizer registry")
                    .iter()
                    .find_map(|(&id, candidate)| {
                        candidate
                            .upgrade()
                            .filter(|candidate| Arc::ptr_eq(candidate, module))
                            .map(|_| id)
                    })
                    .ok_or_else(malformed)?,
            }
        } else {
            0
        };
        let mut output = Vec::new();
        output.try_reserve_exact(size_of::<usize>())?;
        output.extend_from_slice(&id.to_ne_bytes());
        Ok(output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::connection::{sqlite3_close, sqlite3_open};
    use crate::exec::sqlite3_exec;
    use crate::sqlite3::{
        SQLITE_DBCONFIG_ENABLE_FTS3_TOKENIZER, SQLITE_TRANSIENT, sqlite3, sqlite3_stmt,
    };
    use crate::statement::{
        sqlite3_bind_blob, sqlite3_bind_text, sqlite3_column_blob, sqlite3_column_bytes,
        sqlite3_column_text, sqlite3_finalize, sqlite3_prepare_v2, sqlite3_step,
    };
    use std::ffi::CStr;

    #[repr(C)]
    struct TestCursor {
        tokenizer: TokenizerPtr,
        length: c_int,
        read: bool,
    }

    unsafe extern "C" fn create(
        _: c_int,
        _: *const *const c_char,
        out: *mut TokenizerPtr,
    ) -> c_int {
        unsafe { out.write(Box::into_raw(Box::new(ptr::null()))) };
        0
    }

    unsafe extern "C" fn destroy(tokenizer: TokenizerPtr) -> c_int {
        drop(unsafe { Box::from_raw(tokenizer) });
        0
    }

    unsafe extern "C" fn open(
        tokenizer: TokenizerPtr,
        text: *const c_char,
        length: c_int,
        out: *mut CursorPtr,
    ) -> c_int {
        if !ptr::eq(unsafe { tokenizer.read() }, &TEST_MODULE.base) {
            return ResultCode::ERROR.0;
        }
        let length = if length < 0 {
            unsafe { CStr::from_ptr(text) }.to_bytes().len() as c_int
        } else {
            length
        };
        let cursor = Box::new(TestCursor {
            tokenizer: ptr::null_mut(),
            length,
            read: false,
        });
        unsafe { out.write(Box::into_raw(cursor).cast()) };
        0
    }

    unsafe extern "C" fn close(cursor: CursorPtr) -> c_int {
        drop(unsafe { Box::from_raw(cursor.cast::<TestCursor>()) });
        0
    }

    unsafe extern "C" fn next(
        cursor: CursorPtr,
        text: *mut *const c_char,
        length: *mut c_int,
        start: *mut c_int,
        end: *mut c_int,
        position: *mut c_int,
    ) -> c_int {
        let cursor = unsafe { &mut *cursor.cast::<TestCursor>() };
        if cursor.tokenizer.is_null() {
            return ResultCode::ERROR.0;
        }
        if cursor.read {
            return ResultCode::DONE.0;
        }
        cursor.read = true;
        unsafe {
            text.write(c"custom".as_ptr());
            length.write(6);
            start.write(0);
            end.write(cursor.length);
            position.write(0);
        }
        0
    }

    static TEST_MODULE: ModuleV1 = ModuleV1 {
        base: Module {
            version: 0,
            create: Some(create),
            destroy: Some(destroy),
            open: Some(open),
            close: Some(close),
            next: Some(next),
        },
        language_id: None,
    };

    unsafe fn prepare(db: *mut sqlite3, sql: &CStr) -> *mut sqlite3_stmt {
        let mut stmt = ptr::null_mut();
        assert_eq!(
            unsafe { sqlite3_prepare_v2(db, sql.as_ptr(), -1, &mut stmt, ptr::null_mut()) },
            0,
        );
        stmt
    }

    unsafe fn check_blob(stmt: *mut sqlite3_stmt, expected: &[u8]) {
        assert_eq!(
            unsafe { sqlite3_column_bytes(stmt, 0) } as usize,
            expected.len()
        );
        let data = unsafe { sqlite3_column_blob(stmt, 0) }.cast::<u8>();
        assert!(!data.is_null());
        assert_eq!(
            unsafe { slice::from_raw_parts(data, expected.len()) },
            expected
        );
    }

    #[test]
    fn bound_tokenizer_pointer_round_trips_and_tokenizes() {
        unsafe {
            let mut db = ptr::null_mut();
            assert_eq!(sqlite3_open(c":memory:".as_ptr(), &mut db), 0);
            let blob = address(&TEST_MODULE.base).to_ne_bytes();
            let stmt = prepare(db, c"SELECT fts3_tokenizer(?1, ?2)");
            assert_eq!(
                sqlite3_bind_text(stmt, 1, c"probe".as_ptr(), -1, SQLITE_TRANSIENT),
                0
            );
            assert_eq!(
                sqlite3_bind_blob(
                    stmt,
                    2,
                    blob.as_ptr().cast(),
                    blob.len() as i32,
                    SQLITE_TRANSIENT
                ),
                0,
            );
            assert_eq!(sqlite3_step(stmt), ResultCode::ROW.0);
            check_blob(stmt, &blob);
            assert_eq!(sqlite3_finalize(stmt), 0);

            let sql = c"SELECT fts3_tokenizer('probe')";
            let stmt = prepare(db, sql);
            assert_eq!(sqlite3_step(stmt), ResultCode::ROW.0);
            assert!(sqlite3_column_blob(stmt, 0).is_null());
            assert_eq!(sqlite3_finalize(stmt), 0);
            let mut enabled: c_int = 0;
            assert_eq!(
                crate::sqlite3::sqlite3_db_config(
                    db,
                    SQLITE_DBCONFIG_ENABLE_FTS3_TOKENIZER,
                    1,
                    &mut enabled as *mut c_int
                ),
                0,
            );
            assert_eq!(enabled, 1);
            let stmt = prepare(db, sql);
            assert_eq!(sqlite3_step(stmt), ResultCode::ROW.0);
            check_blob(stmt, &blob);
            assert_eq!(sqlite3_finalize(stmt), 0);

            assert_eq!(
                sqlite3_exec(
                    db,
                    c"CREATE VIRTUAL TABLE tokens USING fts3tokenize(probe)".as_ptr(),
                    None,
                    ptr::null_mut(),
                    ptr::null_mut()
                ),
                0,
            );
            let stmt = prepare(db, c"SELECT token FROM tokens WHERE input = 'original'");
            assert_eq!(sqlite3_step(stmt), ResultCode::ROW.0);
            let text = sqlite3_column_text(stmt, 0);
            assert!(!text.is_null());
            assert_eq!(CStr::from_ptr(text.cast()), c"custom");
            assert_eq!(sqlite3_step(stmt), ResultCode::DONE.0);
            assert_eq!(sqlite3_finalize(stmt), 0);
            assert_eq!(sqlite3_close(db), 0);
        }
    }
}
