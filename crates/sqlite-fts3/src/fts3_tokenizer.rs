use crate::fts3_hash::{Fts3Hash, FTS3_HASH_STRING};
use crate::fts3_porter::fts3_porter_tokenizer_module;
use crate::fts3_tokenize_vtab::Fts3TokenizeModule;
use crate::fts3_tokenizer1::fts3_simple_tokenizer_module;
use core::sqliteint::{
    Affinity, DbError, DbResult, Encoding, FuncDef, FunctionImplementation, FunctionValue,
    ResultCode, Value, SQLITE_FUNC_DIRECT, SQLITE_FUNC_UNSAFE,
};
use std::sync::{Arc, RwLock};
use std::{fmt, ops::Range};

pub const SQLITE_FTS3_TOKENIZER_NAME: &[u8] = b"fts3_tokenizer";

pub type TokenizerModuleRef = Arc<dyn TokenizerModule>;
pub type TokenizerInstance = Box<dyn Tokenizer>;

pub trait TokenizerModule: Send + Sync {
    fn version(&self) -> i32 {
        0
    }

    fn create(&self, arguments: &[&[u8]]) -> DbResult<TokenizerInstance>;
}

/// The raw instance callbacks. Use `ConfiguredTokenizer` to retain the instance
/// and its module while a cursor is open.
pub trait Tokenizer: Send + Sync {
    fn open(&self, input: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>>;
}

/// A cursor owns its input lease. Dropping it closes the tokenization.
pub trait TokenizerCursor: Send {
    fn next(&mut self) -> DbResult<Option<Token<'_>>>;

    /// Fetch a token while rendering snippet text. A legacy adapter initializes
    /// the `xNext` token-length output to -1 on every call through this method.
    fn next_for_snippet(&mut self) -> DbResult<Option<Token<'_>>> {
        self.next()
    }

    fn set_language_id(&mut self, _language_id: i32) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::MISUSE,
            "tokenizer has no language-id callback",
        ))
    }
}

#[derive(Clone)]
pub struct ConfiguredTokenizer {
    state: Arc<ConfiguredTokenizerState>,
}

struct ConfiguredTokenizerState {
    instance: TokenizerInstance,
    module: TokenizerModuleRef,
}

pub struct TokenizerCursorLease {
    // Drop the cursor before releasing its instance and module.
    cursor: Box<dyn TokenizerCursor>,
    _tokenizer: Arc<ConfiguredTokenizerState>,
}

impl TokenizerCursor for TokenizerCursorLease {
    fn next(&mut self) -> DbResult<Option<Token<'_>>> {
        self.cursor.next()
    }

    fn next_for_snippet(&mut self) -> DbResult<Option<Token<'_>>> {
        self.cursor.next_for_snippet()
    }

    fn set_language_id(&mut self, language_id: i32) -> DbResult<()> {
        self.cursor.set_language_id(language_id)
    }
}

impl ConfiguredTokenizer {
    pub fn create(module: TokenizerModuleRef, arguments: &[&[u8]]) -> DbResult<Self> {
        let instance = module.create(arguments)?;
        Ok(Self {
            state: Arc::new(ConfiguredTokenizerState { instance, module }),
        })
    }

    pub fn version(&self) -> i32 {
        self.state.module.version()
    }

    pub fn open(&self, input: TokenizerInput) -> DbResult<TokenizerCursorLease> {
        Ok(TokenizerCursorLease {
            cursor: self.state.instance.open(input)?,
            _tokenizer: Arc::clone(&self.state),
        })
    }
}

#[derive(Clone)]
pub struct TokenizerInput {
    bytes: Option<(Arc<Vec<u8>>, Range<usize>)>,
    nul_terminated: bool,
}

impl fmt::Debug for TokenizerInput {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("TokenizerInput")
            .field("bytes", &self.bytes())
            .field("legacy_len", &self.legacy_len())
            .finish()
    }
}

impl TokenizerInput {
    pub fn from_shared(bytes: Arc<Vec<u8>>) -> DbResult<Self> {
        let len = bytes.len();
        Self::from_shared_range(bytes, 0..len)
    }

    pub(crate) fn from_shared_range(bytes: Arc<Vec<u8>>, range: Range<usize>) -> DbResult<Self> {
        if bytes.get(range.clone()).is_none() {
            return Err(DbError::new(
                ResultCode::RANGE,
                "tokenizer input range is out of bounds",
            ));
        }
        input_len(range.len())?;
        Ok(Self {
            bytes: Some((bytes, range)),
            nul_terminated: false,
        })
    }

    pub fn from_bytes(bytes: Option<&[u8]>) -> DbResult<Self> {
        match bytes {
            Some(bytes) => {
                input_len(bytes.len())?;
                Ok(Self {
                    bytes: Some((Arc::new(copy_bytes(bytes)?), 0..bytes.len())),
                    nul_terminated: false,
                })
            }
            None => Ok(Self {
                bytes: None,
                nul_terminated: false,
            }),
        }
    }

    pub fn from_c_string(bytes: Option<&[u8]>) -> DbResult<Self> {
        Ok(Self {
            nul_terminated: true,
            ..Self::from_bytes(bytes.map(c_string))?
        })
    }

    /// The length argument to legacy `xOpen`: -1 requests NUL termination.
    /// `bytes()` exposes only the input data, without the trailing terminator.
    pub fn legacy_len(&self) -> i32 {
        if self.nul_terminated {
            -1
        } else {
            self.bytes().map_or(0, |bytes| bytes.len() as i32)
        }
    }

    pub fn bytes(&self) -> Option<&[u8]> {
        self.bytes
            .as_ref()
            .map(|(bytes, range)| &bytes[range.clone()])
    }
}

fn input_len(len: usize) -> DbResult<()> {
    i32::try_from(len)
        .map(|_| ())
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "string or blob too big"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token<'a> {
    pub text: &'a [u8],
    pub start: i32,
    pub end: i32,
    pub position: i32,
}

pub(crate) struct ByteTokenizerCursor {
    input: TokenizerInput,
    offset: usize,
    position: i32,
    token: Vec<u8>,
}

impl ByteTokenizerCursor {
    pub(crate) fn new(input: TokenizerInput) -> Self {
        Self {
            input,
            offset: 0,
            position: 0,
            token: Vec::new(),
        }
    }

    pub(crate) fn next(
        &mut self,
        is_delimiter: impl Fn(u8) -> bool,
        normalize: impl FnOnce(&[u8], &mut Vec<u8>),
    ) -> DbResult<Option<Token<'_>>> {
        let bytes = self.input.bytes().unwrap_or_default();
        while bytes.get(self.offset).is_some_and(|&b| is_delimiter(b)) {
            self.offset += 1;
        }
        let start = self.offset;
        while bytes.get(self.offset).is_some_and(|&b| !is_delimiter(b)) {
            self.offset += 1;
        }
        if self.offset == start {
            return Ok(None);
        }
        self.token.clear();
        let raw = &bytes[start..self.offset];
        if self.token.capacity() < raw.len() {
            self.token.try_reserve_exact(raw.len() + 20)?;
        }
        normalize(raw, &mut self.token);
        let token = Token {
            text: &self.token,
            start: start as i32,
            end: self.offset as i32,
            position: self.position,
        };
        self.position += 1;
        Ok(Some(token))
    }
}

pub(crate) fn c_string(input: &[u8]) -> &[u8] {
    input.split(|&byte| byte == 0).next().unwrap_or_default()
}

pub(crate) fn copy_bytes(input: &[u8]) -> DbResult<Vec<u8>> {
    let mut result = Vec::new();
    result.try_reserve_exact(input.len())?;
    result.extend_from_slice(input);
    Ok(result)
}

pub fn fts3_is_id_char(byte: u8) -> bool {
    !byte.is_ascii() || byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'$')
}

pub fn fts3_next_token(input: &[u8]) -> Option<Range<usize>> {
    let start = input
        .iter()
        .take_while(|&&byte| byte != 0)
        .position(|&b| fts3_is_id_char(b) || matches!(b, b'\'' | b'"' | b'`' | b'['))?;
    let quote = input[start];
    let mut end = start + 1;
    match quote {
        b'\'' | b'"' | b'`' => {
            while let Some(&next) = input.get(end).filter(|&&byte| byte != 0) {
                end += 1;
                if next == quote {
                    if input.get(end) != Some(&quote) {
                        break;
                    }
                    end += 1;
                }
            }
        }
        b'[' => {
            while let Some(&next) = input.get(end).filter(|&&byte| byte != 0) {
                end += 1;
                if next == b']' {
                    break;
                }
            }
        }
        _ => {
            while input.get(end).copied().is_some_and(fts3_is_id_char) {
                end += 1;
            }
        }
    }
    Some(start..end)
}

pub(crate) fn dequote_argument(input: &[u8]) -> DbResult<Vec<u8>> {
    let input = c_string(input);
    let quote = match input.first() {
        Some(b'[') => b']',
        Some(&quote @ (b'\'' | b'"' | b'`')) => quote,
        _ => return copy_bytes(input),
    };
    let mut result = Vec::new();
    result.try_reserve_exact(input.len() - 1)?;
    let mut tail = input[1..].iter().copied().peekable();
    while let Some(byte) = tail.next() {
        if byte == quote {
            if tail.peek() != Some(&quote) {
                break;
            }
            tail.next();
        }
        result.push(byte);
    }
    Ok(result)
}

fn tokenizer_key(name: &[u8]) -> DbResult<Vec<u8>> {
    let mut key = Vec::new();
    key.try_reserve_exact(
        name.len()
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::NOMEM, "tokenizer name length overflow"))?,
    )?;
    key.extend_from_slice(name);
    key.push(0);
    Ok(key)
}

pub(crate) fn unknown_tokenizer(name: Option<&[u8]>) -> DbResult<DbError> {
    let mut message = copy_bytes(b"unknown tokenizer: ")?;
    let name = name.map_or(&[] as &[u8], c_string);
    message.try_reserve_exact(name.len())?;
    message.extend_from_slice(name);
    Ok(DbError::from_bytes(ResultCode::ERROR, message))
}

pub struct TokenizerRegistry {
    modules: RwLock<Fts3Hash<'static, TokenizerModuleRef>>,
}

impl Default for TokenizerRegistry {
    fn default() -> Self {
        Self {
            modules: RwLock::new(Fts3Hash::new(FTS3_HASH_STRING)),
        }
    }
}

fn poisoned_registry() -> DbError {
    DbError::new(
        ResultCode::INTERNAL,
        "FTS3 tokenizer registry lock poisoned",
    )
}

impl TokenizerRegistry {
    /// Full FTS3 initialization adds unicode61 from the Unicode tokenizer module.
    pub fn with_simple_and_porter() -> DbResult<Self> {
        let registry = Self::default();
        registry.replace(b"simple", Some(fts3_simple_tokenizer_module()))?;
        registry.replace(b"porter", Some(fts3_porter_tokenizer_module()))?;
        Ok(registry)
    }

    pub fn find(&self, name: &[u8]) -> DbResult<Option<TokenizerModuleRef>> {
        let key = tokenizer_key(name)?;
        Ok(self
            .modules
            .read()
            .map_err(|_| poisoned_registry())?
            .find(&key)
            .cloned())
    }

    pub fn query(&self, name: &[u8]) -> DbResult<TokenizerModuleRef> {
        match self.find(name)? {
            Some(module) => Ok(module),
            None => Err(unknown_tokenizer(Some(name))?),
        }
    }

    pub fn replace(
        &self,
        name: &[u8],
        module: Option<TokenizerModuleRef>,
    ) -> DbResult<Option<TokenizerModuleRef>> {
        let key = tokenizer_key(name)?;
        self.modules
            .write()
            .map_err(|_| poisoned_registry())?
            .insert(key.into(), module.clone())
    }
}

pub fn fts3_init_tokenizer(
    registry: &TokenizerRegistry,
    specification: &[u8],
) -> DbResult<ConfiguredTokenizer> {
    let specification = c_string(specification);
    let name_range = fts3_next_token(specification).unwrap_or(0..0);
    let name = dequote_argument(&specification[name_range.clone()])?;
    let module = registry.query(&name)?;
    // The C parser replaces the first byte after each token with a terminator.
    let mut remainder = specification.get(name_range.end + 1..).unwrap_or_default();
    let mut arguments = Vec::new();
    while let Some(range) = fts3_next_token(remainder) {
        arguments.try_reserve(1)?;
        arguments.push(dequote_argument(&remainder[range.clone()])?);
        remainder = remainder.get(range.end + 1..).unwrap_or_default();
    }
    let mut refs = Vec::new();
    refs.try_reserve_exact(arguments.len())?;
    refs.extend(arguments.iter().map(Vec::as_slice));
    ConfiguredTokenizer::create(module, &refs)
        .map_err(|error| DbError::new(error.code, "unknown tokenizer"))
}

/// The connection owns registration; FTS3 never accesses the engine object graph.
pub trait Fts3Registry {
    fn register_scalar(&mut self, definition: FuncDef) -> DbResult<()>;
    fn register_tokenize_module(&mut self, module: Fts3TokenizeModule) -> DbResult<()>;
}

/// Legacy tokenizer pointer BLOBs are interpreted only by the C-ABI adapter.
/// An adapter must return the same module identity when it decodes an alias.
pub trait TokenizerSqlHost: Send + Sync {
    fn tokenizer_enabled(&self) -> bool;
    fn pointer_blob_size(&self) -> usize;
    fn decode_pointer_blob(&self, blob: &[u8]) -> DbResult<Option<TokenizerModuleRef>>;
    fn encode_pointer_blob(&self, module: Option<&TokenizerModuleRef>) -> DbResult<Vec<u8>>;
}

pub fn fts3_tokenizer_func(
    registry: &TokenizerRegistry,
    host: &dyn TokenizerSqlHost,
    args: &[FunctionValue<'_>],
) -> DbResult<Option<Vec<u8>>> {
    let (name, registration) = match args {
        [name] => (*name, None),
        [name, registration] => (*name, Some(*registration)),
        _ => {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "invalid fts3_tokenizer arity",
            ))
        }
    };
    let mut name_cell = name.copy_cell()?;
    let name_text = name_cell.value_text(Encoding::Utf8)?;
    let output_enabled = host.tokenizer_enabled() || name.is_from_bind();
    let (module, registration_failed) = if let Some(registration) = registration {
        if !host.tokenizer_enabled() && !registration.is_from_bind() {
            return Err(DbError::new(ResultCode::ERROR, "fts3tokenize disabled"));
        }
        let mut cell = registration.copy_cell()?;
        let blob_size = cell.value_bytes(Encoding::Utf8)?;
        let Some(name_text) = name_text.filter(|_| blob_size == host.pointer_blob_size()) else {
            return Err(DbError::new(ResultCode::ERROR, "argument type mismatch"));
        };
        // value_bytes performs any required coercion first. Blob extraction
        // then expands zero tails without translating an existing byte payload.
        cell.cast(Affinity::Blob, Encoding::Utf8)?;
        let Value::Blob(blob) = cell.into_value()? else {
            return Err(DbError::new(ResultCode::ERROR, "argument type mismatch"));
        };
        let module = host.decode_pointer_blob(&blob)?;
        let failed = match registry.replace(name_text, module.clone()) {
            Ok(Some(old)) => module.as_ref().is_some_and(|new| Arc::ptr_eq(&old, new)),
            Ok(None) => module.is_none(),
            Err(error) if error.code == ResultCode::NOMEM => true,
            Err(error) => return Err(error),
        };
        (module, failed)
    } else {
        let module = match name_text {
            Some(text) => registry.find(text)?,
            None => None,
        };
        let Some(module) = module else {
            return Err(unknown_tokenizer(name_text)?);
        };
        (Some(module), false)
    };
    if registration_failed {
        if output_enabled {
            let mut blob = host.encode_pointer_blob(module.as_ref())?;
            blob.truncate(c_string(&blob).len());
            return Err(DbError::from_bytes(ResultCode::ERROR, blob));
        }
        Err(DbError::new(ResultCode::ERROR, "out of memory"))
    } else if output_enabled {
        Ok(Some(host.encode_pointer_blob(module.as_ref())?))
    } else {
        Ok(None)
    }
}

pub fn fts3_init_hash_table(
    registry: &mut impl Fts3Registry,
    modules: Arc<TokenizerRegistry>,
    host: Arc<dyn TokenizerSqlHost>,
    name: &[u8],
) -> DbResult<()> {
    let name = Arc::<[u8]>::from(copy_bytes(name)?);
    for arity in [1, 2] {
        let modules = Arc::clone(&modules);
        let host = Arc::clone(&host);
        registry.register_scalar(FuncDef {
            name: Arc::clone(&name),
            arity,
            encoding: Encoding::Utf8,
            flags: Encoding::Utf8 as u32 | SQLITE_FUNC_DIRECT | SQLITE_FUNC_UNSAFE,
            implementation: FunctionImplementation::Scalar(Arc::new(move |context, args| {
                match fts3_tokenizer_func(&modules, host.as_ref(), args) {
                    Ok(Some(output)) => context.set_result_transient(&output, None),
                    Ok(None) => context.set_result(Value::Null),
                    Err(error) if error.code == ResultCode::NOMEM => context.set_error_nomem(),
                    Err(error) => context.set_error(error),
                }
            })),
            destructor: None,
        })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::vdbemem::{Mem, ValueSettings};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::Mutex;

    #[test]
    fn shared_input_range_keeps_the_backing_bytes_without_exposing_neighbors() {
        let bytes = Arc::new(b"a\"b\"c".to_vec());
        let input = TokenizerInput::from_shared_range(Arc::clone(&bytes), 2..3).unwrap();
        assert!(Arc::ptr_eq(&input.bytes.as_ref().unwrap().0, &bytes));
        let error = TokenizerInput::from_shared_range(Arc::clone(&bytes), 2..6).unwrap_err();
        assert_eq!(error.code, ResultCode::RANGE);
        drop(bytes);
        assert_eq!(input.bytes(), Some(&b"b"[..]));
    }

    #[test]
    fn specification_uses_fts_identifier_and_quote_rules() {
        assert_eq!(fts3_next_token(b" / _x$\xff!"), Some(3..7));
        assert_eq!(fts3_next_token(b"== 'a''b' x"), Some(3..9));
        assert_eq!(fts3_next_token(b"::[a]] b"), Some(2..5));
        assert_eq!(fts3_next_token(b"\"unterminated\0xx"), Some(0..13));
        assert_eq!(fts3_next_token(b"  \0simple"), None);

        let registry = TokenizerRegistry::with_simple_and_porter().unwrap();
        let tokenizer = fts3_init_tokenizer(&registry, b" .. 'simple' unused ',;'").unwrap();
        let input = TokenizerInput::from_bytes(Some(b"A,B;C D")).unwrap();
        let mut cursor = tokenizer.open(input).unwrap();
        assert_eq!(cursor.next().unwrap().unwrap().text, b"a");
        assert_eq!(cursor.next().unwrap().unwrap().text, b"b");
        assert_eq!(cursor.next().unwrap().unwrap().text, b"c d");
        assert!(cursor.next().unwrap().is_none());
        let Err(error) = fts3_init_tokenizer(&registry, b"'Simple'") else {
            panic!("tokenizer names must be case-sensitive");
        };
        assert_eq!(error.message_bytes(), b"unknown tokenizer: Simple");
        let Err(error) = fts3_init_tokenizer(&registry, b"simple unused '\xff'") else {
            panic!("non-ASCII delimiter was accepted");
        };
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"unknown tokenizer");
    }

    struct TestHost {
        enabled: AtomicBool,
        simple: TokenizerModuleRef,
        width: usize,
    }

    impl TokenizerSqlHost for TestHost {
        fn tokenizer_enabled(&self) -> bool {
            self.enabled.load(Ordering::Relaxed)
        }

        fn pointer_blob_size(&self) -> usize {
            self.width
        }

        fn decode_pointer_blob(&self, blob: &[u8]) -> DbResult<Option<TokenizerModuleRef>> {
            match blob {
                [0, tail @ ..] if blob.len() == self.width && tail.iter().all(|&b| b == 0) => {
                    Ok(None)
                }
                [1, tail @ ..] if blob.len() == self.width && tail.iter().all(|&b| b == 0) => {
                    Ok(Some(Arc::clone(&self.simple)))
                }
                _ => Err(DbError::new(ResultCode::ERROR, "invalid test token")),
            }
        }

        fn encode_pointer_blob(&self, module: Option<&TokenizerModuleRef>) -> DbResult<Vec<u8>> {
            let mut blob = vec![0; self.width];
            match module {
                None => {}
                Some(module) if Arc::ptr_eq(module, &self.simple) => blob[0] = 1,
                Some(_) => return Err(DbError::new(ResultCode::ERROR, "unknown test token")),
            }
            Ok(blob)
        }
    }

    fn sql_name(name: &[u8], bound: bool) -> Mem<'static> {
        let value = Value::Text {
            bytes: name.to_vec(),
            encoding: Encoding::Utf8,
        };
        if bound {
            Mem::from_bound_value(value, ValueSettings::default())
        } else {
            Mem::from_value(value, ValueSettings::default())
        }
    }

    #[test]
    fn sql_queries_and_registration_apply_bind_checks_to_different_arguments() {
        let registry = TokenizerRegistry::with_simple_and_porter().unwrap();
        let host = TestHost {
            enabled: AtomicBool::new(false),
            simple: registry.query(b"simple").unwrap(),
            width: 1,
        };
        let literal = sql_name(b"simple", false);
        let bound = sql_name(b"simple", true);
        let call = |args: &[FunctionValue<'_>]| fts3_tokenizer_func(&registry, &host, args);
        assert_eq!(call(&[literal.callback_value()]).unwrap(), None);
        assert_eq!(call(&[bound.callback_value()]).unwrap(), Some(vec![1]));

        let alias = sql_name(b"alias", false);
        let bound_alias = sql_name(b"alias", true);
        let pointer = Mem::from_value(Value::Blob(vec![1]), ValueSettings::default());
        assert_eq!(
            call(&[bound_alias.callback_value(), pointer.callback_value()])
                .unwrap_err()
                .message_bytes(),
            b"fts3tokenize disabled",
        );
        let bound_pointer = Mem::from_bound_value(Value::Blob(vec![1]), ValueSettings::default());
        let register = [alias.callback_value(), bound_pointer.callback_value()];
        assert_eq!(call(&register).unwrap(), None);
        assert_eq!(
            call(&[bound_alias.callback_value()]).unwrap(),
            Some(vec![1])
        );
        assert_eq!(
            call(&register).unwrap_err().message_bytes(),
            b"out of memory"
        );

        host.enabled.store(true, Ordering::Relaxed);
        let wrong_width = Mem::from_value(Value::Blob(vec![0, 0]), ValueSettings::default());
        assert_eq!(
            call(&[alias.callback_value(), wrong_width.callback_value()])
                .unwrap_err()
                .message_bytes(),
            b"argument type mismatch",
        );
        let null_pointer = Mem::from_value(Value::Blob(vec![0]), ValueSettings::default());
        assert_eq!(
            call(&[alias.callback_value(), null_pointer.callback_value()]).unwrap(),
            Some(vec![0]),
        );
        assert_eq!(
            call(&[alias.callback_value()]).unwrap_err().message_bytes(),
            b"unknown tokenizer: alias"
        );
    }

    #[test]
    fn registration_preserves_pointer_width_after_blob_coercion() {
        let registry = TokenizerRegistry::with_simple_and_porter().unwrap();
        let host = TestHost {
            enabled: AtomicBool::new(true),
            simple: registry.query(b"simple").unwrap(),
            width: 8,
        };
        let alias = sql_name(b"alias", false);
        let mut utf16_blob = Mem::from_value(Value::Blob(vec![0; 8]), ValueSettings::default());
        utf16_blob.change_encoding(Encoding::Utf16Le).unwrap();
        let zero_tail = Mem::from_value(
            Value::BlobWithZeros {
                prefix: vec![0; 2],
                tail: 6,
            },
            ValueSettings::default(),
        );
        let utf16_text = Mem::from_value(
            Value::Text {
                bytes: vec![0; 16],
                encoding: Encoding::Utf16Le,
            },
            ValueSettings::default(),
        );
        for pointer in [&utf16_blob, &zero_tail, &utf16_text] {
            registry
                .replace(b"alias", Some(Arc::clone(&host.simple)))
                .unwrap();
            assert_eq!(
                fts3_tokenizer_func(
                    &registry,
                    &host,
                    &[alias.callback_value(), pointer.callback_value()],
                )
                .unwrap(),
                Some(vec![0; 8])
            );
            assert!(registry.find(b"alias").unwrap().is_none());
        }
    }

    #[test]
    fn missing_tokenizer_removal_reports_the_reference_diagnostic_for_each_gate() {
        let registry = TokenizerRegistry::with_simple_and_porter().unwrap();
        let host = TestHost {
            enabled: AtomicBool::new(false),
            simple: registry.query(b"simple").unwrap(),
            width: std::mem::size_of::<usize>(),
        };
        let pointer = Mem::from_bound_value(Value::Blob(vec![0; host.width]), Default::default());
        for (enabled, bound_name, expected) in [
            (false, false, b"out of memory".as_slice()),
            (true, false, b"".as_slice()),
            (false, true, b"".as_slice()),
        ] {
            host.enabled.store(enabled, Ordering::Relaxed);
            let name = sql_name(b"absent", bound_name);
            let error = fts3_tokenizer_func(
                &registry,
                &host,
                &[name.callback_value(), pointer.callback_value()],
            )
            .unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert_eq!(error.message_bytes(), expected);
        }
    }

    #[test]
    fn open_cursor_closes_before_destroying_the_instance_or_module() {
        struct Callback(Arc<Mutex<Vec<&'static str>>>, &'static str);

        impl Drop for Callback {
            fn drop(&mut self) {
                self.0.lock().unwrap().push(self.1);
            }
        }

        impl TokenizerModule for Callback {
            fn create(&self, _: &[&[u8]]) -> DbResult<TokenizerInstance> {
                Ok(Box::new(Self(Arc::clone(&self.0), "destroy")))
            }
        }

        impl Tokenizer for Callback {
            fn open(&self, _: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
                Ok(Box::new(Self(Arc::clone(&self.0), "close")))
            }
        }

        impl TokenizerCursor for Callback {
            fn next(&mut self) -> DbResult<Option<Token<'_>>> {
                self.0.lock().unwrap().push("next");
                Ok(None)
            }

            fn set_language_id(&mut self, language_id: i32) -> DbResult<()> {
                assert_eq!(language_id, 42);
                self.0.lock().unwrap().push("language");
                Ok(())
            }
        }

        let log = Arc::new(Mutex::new(Vec::new()));
        let module = Arc::new(Callback(Arc::clone(&log), "release module"));
        let tokenizer = ConfiguredTokenizer::create(module, &[]).unwrap();
        let mut cursor = tokenizer
            .open(TokenizerInput::from_bytes(None).unwrap())
            .unwrap();
        drop(tokenizer);
        assert!(log.lock().unwrap().is_empty());
        cursor.set_language_id(42).unwrap();
        assert!(cursor.next().unwrap().is_none());
        drop(cursor);
        assert_eq!(
            *log.lock().unwrap(),
            ["language", "next", "close", "destroy", "release module"]
        );
    }

    #[test]
    fn registered_sql_functions_share_the_tokenize_modules_registry() {
        #[derive(Default)]
        struct Registry {
            scalars: Vec<FuncDef>,
            module: Option<Fts3TokenizeModule>,
        }
        impl Fts3Registry for Registry {
            fn register_scalar(&mut self, definition: FuncDef) -> DbResult<()> {
                self.scalars.push(definition);
                Ok(())
            }

            fn register_tokenize_module(&mut self, module: Fts3TokenizeModule) -> DbResult<()> {
                self.module = Some(module);
                Ok(())
            }
        }

        let tokenizers = Arc::new(TokenizerRegistry::with_simple_and_porter().unwrap());
        let host = Arc::new(TestHost {
            enabled: AtomicBool::new(true),
            simple: tokenizers.query(b"simple").unwrap(),
            width: 1,
        });
        let mut registry = Registry::default();
        fts3_init_hash_table(
            &mut registry,
            Arc::clone(&tokenizers),
            host,
            SQLITE_FTS3_TOKENIZER_NAME,
        )
        .unwrap();
        crate::fts3_tokenize_vtab::fts3_init_tok(&mut registry, tokenizers).unwrap();
        let [query, register] = registry.scalars.as_slice() else {
            panic!("expected both tokenizer overloads");
        };
        assert_eq!((query.arity, register.arity), (1, 2));
        assert!(registry
            .scalars
            .iter()
            .all(|fun| fun.flags & SQLITE_FUNC_DIRECT != 0));
        let alias = sql_name(b"registered", false);
        let blob = Mem::from_value(Value::Blob(vec![1]), ValueSettings::default());
        let mut result = Mem::default();
        result
            .call_scalar(
                register,
                &[alias.callback_value(), blob.callback_value()],
                None,
            )
            .unwrap();
        assert_eq!(result.into_value().unwrap(), Value::Blob(vec![1]));
        assert!(registry
            .module
            .unwrap()
            .connect(|_| Ok(()), &[b"registered"])
            .is_ok());
    }
}
