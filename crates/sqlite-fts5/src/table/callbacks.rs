//! FTS5 virtual-table callbacks and the safe extension API.

use crate::aux::sqlite3_fts5_aux_init;
use crate::buffer::{fts5_mprintf, fts5_poslist_reader_init, fts5_poslist_reader_next, BufferOps};
use crate::expr::phrases::{
    sqlite3_fts5_expr_init, Fts5ExprCursor, Fts5ExprIndex, Fts5ExprInstance, Fts5ExprOrder,
};
use crate::index::format::Fts5Index;
use crate::index::integrity::sqlite3_fts5_index_init;
use crate::index::merge::sqlite3_fts5_index_close_reader;
use crate::spine::{
    trip_match_cursors, Fts5Config, Fts5Content, Fts5CursorState, Fts5Detail, Fts5Plan, Fts5Table,
    Fts5Token, Fts5TokenCallback, Fts5TokenizeInput, Fts5TokenizeMode, Fts5Tokenizer,
    Fts5TokenizerFactory, Fts5TransactionOp,
};
use crate::storage::{Fts5ShadowDdl, Fts5Storage, Fts5StorageContext, Fts5StorageTokenizerLoader};
use crate::tokenize::{is_trigram_tokenizer, pattern_for_tokenizer, tokenizer_init};
use crate::types::{
    fts5_pos2column, fts5_pos2offset, Fts5Api, Fts5AuxiliaryRegistration, Fts5Buffer,
    Fts5ConfigState, Fts5ExtensionApi, Fts5LegacyTokenizer, Fts5LegacyTokenizerFactory,
    Fts5LegacyTokenizerRegistration, Fts5Pattern, Fts5PhraseInstance, Fts5PhraseIter,
    Fts5PhrasePosition, Fts5PoslistReader, Fts5QueryPhraseCallback, Fts5Registration,
    Fts5TokenizerInstance, Fts5TokenizerRegistration, Fts5UserData, FTS5_CORRUPT,
    FTS5_REGISTRATION_API_VERSION, FTS5_TOKENIZER_V2_VERSION,
};
use crate::varint::fts5_get_varint32;
use crate::vocab::{sqlite3_fts5_vocab_init, Fts5VocabRegistry};
use core::printf::PrintfArg::{Integer, Text};
#[cfg(test)]
use core::sqliteint::{BlobId, BlobMode, PrepareFlags, StepOutcome, VariableNumber};
use core::sqliteint::{
    DbError, DbResult, Encoding, FuncDef, FunctionContext, FunctionImplementation, FunctionStep,
    FunctionValue, ResultCode, SqlHost, StatementId, Value, SQLITE_FUNC_CONSTANT,
    SQLITE_FUNC_UNSAFE, SQLITE_RESULT_SUBTYPE, SQLITE_SUBTYPE,
};
use core::util::stricmp;
use std::cell::RefCell;
use std::ops::{ControlFlow, Deref, Range};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::LocalKey;

pub const FTS5_INSTTOKEN_SUBTYPE: u8 = 73;
pub const FTS5_MODULE_VERSION: i32 = 4;
const SOURCE_ID: &[u8] =
    b"fts5: 2026-12-05 01:22:47 504dde79e1d56638d99b3970a0f91ce224ab8d1968f70729b62730e9bc273a1b";
const API_POINTER_TAG: &[u8] = b"fts5_api_ptr";

fn range() -> DbError {
    DbError::new(ResultCode::RANGE, "FTS5 callback index out of range")
}

fn corrupt_positions() -> DbError {
    DbError::new(FTS5_CORRUPT, "malformed FTS5 position list")
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn report_error(sql: &mut dyn FunctionContext, error: DbError) {
    if error.code == ResultCode::NOMEM {
        sql.set_error_nomem();
    } else {
        sql.set_error(error);
    }
}

type LegacyFactory = Box<dyn Fts5LegacyTokenizerFactory + Send>;
type V2Factory = Box<dyn Fts5TokenizerFactory + Send>;
type FactorySlot<T> = Arc<Mutex<Option<T>>>;
type ActiveFactories<T> = RefCell<Vec<(FactorySlot<T>, Rc<T>)>>;

thread_local! {
    static ACTIVE_LEGACY: ActiveFactories<LegacyFactory> = const { RefCell::new(Vec::new()) };
    static ACTIVE_V2: ActiveFactories<V2Factory> = const { RefCell::new(Vec::new()) };
    static ACTIVE_AUX: ActiveFactories<Fts5AuxiliaryRegistration> = const { RefCell::new(Vec::new()) };
}

#[derive(Clone)]
enum NativeFactory {
    Legacy(FactorySlot<LegacyFactory>, bool),
    V2(FactorySlot<V2Factory>),
}

struct FactoryLease<T: 'static>(&'static LocalKey<ActiveFactories<T>>);

impl<T> Drop for FactoryLease<T> {
    fn drop(&mut self) {
        let (slot, factory) = self
            .0
            .with(|active| active.borrow_mut().pop().expect("active FTS5 callback"));
        let factory = Rc::into_inner(factory).expect("all FTS5 callback calls have returned");
        *slot.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = Some(factory);
    }
}

fn with_factory<T: 'static, R>(
    slot: &FactorySlot<T>,
    active_key: &'static LocalKey<ActiveFactories<T>>,
    call: impl FnOnce(&T) -> DbResult<R>,
) -> DbResult<R> {
    let (_lease, factory) = active_key.with(|active| {
        let mut active = active.borrow_mut();
        if let Some((_, factory)) = active.iter().find(|(entry, _)| Arc::ptr_eq(entry, slot)) {
            return Ok((None, Rc::clone(factory)));
        }

        // Client callbacks may be Send without Sync. The active thread can
        // borrow the same callback again without holding a lock in client code.
        active.try_reserve(1)?;
        let factory = slot
            .lock()
            .map_err(|_| DbError::new(ResultCode::ABORT, "FTS5 callback lock poisoned"))?
            .take()
            .ok_or_else(|| {
                DbError::new(
                    ResultCode::LOCKED,
                    "FTS5 callback is active on another thread",
                )
            })?;
        let factory = Rc::new(factory);
        active.push((Arc::clone(slot), Rc::clone(&factory)));
        Ok::<_, DbError>((Some(FactoryLease(active_key)), factory))
    })?;
    call(&factory)
}

impl NativeFactory {
    fn create(&self, args: &[&[u8]]) -> DbResult<Fts5TokenizerInstance> {
        match self {
            Self::Legacy(factory, _) => {
                with_factory(factory, &ACTIVE_LEGACY, |factory| factory.create(args))
                    .map(Fts5TokenizerInstance::Legacy)
            }
            Self::V2(factory) => with_factory(factory, &ACTIVE_V2, |factory| factory.create(args))
                .map(Fts5TokenizerInstance::V2),
        }
    }
}

impl Fts5LegacyTokenizerFactory for NativeFactory {
    fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Fts5LegacyTokenizer>> {
        Ok(match NativeFactory::create(self, args)? {
            Fts5TokenizerInstance::Legacy(instance) => instance,
            Fts5TokenizerInstance::V2(instance) => Box::new(LegacyView(instance)),
        })
    }
}

impl Fts5TokenizerFactory for NativeFactory {
    fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> {
        Ok(match NativeFactory::create(self, args)? {
            Fts5TokenizerInstance::V2(instance) => instance,
            instance => Box::new(instance),
        })
    }
}

struct LegacyView(Box<dyn Fts5Tokenizer>);

impl Fts5LegacyTokenizer for LegacyView {
    fn tokenize(
        &self,
        mode: Fts5TokenizeMode,
        text: &[u8],
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        self.0.tokenize(
            Fts5TokenizeInput {
                mode,
                text,
                locale: None,
            },
            emit,
        )
    }
}

struct TokenizerModule {
    legacy: Fts5LegacyTokenizerRegistration,
    v2: Fts5TokenizerRegistration,
    native_v2_version: Option<i32>,
}

type TokenizerNames = Vec<(Vec<u8>, NativeFactory)>;

fn name_index<T>(entries: &[(Vec<u8>, T)], name: &[u8]) -> Option<usize> {
    entries
        .iter()
        .rposition(|(entry, _)| stricmp(Some(entry), Some(name)) == 0)
}

fn tokenizer_index(entries: &TokenizerNames, name: Option<&[u8]>) -> DbResult<usize> {
    match name {
        Some(name) => name_index(entries, name),
        None => (!entries.is_empty()).then_some(0),
    }
    .ok_or_else(|| DbError::new(ResultCode::ERROR, "no such tokenizer"))
}

fn names_lock(names: &Mutex<TokenizerNames>) -> DbResult<MutexGuard<'_, TokenizerNames>> {
    names
        .lock()
        .map_err(|_| DbError::new(ResultCode::ABORT, "FTS5 tokenizer registry panicked"))
}

/// Opaque connection identity for the C API adapter. It does not own the
/// registry or any clients' callbacks.
#[derive(Clone)]
pub struct Fts5ApiHandle(Arc<()>);

impl Fts5ApiHandle {
    pub const fn version(&self) -> i32 {
        FTS5_REGISTRATION_API_VERSION
    }

    pub fn same_registry(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

/// Typed payload for the transient `fts5_api_ptr` SQL argument.
#[derive(Clone, Default)]
pub struct Fts5ApiSlot(Arc<Mutex<Option<Fts5ApiHandle>>>);

impl Fts5ApiSlot {
    pub const TAG: &'static [u8] = API_POINTER_TAG;

    pub fn take(&self) -> DbResult<Option<Fts5ApiHandle>> {
        Ok(self.lock()?.take())
    }

    fn lock(&self) -> DbResult<MutexGuard<'_, Option<Fts5ApiHandle>>> {
        self.0
            .lock()
            .map_err(|_| DbError::new(ResultCode::ABORT, "FTS5 API request panicked"))
    }
}

pub struct Fts5Registry {
    runtime: Arc<Fts5RuntimeRegistry>,
    tokenizers: Vec<TokenizerModule>,
}

type AuxiliaryEntries = Vec<(Vec<u8>, FactorySlot<Fts5AuxiliaryRegistration>)>;

/// Callback-facing state shared with the host without holding registration
/// locks across nested SQL or calls into a tokenizer or auxiliary function.
pub struct Fts5RuntimeRegistry {
    handle: Fts5ApiHandle,
    locale_header: [u8; 16],
    names: Arc<Mutex<TokenizerNames>>,
    auxiliaries: Mutex<AuxiliaryEntries>,
    phrase_scans: Mutex<Vec<Arc<PhraseScan>>>,
    next_cursor_id: AtomicI64,
}

struct PhraseScan {
    table: Arc<()>,
    needs_reseek: AtomicBool,
}

impl PhraseScan {
    fn is_for(&self, table: &Fts5CallbackStorage) -> bool {
        Arc::ptr_eq(&self.table, &table.identity)
    }
}

struct PhraseScanRegistration<'a> {
    registry: &'a Fts5RuntimeRegistry,
    scan: Arc<PhraseScan>,
}

impl Drop for PhraseScanRegistration<'_> {
    fn drop(&mut self) {
        self.registry
            .phrase_scans
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .retain(|scan| !Arc::ptr_eq(scan, &self.scan));
    }
}

impl Fts5Registry {
    pub fn new(fill_random: impl FnOnce(&mut [u8]) -> DbResult<()>) -> DbResult<Self> {
        let mut locale_header = [0; 16];
        fill_random(&mut locale_header)?;
        let (words, _) = locale_header.as_chunks_mut::<4>();
        let masks = [0xF924_976Du32, 0x1659_6E13, 0x7C80_BEAA, 0x9B03_A67F];
        for (bytes, mask) in words.iter_mut().zip(masks) {
            for (byte, mask) in bytes.iter_mut().zip(mask.to_ne_bytes()) {
                *byte ^= mask;
            }
        }
        Ok(Self {
            runtime: Arc::new(Fts5RuntimeRegistry {
                handle: Fts5ApiHandle(Arc::new(())),
                locale_header,
                names: Arc::default(),
                auxiliaries: Mutex::default(),
                phrase_scans: Mutex::default(),
                next_cursor_id: AtomicI64::default(),
            }),
            tokenizers: Vec::new(),
        })
    }

    pub fn runtime_registry(&self) -> Arc<Fts5RuntimeRegistry> {
        Arc::clone(&self.runtime)
    }

    pub fn registration_api<'a>(
        &'a mut self,
        overload: &'a mut dyn FnMut(&[u8]) -> DbResult<()>,
    ) -> Fts5RegistrationApi<'a> {
        Fts5RegistrationApi {
            registry: self,
            overload,
        }
    }
}

impl Deref for Fts5Registry {
    type Target = Fts5RuntimeRegistry;

    fn deref(&self) -> &Self::Target {
        &self.runtime
    }
}

impl Fts5RuntimeRegistry {
    pub fn handle(&self) -> Fts5ApiHandle {
        self.handle.clone()
    }

    pub fn locale_header(&self) -> &[u8; 16] {
        &self.locale_header
    }

    pub(super) fn allocate_cursor_id(&self) -> DbResult<i64> {
        self.next_cursor_id
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .map(|previous| previous + 1)
            .map_err(|_| DbError::new(ResultCode::FULL, "FTS5 cursor IDs exhausted"))
    }

    fn phrase_scans(&self) -> DbResult<MutexGuard<'_, Vec<Arc<PhraseScan>>>> {
        self.phrase_scans
            .lock()
            .map_err(|_| DbError::new(ResultCode::ABORT, "FTS5 phrase scan registry panicked"))
    }

    fn open_phrase_scan(
        &self,
        table: &Fts5CallbackStorage,
    ) -> DbResult<PhraseScanRegistration<'_>> {
        let scan = Arc::new(PhraseScan {
            table: Arc::clone(&table.identity),
            needs_reseek: AtomicBool::new(false),
        });
        let mut scans = self.phrase_scans()?;
        scans.try_reserve(1)?;
        scans.push(Arc::clone(&scan));
        Ok(PhraseScanRegistration {
            registry: self,
            scan,
        })
    }

    /// The returned ID stays valid even when a later registration shadows it.
    pub fn find_function(&self, name: &[u8]) -> Option<Fts5AuxiliaryId> {
        name_index(
            &self.auxiliaries.lock().expect("FTS5 auxiliary registry"),
            name,
        )
        .map(Fts5AuxiliaryId)
    }

    pub fn load_tokenizer(
        &self,
        name: Option<&[u8]>,
        args: &[&[u8]],
    ) -> DbResult<(Fts5TokenizerInstance, Fts5Pattern)> {
        let mut diagnostic = None;
        self.load_tokenizer_with_diagnostic(name, args, &mut diagnostic)
            .map_err(|error| diagnostic.unwrap_or(error))
    }

    pub(super) fn load_tokenizer_with_diagnostic(
        &self,
        name: Option<&[u8]>,
        args: &[&[u8]],
        diagnostic: &mut Option<DbError>,
    ) -> DbResult<(Fts5TokenizerInstance, Fts5Pattern)> {
        let factory = {
            let names = names_lock(&self.names)?;
            match tokenizer_index(&names, name) {
                Ok(index) => names[index].1.clone(),
                Err(error) => {
                    if let Some(name) = name {
                        let message = fts5_mprintf(b"no such tokenizer: %s", &[Text(Some(name))])?;
                        *diagnostic = Some(DbError::from_bytes(error.code, copy_bytes(&message)?));
                    }
                    return Err(error);
                }
            }
        };
        let instance = factory.create(args).inspect_err(|error| {
            if error.code != ResultCode::NOMEM {
                *diagnostic = Some(DbError::new(error.code, "error in tokenizer constructor"));
            }
        })?;
        let pattern =
            pattern_for_tokenizer(matches!(factory, NativeFactory::Legacy(_, true)), args)?;
        Ok((instance, pattern))
    }
}

impl Fts5Registry {
    fn register_tokenizer<T: ?Sized>(
        &mut self,
        name: &[u8],
        registration: Fts5Registration<T>,
        native_v2_version: Option<i32>,
        make_factory: impl FnOnce(Box<T>) -> NativeFactory,
    ) -> Fts5InstallResult<T> {
        let prepared = (|| {
            let name = copy_bytes(name)?;
            self.tokenizers.try_reserve(1)?;
            let mut names = names_lock(&self.runtime.names)?;
            names.try_reserve(1)?;
            Ok((name, names))
        })();
        let (name, mut names) = match prepared {
            Ok(prepared) => prepared,
            Err(error) => {
                return Err(Fts5RejectedRegistration {
                    error,
                    registration,
                })
            }
        };
        let Fts5Registration {
            implementation,
            user_data,
        } = registration;
        let factory = make_factory(implementation);
        let (legacy_data, v2_data) = match factory {
            NativeFactory::Legacy(..) => (user_data, None),
            NativeFactory::V2(_) => (None, user_data),
        };
        self.tokenizers.push(TokenizerModule {
            legacy: Fts5Registration {
                implementation: Box::new(factory.clone()),
                user_data: legacy_data,
            },
            v2: Fts5Registration {
                implementation: Box::new(factory.clone()),
                user_data: v2_data,
            },
            native_v2_version,
        });
        names.push((name, factory));
        Ok(())
    }

    fn init_tokenizers(&mut self, overload: &mut dyn FnMut(&[u8]) -> DbResult<()>) -> DbResult<()> {
        let names = Arc::downgrade(&self.names);
        tokenizer_init(&mut self.registration_api(overload), move |name, args| {
            let names = names.upgrade().ok_or_else(|| {
                DbError::new(ResultCode::MISUSE, "FTS5 tokenizer registry has closed")
            })?;
            let factory = {
                let entries = names_lock(&names)?;
                entries[tokenizer_index(&entries, Some(name))?].1.clone()
            };
            Fts5TokenizerFactory::create(&factory, args)
        })
    }
}

impl Drop for Fts5Registry {
    fn drop(&mut self) {
        let mut auxiliaries = std::mem::take(
            &mut *self
                .auxiliaries
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner()),
        );
        while auxiliaries.pop().is_some() {}
        self.names
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .clear();
        while self.tokenizers.pop().is_some() {}
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fts5AuxiliaryId(usize);

pub struct Fts5RegistrationApi<'a> {
    registry: &'a mut Fts5Registry,
    overload: &'a mut dyn FnMut(&[u8]) -> DbResult<()>,
}

/// On rejection the caller still owns both the implementation and client data.
pub struct Fts5RejectedRegistration<T: ?Sized> {
    pub error: DbError,
    pub registration: Fts5Registration<T>,
}

impl<T: ?Sized> std::fmt::Debug for Fts5RejectedRegistration<T> {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        output
            .debug_struct("Fts5RejectedRegistration")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}

pub type Fts5InstallResult<T> = Result<(), Fts5RejectedRegistration<T>>;

pub struct Fts5TokenizerV2Lookup<'a> {
    pub registration: &'a Fts5TokenizerRegistration,
    pub version: i32,
    pub is_native: bool,
}

impl Fts5RegistrationApi<'_> {
    pub fn create_tokenizer(
        &mut self,
        name: &[u8],
        registration: Fts5LegacyTokenizerRegistration,
    ) -> Fts5InstallResult<dyn Fts5LegacyTokenizerFactory + Send> {
        let trigram = is_trigram_tokenizer(&registration);
        self.registry
            .register_tokenizer(name, registration, None, |factory| {
                NativeFactory::Legacy(Arc::new(Mutex::new(Some(factory))), trigram)
            })
    }

    pub fn create_tokenizer_versioned(
        &mut self,
        version: i32,
        name: &[u8],
        registration: Fts5TokenizerRegistration,
    ) -> Fts5InstallResult<dyn Fts5TokenizerFactory + Send> {
        if version > FTS5_TOKENIZER_V2_VERSION {
            return Err(Fts5RejectedRegistration {
                error: DbError::new(ResultCode::ERROR, "unsupported FTS5 tokenizer API version"),
                registration,
            });
        }
        self.registry
            .register_tokenizer(name, registration, Some(version), |factory| {
                NativeFactory::V2(Arc::new(Mutex::new(Some(factory))))
            })
    }

    pub fn create_tokenizer_v2(
        &mut self,
        name: &[u8],
        registration: Fts5TokenizerRegistration,
    ) -> Fts5InstallResult<dyn Fts5TokenizerFactory + Send> {
        self.create_tokenizer_versioned(FTS5_TOKENIZER_V2_VERSION, name, registration)
    }

    pub fn find_tokenizer_v2_versioned(
        &self,
        name: Option<&[u8]>,
    ) -> DbResult<Fts5TokenizerV2Lookup<'_>> {
        let index = tokenizer_index(&*names_lock(&self.registry.names)?, name)?;
        let module = &self.registry.tokenizers[index];
        Ok(Fts5TokenizerV2Lookup {
            registration: &module.v2,
            version: module.native_v2_version.unwrap_or(0),
            is_native: module.native_v2_version.is_some(),
        })
    }

    pub fn create_function(
        &mut self,
        name: &[u8],
        registration: Fts5AuxiliaryRegistration,
    ) -> Fts5InstallResult<crate::types::Fts5ExtensionFunction> {
        let prepared = (|| {
            (self.overload)(name)?;
            let name = copy_bytes(name)?;
            let mut auxiliaries = self
                .registry
                .auxiliaries
                .lock()
                .expect("FTS5 auxiliary registry");
            auxiliaries.try_reserve(1)?;
            Ok((name, auxiliaries))
        })();
        match prepared {
            Ok((name, mut auxiliaries)) => {
                auxiliaries.push((name, Arc::new(Mutex::new(Some(registration)))));
                Ok(())
            }
            Err(error) => Err(Fts5RejectedRegistration {
                error,
                registration,
            }),
        }
    }
}

// Built-ins use this consuming trait. The concrete API above preserves
// caller ownership on rejection for client and ABI registrations.
impl Fts5Api for Fts5RegistrationApi<'_> {
    fn create_tokenizer(
        &mut self,
        name: &[u8],
        registration: Fts5LegacyTokenizerRegistration,
    ) -> DbResult<()> {
        Fts5RegistrationApi::create_tokenizer(self, name, registration)
            .map_err(|rejected| rejected.error)
    }

    fn find_tokenizer(&self, name: Option<&[u8]>) -> DbResult<&Fts5LegacyTokenizerRegistration> {
        let index = tokenizer_index(&*names_lock(&self.registry.names)?, name)?;
        Ok(&self.registry.tokenizers[index].legacy)
    }

    fn create_function(
        &mut self,
        name: &[u8],
        registration: Fts5AuxiliaryRegistration,
    ) -> DbResult<()> {
        Fts5RegistrationApi::create_function(self, name, registration)
            .map_err(|rejected| rejected.error)
    }

    fn create_tokenizer_v2(
        &mut self,
        name: &[u8],
        registration: Fts5TokenizerRegistration,
    ) -> DbResult<()> {
        Fts5RegistrationApi::create_tokenizer_v2(self, name, registration)
            .map_err(|rejected| rejected.error)
    }

    fn find_tokenizer_v2(&self, name: Option<&[u8]>) -> DbResult<&Fts5TokenizerRegistration> {
        Ok(self.find_tokenizer_v2_versioned(name)?.registration)
    }
}

pub fn shadow_name(name: &[u8]) -> bool {
    [
        b"config".as_slice(),
        b"content",
        b"data",
        b"docsize",
        b"idx",
    ]
    .iter()
    .any(|suffix| stricmp(Some(name), Some(suffix)) == 0)
}

fn encode_locale(header: &[u8; 16], locale: Option<&[u8]>, text: Option<&[u8]>) -> DbResult<Value> {
    let Some(locale) = locale.filter(|locale| locale.first().is_some_and(|&b| b != 0)) else {
        return Ok(match text {
            Some(text) => Value::Text {
                bytes: copy_bytes(text)?,
                encoding: Encoding::Utf8,
            },
            None => Value::Null,
        });
    };
    let text = text.unwrap_or_default();
    let capacity = header.len() + 1;
    let capacity = capacity
        .checked_add(locale.len())
        .and_then(|n| n.checked_add(text.len()))
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "FTS5 locale value too large"))?;
    let mut blob = Vec::new();
    blob.try_reserve_exact(capacity)?;
    blob.extend_from_slice(header);
    blob.extend_from_slice(locale);
    blob.push(0);
    blob.extend_from_slice(text);
    Ok(Value::Blob(blob))
}

fn decode_locale<'a>(blob: &'a [u8], header: &[u8; 16]) -> DbResult<(&'a [u8], &'a [u8])> {
    let payload = blob.strip_prefix(header).ok_or_else(corrupt_positions)?;
    let end = payload
        .iter()
        .position(|&byte| byte == 0)
        .ok_or_else(|| DbError::new(ResultCode::MISMATCH, "malformed fts5_locale() value"))?;
    Ok((&payload[end + 1..], &payload[..end]))
}

fn locale_function(
    header: &[u8; 16],
    locale: FunctionValue<'_>,
    text: FunctionValue<'_>,
) -> DbResult<Value> {
    let mut locale = locale.copy_cell()?;
    let mut text = text.copy_cell()?;
    encode_locale(
        header,
        locale.value_text(Encoding::Utf8)?,
        text.value_text(Encoding::Utf8)?,
    )
}

/// Connection services for installing FTS5. The connection retains `registry`
/// for the lifetime of the module, including if a later registration fails.
pub trait Fts5InitHost: Fts5VocabRegistry {
    fn register_fts5_module(&mut self, version: i32, handle: Fts5ApiHandle) -> DbResult<()>;
    fn overload_function(&mut self, name: &[u8], arity: i16) -> DbResult<()>;
    fn register_scalar(&mut self, definition: FuncDef) -> DbResult<()>;
}

pub fn sqlite3_fts5_init(
    host: &mut impl Fts5InitHost,
    registry: &mut Fts5Registry,
) -> DbResult<()> {
    host.register_fts5_module(FTS5_MODULE_VERSION, registry.handle())?;
    sqlite3_fts5_index_init(None)?;
    sqlite3_fts5_expr_init()?;
    sqlite3_fts5_aux_init(
        &mut registry.registration_api(&mut |name| host.overload_function(name, -1)),
    )?;
    registry.init_tokenizers(&mut |name| host.overload_function(name, -1))?;
    sqlite3_fts5_vocab_init(host)?;

    let handle = registry.handle();
    let header = *registry.locale_header();
    let functions: [(&[u8], i16, u32, FunctionStep); 4] = [
        (
            b"fts5",
            1,
            SQLITE_FUNC_UNSAFE,
            Arc::new(move |sql, args| {
                if let Some(Err(error)) =
                    args[0].with_pointer(Fts5ApiSlot::TAG, |slot: &Fts5ApiSlot| {
                        *slot.lock()? = Some(handle.clone());
                        Ok::<_, DbError>(())
                    })
                {
                    report_error(sql, error);
                }
            }),
        ),
        (
            b"fts5_source_id",
            0,
            SQLITE_FUNC_CONSTANT,
            Arc::new(|sql, _| {
                sql.set_result_transient(SOURCE_ID, Some(Encoding::Utf8));
            }),
        ),
        (
            b"fts5_locale",
            2,
            SQLITE_RESULT_SUBTYPE | SQLITE_SUBTYPE,
            Arc::new(
                move |sql, args| match locale_function(&header, args[0], args[1]) {
                    Ok(value) => sql.set_result(value),
                    Err(error) => report_error(sql, error),
                },
            ),
        ),
        (
            b"fts5_insttoken",
            1,
            SQLITE_RESULT_SUBTYPE,
            Arc::new(|sql, args| {
                sql.set_result_value(args[0]);
                sql.set_result_subtype(FTS5_INSTTOKEN_SUBTYPE);
            }),
        ),
    ];
    for (name, arity, flags, function) in functions {
        host.register_scalar(FuncDef {
            name: Arc::from(name),
            arity,
            encoding: Encoding::Utf8,
            flags,
            implementation: FunctionImplementation::Scalar(function),
            destructor: None,
        })?;
    }
    Ok(())
}

pub type Fts5CallbackStorage = Fts5Table<Fts5Index, Fts5Storage>;

pub struct Fts5CallbackTable<'a> {
    pub table: &'a mut Fts5CallbackStorage,
    pub state: &'a mut Fts5ConfigState,
    pub host: &'a mut dyn SqlHost,
    pub registry: &'a Fts5RuntimeRegistry,
    pub encoding: Encoding,
}

impl Fts5CallbackTable<'_> {
    pub fn transaction<'c>(
        &mut self,
        op: Fts5TransactionOp,
        cursors: impl IntoIterator<Item = &'c mut Fts5CursorState>,
    ) -> DbResult<()> {
        self.apply_transaction(Some(op), cursors)
    }

    pub fn flush<'c>(
        &mut self,
        cursors: impl IntoIterator<Item = &'c mut Fts5CursorState>,
    ) -> DbResult<()> {
        self.apply_transaction(None, cursors)
    }

    fn apply_transaction<'c>(
        &mut self,
        op: Option<Fts5TransactionOp>,
        cursors: impl IntoIterator<Item = &'c mut Fts5CursorState>,
    ) -> DbResult<()> {
        let mut phrase_state = self
            .registry
            .phrase_scans()?
            .iter()
            .any(|scan| scan.is_for(self.table))
            .then_some(Fts5CursorState {
                plan: Some(Fts5Plan::Match),
                needs_reseek: false,
            });
        // Let the same transaction dispatcher decide whether private scans
        // count as open cursors and whether they need reseeking.
        let cursors = cursors
            .into_iter()
            .map(|cursor| &mut *cursor)
            .chain(phrase_state.iter_mut());
        let result = if let Some(op) = op {
            self.table.transaction(op, self.host, cursors)
        } else {
            self.table.flush(self.host, cursors)
        };
        if phrase_state.is_some_and(|state| state.needs_reseek) {
            return result.and(self.trip_phrase_scans());
        }
        result
    }

    pub(super) fn trip_match_cursors<'c>(
        &self,
        cursors: impl IntoIterator<Item = &'c mut Fts5CursorState>,
    ) -> DbResult<()> {
        trip_match_cursors(cursors);
        self.trip_phrase_scans()
    }

    fn trip_phrase_scans(&self) -> DbResult<()> {
        for scan in self.registry.phrase_scans()?.iter() {
            if scan.is_for(self.table) {
                scan.needs_reseek.store(true, Ordering::Relaxed);
            }
        }
        Ok(())
    }

    /// Advance the expression behind an unsorted MATCH or SOURCE cursor.
    pub fn advance_match(
        &mut self,
        state: &mut Fts5CursorState,
        cursor: &mut Fts5ExprCursor,
        cache: &mut Fts5CallbackCache,
        last: i64,
    ) -> DbResult<()> {
        if state.plan == Some(Fts5Plan::Match) && self.table.config.token_data {
            cursor.clear_tokens();
        }
        if std::mem::take(&mut state.needs_reseek) {
            let current = cursor.rowid().ok_or_else(|| {
                DbError::new(ResultCode::MISUSE, "FTS5 MATCH cursor is not positioned")
            })?;
            let order = cursor.order();
            cache.reset_row();
            cursor.first(&mut self.expr_index(), current, last, order)?;
            // If the current row vanished, the inclusive seek already found
            // the next row (or EOF); stepping again would skip it.
            if cursor.rowid() != Some(current) {
                return Ok(());
            }
        }
        cache.reset_row();
        cursor.next(&mut self.expr_index(), last)
    }

    pub(super) fn with_storage<T>(
        &mut self,
        work: impl FnOnce(&mut Fts5StorageContext<'_>, &mut Fts5Index, &mut Fts5Storage) -> DbResult<T>,
    ) -> DbResult<T> {
        let registry = self.registry;
        self.with_storage_loader(&mut |name, args| registry.load_tokenizer(name, args), work)
    }

    pub(super) fn with_storage_loader<T>(
        &mut self,
        load_tokenizer: &mut Fts5StorageTokenizerLoader<'_>,
        work: impl FnOnce(&mut Fts5StorageContext<'_>, &mut Fts5Index, &mut Fts5Storage) -> DbResult<T>,
    ) -> DbResult<T> {
        work(
            &mut Fts5StorageContext {
                host: self.host,
                config: &mut self.table.config,
                state: self.state,
                locale_header: self.registry.locale_header(),
                load_tokenizer,
            },
            &mut self.table.index,
            &mut self.table.storage,
        )
    }

    pub fn prepare_rename(&mut self, name: &[u8]) -> DbResult<Fts5ShadowDdl> {
        self.table
            .storage
            .sync(&mut self.table.index, &mut self.table.config, self.host)?;
        Fts5ShadowDdl::rename(&self.table.config, self.state, name)
    }

    /// An integrity report may be returned with SQLITE_OK. Non-corruption
    /// failures still propagate, retaining their extended result code.
    pub fn integrity(
        &mut self,
        schema: &[u8],
        table: &[u8],
        error_text: impl FnOnce(ResultCode) -> &'static [u8],
    ) -> DbResult<Option<Vec<u8>>> {
        self.table.storage.integrity_diagnostic = None;
        self.table.index.diagnostic = None;
        let mut tokenizer_diagnostic = None;
        let result = self.table.storage.integrity(
            &mut Fts5StorageContext {
                host: self.host,
                config: &mut self.table.config,
                state: self.state,
                locale_header: self.registry.locale_header(),
                load_tokenizer: &mut |name, args| {
                    self.registry.load_tokenizer_with_diagnostic(
                        name,
                        args,
                        &mut tokenizer_diagnostic,
                    )
                },
            },
            &mut self.table.index,
            0,
        );
        let diagnostic = self
            .table
            .storage
            .integrity_diagnostic
            .take()
            .or(tokenizer_diagnostic)
            .or(self.table.index.diagnostic.take());
        sqlite3_fts5_index_close_reader(&mut self.table.index, self.host);
        match (result, diagnostic) {
            (Ok(()), _) => Ok(None),
            (Err(error), Some(message)) => {
                if error.code.primary() == ResultCode::CORRUPT {
                    Ok(Some(copy_bytes(message.message_bytes())?))
                } else {
                    Err(DbError::from_bytes(
                        error.code,
                        copy_bytes(message.message_bytes())?,
                    ))
                }
            }
            (Err(error), None) if error.code.primary() == ResultCode::CORRUPT => {
                let message = fts5_mprintf(
                    b"malformed inverted index for FTS5 table %s.%s",
                    &[Text(Some(schema)), Text(Some(table))],
                )?;
                Ok(Some(copy_bytes(&message)?))
            }
            (Err(error), None) => {
                let message = fts5_mprintf(
                    b"unable to validate the inverted index for FTS5 table %s.%s: %s",
                    &[
                        Text(Some(schema)),
                        Text(Some(table)),
                        Text(Some(error_text(error.code))),
                    ],
                )
                .and_then(|message| copy_bytes(&message));
                Err(match message {
                    Ok(message) => DbError::from_bytes(error.code, message),
                    Err(_) => error,
                })
            }
        }
    }

    pub(super) fn expr_index(&mut self) -> Fts5ExprIndex<'_> {
        Fts5ExprIndex {
            index: &mut self.table.index,
            host: self.host,
            config: &mut self.table.config,
            encoding: self.encoding,
        }
    }

    fn tokenize(
        &mut self,
        text: Option<&[u8]>,
        locale: Option<&[u8]>,
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        self.table.config.tokenize(
            &mut self.state.tokenizer,
            Fts5TokenizeMode::Auxiliary,
            text,
            locale,
            |name, args| self.registry.load_tokenizer(name, args),
            emit,
        )
    }
}

/// The main cursor owns its content statement and reseek flag. A private
/// query-phrase cursor uses an independent statement borrowing the same host.
pub trait Fts5ContentCursor {
    fn seek(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        storage: &mut Fts5Storage,
        rowid: i64,
        report_error: bool,
    ) -> DbResult<StatementId>;

    fn open_query(&mut self) -> DbResult<Box<dyn Fts5ContentCursor>>;

    fn close_query(
        self: Box<Self>,
        ctx: &mut Fts5StorageContext<'_>,
        storage: &mut Fts5Storage,
    ) -> DbResult<()>;
}

#[derive(Default)]
struct ColumnText {
    text: Option<Vec<u8>>,
    locale: Option<Vec<u8>>,
}

fn is_locale_blob(value: &Value, header: &[u8; 16]) -> bool {
    match value {
        Value::Blob(bytes) => bytes.len() > header.len() && bytes.starts_with(header),
        Value::BlobWithZeros { prefix, tail } => match header.strip_prefix(prefix.as_slice()) {
            Some(rest) => *tail > rest.len() as u64 && rest.iter().all(|&byte| byte == 0),
            None => prefix.starts_with(header),
        },
        Value::ZeroBlob(tail) => *tail > header.len() as u64 && header.iter().all(|&b| b == 0),
        _ => false,
    }
}

fn text_from_statement(
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    header: &[u8; 16],
    stmt: StatementId,
    column: usize,
) -> DbResult<ColumnText> {
    let slot = column + 1;
    if config.locale
        && config.content == Fts5Content::External
        && is_locale_blob(host.column(stmt, slot)?, header)
    {
        let blob = host
            .column_blob(stmt, slot)?
            .ok_or_else(|| DbError::new(ResultCode::MISMATCH, "malformed fts5_locale() value"))?;
        let (text, locale) = decode_locale(blob, header)?;
        return Ok(ColumnText {
            text: Some(copy_bytes(text)?),
            locale: Some(copy_bytes(locale)?),
        });
    }
    let text = host.column_text(stmt, slot)?.map(copy_bytes).transpose()?;
    let locale = if config.locale && config.content == Fts5Content::Normal {
        host.column_text(stmt, slot + config.columns.len())?
            .map(copy_bytes)
            .transpose()?
    } else {
        None
    };
    Ok(ColumnText { text, locale })
}

pub struct Fts5SortedPoslists<'a> {
    blob: &'a [u8],
    ranges: Vec<Range<usize>>,
}

impl<'a> Fts5SortedPoslists<'a> {
    pub fn new(blob: &'a [u8], phrases: usize, detail: Fts5Detail) -> DbResult<Self> {
        let mut ranges = Vec::new();
        if detail != Fts5Detail::None && phrases != 0 {
            ranges.try_reserve_exact(phrases)?;
            if blob.is_empty() {
                ranges.resize(phrases, 0..0);
                return Ok(Self { blob, ranges });
            }
            let mut header = 0usize;
            let mut size = 0usize;
            for _ in 1..phrases {
                let (length, bytes) = fts5_get_varint32(&blob[header..])?;
                header += usize::from(bytes);
                let end = size
                    .checked_add(length as usize)
                    .ok_or_else(corrupt_positions)?;
                ranges.push(size..end);
                size = end;
            }
            let payload = &blob[header..];
            if size > payload.len() {
                return Err(corrupt_positions());
            }
            ranges.push(size..payload.len());
            return Ok(Self {
                blob: payload,
                ranges,
            });
        }
        Ok(Self { blob, ranges })
    }

    pub(super) fn get(&self, phrase: usize) -> DbResult<&'a [u8]> {
        self.ranges
            .get(phrase)
            .and_then(|range| self.blob.get(range.clone()))
            .ok_or_else(corrupt_positions)
    }
}

#[derive(Default)]
pub struct Fts5CallbackCache {
    aux_data: Vec<(AuxDataKey, Option<Box<Fts5UserData>>)>,
    row: RowCache,
    sizes: Vec<i32>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AuxDataKey {
    Registered(Fts5AuxiliaryId),
    QueryPhrase,
}

enum ActiveAuxiliary<'a> {
    Registered(Fts5AuxiliaryId, Option<&'a Fts5UserData>),
    QueryPhrase(Option<&'a Fts5UserData>),
}

impl ActiveAuxiliary<'_> {
    fn key(&self) -> AuxDataKey {
        match *self {
            Self::Registered(id, _) => AuxDataKey::Registered(id),
            Self::QueryPhrase(_) => AuxDataKey::QueryPhrase,
        }
    }
}

#[derive(Default)]
struct RowCache {
    column: ColumnText,
    positions_attempted: bool,
    instances: Option<Vec<Fts5PhraseInstance>>,
    sizes_attempted: bool,
    columns: Vec<(i32, Vec<u8>)>,
}

impl Fts5CallbackCache {
    /// Call on every cursor advance or re-filter, including the same rowid.
    /// Auxiliary data persists for the duration of the MATCH query.
    pub fn reset_row(&mut self) {
        self.row = RowCache::default();
    }

    pub fn reset_query(&mut self) {
        self.reset_row();
        while self.aux_data.pop().is_some() {}
    }

    fn set_aux(&mut self, id: AuxDataKey, data: Option<Box<Fts5UserData>>) -> DbResult<()> {
        if let Some((_, slot)) = self.aux_data.iter_mut().find(|(entry, _)| *entry == id) {
            *slot = data;
        } else {
            self.aux_data.try_reserve(1)?;
            self.aux_data.push((id, data));
        }
        Ok(())
    }

    fn aux(&self, id: AuxDataKey) -> Option<&Fts5UserData> {
        self.aux_data
            .iter()
            .find(|(entry, _)| *entry == id)
            .and_then(|(_, data)| data.as_deref())
    }

    fn take_aux(&mut self, id: AuxDataKey) -> Option<Box<Fts5UserData>> {
        self.aux_data
            .iter_mut()
            .find(|(entry, _)| *entry == id)
            .and_then(|(_, data)| data.take())
    }
}

impl Drop for Fts5CallbackCache {
    fn drop(&mut self) {
        self.reset_query();
    }
}

pub struct Fts5CallbackRow<'a> {
    pub cursor_id: i64,
    pub plan: Option<Fts5Plan>,
    pub rowid: i64,
    pub special: i64,
    pub expression: Option<&'a mut Fts5ExprCursor>,
    pub sorted: Option<&'a Fts5SortedPoslists<'a>>,
    pub content: &'a mut dyn Fts5ContentCursor,
    pub cache: &'a mut Fts5CallbackCache,
}

pub struct Fts5CursorCallbacks<'a, 'table, 'row> {
    table: &'a mut Fts5CallbackTable<'table>,
    row: Fts5CallbackRow<'row>,
    auxiliary: Option<ActiveAuxiliary<'a>>,
}

pub struct Fts5Rank<'a, 'values> {
    pub auxiliary: Fts5AuxiliaryId,
    pub args: &'a [FunctionValue<'values>],
}

impl<'a, 'table, 'row> Fts5CursorCallbacks<'a, 'table, 'row> {
    pub fn new(
        table: &'a mut Fts5CallbackTable<'table>,
        row: Fts5CallbackRow<'row>,
    ) -> Self {
        Self {
            table,
            row,
            auxiliary: None,
        }
    }

    fn invoke(
        &mut self,
        id: Fts5AuxiliaryId,
        sql: &mut dyn FunctionContext,
        args: &[FunctionValue<'_>],
    ) {
        let auxiliary = self
            .table
            .registry
            .auxiliaries
            .lock()
            .expect("FTS5 auxiliary registry")
            .get(id.0)
            .map(|(_, slot)| Arc::clone(slot));
        let Some(auxiliary) = auxiliary else {
            report_error(
                sql,
                DbError::new(ResultCode::MISUSE, "unknown FTS5 auxiliary function"),
            );
            return;
        };
        if let Err(error) = with_factory(&auxiliary, &ACTIVE_AUX, |auxiliary| {
            let mut context = Fts5CursorCallbacks::new(
                self.table,
                Fts5CallbackRow {
                    cursor_id: self.row.cursor_id,
                    plan: self.row.plan,
                    rowid: self.row.rowid,
                    special: self.row.special,
                    expression: self.row.expression.as_deref_mut(),
                    sorted: self.row.sorted,
                    content: self.row.content,
                    cache: self.row.cache,
                },
            );
            context.auxiliary =
                Some(ActiveAuxiliary::Registered(id, auxiliary.user_data.as_deref()));
            auxiliary.implementation.call(&mut context, sql, args);
            Ok(())
        }) {
            report_error(sql, error);
        }
    }

    pub fn column<'rank, 'values>(
        &mut self,
        sql: &mut dyn FunctionContext,
        column: i32,
        no_change: bool,
        rank: impl FnOnce() -> DbResult<Fts5Rank<'rank, 'values>>,
    ) -> DbResult<()>
    where
        'values: 'rank,
    {
        let ncol = self.column_count();
        if self.row.plan == Some(Fts5Plan::Special) {
            if column == ncol {
                sql.set_result(Value::Integer(self.row.special));
            }
        } else if column == ncol {
            sql.set_result(Value::Integer(self.row.cursor_id));
        } else if column == ncol + 1 {
            match self.row.plan {
                Some(Fts5Plan::Source) => {
                    let blob = self.poslist_blob()?;
                    sql.set_result(if blob.is_empty() {
                        Value::Null
                    } else {
                        Value::Blob(blob)
                    });
                }
                Some(Fts5Plan::Match | Fts5Plan::SortedMatch) => {
                    let rank = rank()?;
                    self.invoke(rank.auxiliary, sql, rank.args);
                }
                _ => {}
            }
        } else {
            let column = self.column_index(column)?;
            if !no_change && self.table.table.config.content != Fts5Content::None {
                let stmt = self.seek(true)?;
                let config = &self.table.table.config;
                let slot = column + 1;
                if config.locale
                    && config.content == Fts5Content::External
                    && is_locale_blob(
                        self.table.host.column(stmt, slot)?,
                        self.table.registry.locale_header(),
                    )
                {
                    let text = self.read_text(stmt, column)?.text;
                    if let Some(bytes) = text {
                        sql.set_result(Value::Text {
                            bytes,
                            encoding: Encoding::Utf8,
                        });
                    }
                } else {
                    sql.set_result_value(self.table.host.column_value(stmt, slot)?);
                }
            }
        }
        Ok(())
    }

    fn column_index(&self, column: i32) -> DbResult<usize> {
        usize::try_from(column)
            .ok()
            .filter(|&column| column < self.table.table.config.columns.len())
            .ok_or_else(range)
    }

    fn phrase_index(&self, phrase: i32) -> DbResult<usize> {
        usize::try_from(phrase)
            .ok()
            .filter(|&phrase| phrase < self.phrase_count() as usize)
            .ok_or_else(range)
    }

    fn seek(&mut self, report_error: bool) -> DbResult<StatementId> {
        self.table.with_storage(|ctx, _, storage| {
            self.row
                .content
                .seek(ctx, storage, self.row.rowid, report_error)
        })
    }

    fn read_text(&mut self, stmt: StatementId, column: usize) -> DbResult<ColumnText> {
        text_from_statement(
            self.table.host,
            &self.table.table.config,
            self.table.registry.locale_header(),
            stmt,
            column,
        )
    }

    fn contentless(&self, include_unindexed: bool) -> bool {
        let content = self.table.table.config.content;
        content == Fts5Content::None || (include_unindexed && content == Fts5Content::Unindexed)
    }

    fn ensure_positions(&mut self, phrase: i32) -> DbResult<()> {
        self.phrase_index(phrase)?;
        if self.table.table.config.detail == Fts5Detail::Full
            || self.contentless(true)
            || self.row.cache.row.positions_attempted
        {
            return Ok(());
        }
        self.row.cache.row.positions_attempted = true;
        let live = self.row.sorted.is_none();
        let mut pops = self
            .row
            .expression
            .as_deref_mut()
            .ok_or_else(range)?
            .clear_poslists(live)?;
        let result = (|| {
            let stmt = self.seek(false)?;
            for column in 0..self.table.table.config.columns.len() {
                if self.table.table.config.columns[column].unindexed {
                    continue;
                }
                let input = self.read_text(stmt, column)?;
                let Some(text) = input.text.as_deref() else {
                    continue;
                };
                let tokenizer = self
                    .table
                    .table
                    .config
                    .load_tokenizer(&mut self.table.state.tokenizer, |name, args| {
                        self.table.registry.load_tokenizer(name, args)
                    })?;
                self.row
                    .expression
                    .as_deref_mut()
                    .ok_or_else(range)?
                    .populate_poslists(
                        &mut pops,
                        tokenizer,
                        self.row.rowid,
                        column as i32,
                        Some(text),
                        input.locale.as_deref(),
                    )?;
            }
            Ok(())
        })();
        if !live {
            self.row
                .expression
                .as_deref_mut()
                .ok_or_else(range)?
                .check_poslists(self.row.rowid);
        }
        result
    }

    fn poslist(&self, phrase: i32) -> DbResult<&[u8]> {
        let index = self.phrase_index(phrase)?;
        if self.table.table.config.detail != Fts5Detail::Full && self.contentless(true) {
            return Ok(&[]);
        }
        if self.table.table.config.detail == Fts5Detail::Full {
            if let Some(sorted) = self.row.sorted {
                return sorted.get(index);
            }
        }
        Ok(self
            .row
            .expression
            .as_deref()
            .ok_or_else(range)?
            .poslist(phrase)?
            .unwrap_or_default())
    }

    fn cache_column_list(&mut self, phrase: i32) -> DbResult<()> {
        let index = self.phrase_index(phrase)?;
        if self.row.sorted.is_none()
            && !self.row.cache.row.columns.iter().any(|(p, _)| *p == phrase)
        {
            let list = self
                .row
                .expression
                .as_deref_mut()
                .ok_or_else(range)?
                .phrase_collist(phrase)?
                .unwrap_or_default();
            let list = copy_bytes(list)?;
            self.row.cache.row.columns.try_reserve(1)?;
            self.row.cache.row.columns.push((index as i32, list));
        }
        Ok(())
    }

    fn column_list(&self, phrase: i32) -> DbResult<&[u8]> {
        let index = self.phrase_index(phrase)?;
        if let Some(sorted) = self.row.sorted {
            return sorted.get(index);
        }
        self.row
            .cache
            .row
            .columns
            .iter()
            .find(|(p, _)| *p == phrase)
            .map(|(_, list)| list.as_slice())
            .ok_or_else(corrupt_positions)
    }

    pub fn poslist_blob(&mut self) -> DbResult<Vec<u8>> {
        let detail = self.table.table.config.detail;
        let phrases = self.phrase_count();
        if detail == Fts5Detail::None {
            return Ok(Vec::new());
        }
        let mut lists = Vec::new();
        lists.try_reserve_exact(phrases as usize)?;
        for phrase in 0..phrases {
            let expr = self.row.expression.as_deref_mut().ok_or_else(range)?;
            let list = match detail {
                Fts5Detail::Full => expr.poslist(phrase)?,
                Fts5Detail::Columns => expr.phrase_collist(phrase)?,
                Fts5Detail::None => unreachable!(),
            };
            lists.push(copy_bytes(list.unwrap_or_default())?);
        }
        encode_poslists(&lists)
    }

    fn instances(&mut self) -> DbResult<&[Fts5PhraseInstance]> {
        if self.row.cache.row.instances.is_none() {
            let mut instances = Vec::new();
            let result = self.build_instances(&mut instances);
            self.row.cache.row.instances = Some(instances);
            result?;
        }
        Ok(self.row.cache.row.instances.as_deref().unwrap_or_default())
    }

    fn build_instances(&mut self, instances: &mut Vec<Fts5PhraseInstance>) -> DbResult<()> {
        let count = self.phrase_count();
        let mut iterators = Vec::new();
        iterators.try_reserve_exact(count as usize)?;
        if count != 0 {
            self.ensure_positions(0)?;
        }
        for phrase in 0..count {
            let mut reader = Fts5PoslistReader::default();
            fts5_poslist_reader_init(self.poslist(phrase)?, &mut reader)?;
            iterators.push(reader);
        }
        collect_instances(&mut iterators, self.column_count(), instances)
    }

    fn load_sizes(&mut self, sizes: &mut [i32]) -> DbResult<()> {
        if self.table.table.config.column_size {
            return self
                .table
                .with_storage(|ctx, _, storage| storage.docsize(ctx, self.row.rowid, sizes));
        }
        if self.contentless(true) {
            for (column, count) in self.table.table.config.columns.iter().zip(sizes) {
                if !column.unindexed {
                    *count = -1;
                }
            }
        } else {
            let stmt = self.seek(false)?;
            for (column, count) in sizes.iter_mut().enumerate() {
                if !self.table.table.config.columns[column].unindexed {
                    *count = 0;
                    let input = self.read_text(stmt, column)?;
                    let flow = self.table.tokenize(
                        input.text.as_deref(),
                        input.locale.as_deref(),
                        &mut |token| {
                            if token.flags & Fts5Token::COLOCATED == 0 {
                                *count = count.wrapping_add(1);
                            }
                            Ok(ControlFlow::Continue(()))
                        },
                    )?;
                    if flow.is_break() {
                        return Err(crate::types::standard_error(ResultCode::DONE));
                    }
                }
            }
        }
        Ok(())
    }
}

fn encode_poslists(lists: &[Vec<u8>]) -> DbResult<Vec<u8>> {
    let mut blob = Fts5Buffer::default();
    for list in lists.iter().take(lists.len().saturating_sub(1)) {
        blob.append_varint::<BufferOps>(
            i64::try_from(list.len()).map_err(|_| corrupt_positions())?,
        )?;
    }
    for list in lists {
        blob.append_blob::<BufferOps>(list)?;
    }
    Ok(blob.bytes)
}

fn collect_instances(
    iterators: &mut [Fts5PoslistReader<'_>],
    columns: i32,
    out: &mut Vec<Fts5PhraseInstance>,
) -> DbResult<()> {
    while let Some((phrase, reader)) = iterators
        .iter_mut()
        .enumerate()
        .filter(|(_, reader)| !reader.eof)
        .min_by_key(|(_, reader)| reader.position)
    {
        let column = fts5_pos2column(reader.position);
        out.try_reserve(1)?;
        out.push(Fts5PhraseInstance {
            phrase: phrase as i32,
            position: Fts5PhrasePosition {
                column,
                offset: fts5_pos2offset(reader.position),
            },
        });
        if !(0..columns).contains(&column) {
            return Err(corrupt_positions());
        }
        fts5_poslist_reader_next(reader)?;
    }
    Ok(())
}

fn read_position_varint(list: &[u8], remaining: &mut Range<usize>) -> DbResult<i32> {
    let bytes = list.get(remaining.clone()).ok_or_else(corrupt_positions)?;
    let (value, len) = fts5_get_varint32(bytes)?;
    remaining.start += usize::from(len);
    Ok(value as i32)
}

fn next_position(
    list: &[u8],
    remaining: &mut Range<usize>,
    previous: Fts5PhrasePosition,
    columns: i32,
) -> DbResult<Option<Fts5PhrasePosition>> {
    if remaining.start >= remaining.end {
        return Ok(None);
    }
    let mut position = previous;
    let mut delta = read_position_varint(list, remaining)?;
    if delta == 1 {
        position.column = read_position_varint(list, remaining)?.min(columns - 1);
        position.offset = 0;
        delta = read_position_varint(list, remaining)?;
    }
    position.offset = position.offset.wrapping_add(delta.wrapping_sub(2));
    Ok(Some(position))
}

fn next_column(
    list: &[u8],
    remaining: &mut Range<usize>,
    previous: i32,
    detail: Fts5Detail,
) -> DbResult<Option<i32>> {
    if detail == Fts5Detail::Columns {
        return if remaining.start >= remaining.end {
            Ok(None)
        } else {
            let delta = read_position_varint(list, remaining)?.wrapping_sub(2);
            Ok(Some(previous.wrapping_add(delta)))
        };
    }
    while remaining.start < remaining.end {
        if list.get(remaining.start) == Some(&1) {
            remaining.start += 1;
            return read_position_varint(list, remaining).map(Some);
        }
        read_position_varint(list, remaining)?;
    }
    Ok(None)
}

impl Fts5ExtensionApi for Fts5CursorCallbacks<'_, '_, '_> {
    fn user_data(&self) -> Option<&Fts5UserData> {
        match self.auxiliary.as_ref()? {
            ActiveAuxiliary::Registered(_, data) | ActiveAuxiliary::QueryPhrase(data) => *data,
        }
    }

    fn column_count(&self) -> i32 {
        self.table.table.config.columns.len() as i32
    }

    fn row_count(&mut self) -> DbResult<i64> {
        self.table.table.storage.row_count(
            self.table.host,
            &self.table.table.config,
            &mut self.table.table.index,
        )
    }

    fn column_total_size(&mut self, column: i32) -> DbResult<i64> {
        self.table.table.storage.size(
            self.table.host,
            &self.table.table.config,
            &mut self.table.table.index,
            column,
        )
    }

    fn tokenize(
        &mut self,
        text: Option<&[u8]>,
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        self.tokenize_v2(text, None, emit)
    }

    fn phrase_count(&self) -> i32 {
        self.row
            .expression
            .as_deref()
            .map_or(0, |expr| expr.expression().phrase_count() as i32)
    }

    fn phrase_size(&self, phrase: i32) -> i32 {
        self.row
            .expression
            .as_deref()
            .map_or(0, |expr| expr.expression().phrase_size(phrase) as i32)
    }

    fn inst_count(&mut self) -> DbResult<i32> {
        i32::try_from(self.instances()?.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many FTS5 phrase instances"))
    }

    fn inst(&mut self, index: i32) -> DbResult<Fts5PhraseInstance> {
        let instances = self.instances()?;
        instances
            .get(usize::try_from(index).map_err(|_| range())?)
            .copied()
            .ok_or_else(range)
    }

    fn rowid(&self) -> i64 {
        self.row.rowid
    }

    fn column_text(&mut self, column: i32) -> DbResult<Option<&[u8]>> {
        let column = self.column_index(column)?;
        if self.contentless(false) {
            return Ok(None);
        }
        let stmt = self.seek(false)?;
        self.row.cache.row.column = self.read_text(stmt, column)?;
        Ok(self.row.cache.row.column.text.as_deref())
    }

    fn column_size(&mut self, column: i32) -> DbResult<i32> {
        let count = self.column_count() as usize;
        let result = if !self.row.cache.row.sizes_attempted {
            self.row
                .cache
                .sizes
                .try_reserve_exact(count.saturating_sub(self.row.cache.sizes.len()))?;
            self.row.cache.sizes.resize(count, 0);
            self.row.cache.row.sizes_attempted = true;
            let mut sizes = std::mem::take(&mut self.row.cache.sizes);
            let result = self.load_sizes(&mut sizes);
            self.row.cache.sizes = sizes;
            result
        } else {
            Ok(())
        };
        if column >= 0 {
            self.column_index(column)?;
        }
        result?;
        let sizes = &self.row.cache.sizes;
        Ok(if column < 0 {
            sizes.iter().copied().fold(0, i32::wrapping_add)
        } else {
            sizes[column as usize]
        })
    }

    fn query_phrase(
        &mut self,
        phrase: i32,
        user_data: Option<&Fts5UserData>,
        visit: &mut Fts5QueryPhraseCallback<'_>,
    ) -> DbResult<()> {
        let registration = self.table.registry.open_phrase_scan(self.table.table)?;
        let mut content = self.row.content.open_query()?;
        let expr = self.table.registry.allocate_cursor_id().and_then(|id| {
            self.row
                .expression
                .as_deref()
                .ok_or_else(range)?
                .expression()
                .clone_phrase(phrase)
                .map(|expr| (id, expr))
        });
        let cursor = match expr {
            Ok((id, expr)) => Fts5ExprCursor::new(Arc::new(expr)).map(|cursor| (id, cursor)),
            Err(error) => Err(error),
        };
        let mut state = Fts5CursorState {
            plan: Some(Fts5Plan::Match),
            needs_reseek: false,
        };
        let mut cache = Fts5CallbackCache::default();
        let scan = cursor.map(|(cursor_id, mut cursor)| {
            let result = (|| {
                cursor.first(
                    &mut self.table.expr_index(),
                    i64::MIN,
                    i64::MAX,
                    Fts5ExprOrder::Ascending,
                )?;
                while let Some(rowid) = cursor.rowid() {
                    let row = Fts5CallbackRow {
                        cursor_id,
                        plan: state.plan,
                        rowid,
                        special: 0,
                        expression: Some(&mut cursor),
                        sorted: None,
                        content: &mut *content,
                        cache: &mut cache,
                    };
                    let mut child = Fts5CursorCallbacks::new(self.table, row);
                    child.auxiliary = Some(ActiveAuxiliary::QueryPhrase(user_data));
                    match visit(&mut child) {
                        Ok(ControlFlow::Continue(())) => {}
                        Ok(ControlFlow::Break(())) => break,
                        Err(error) if error.code == ResultCode::DONE => break,
                        Err(error) => return Err(error),
                    }
                    state.needs_reseek |= registration
                        .scan
                        .needs_reseek
                        .swap(false, Ordering::Relaxed);
                    self.table
                        .advance_match(&mut state, &mut cursor, &mut cache, i64::MAX)?;
                }
                Ok(())
            })();
            (cursor, result)
        });
        // xClose releases both resources even on error and does not replace
        // the result of the phrase scan or the visitor.
        let _ = self
            .table
            .with_storage(|ctx, _, storage| content.close_query(ctx, storage));
        let result = scan.and_then(|(cursor, result)| {
            let _ = cursor.close(&mut self.table.table.index, self.table.host);
            result
        });
        cache.reset_query();
        sqlite3_fts5_index_close_reader(&mut self.table.table.index, self.table.host);
        result
    }

    fn set_aux_data(&mut self, data: Option<Box<Fts5UserData>>) -> DbResult<()> {
        let key = self
            .auxiliary
            .as_ref()
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "no active FTS5 auxiliary function"))?;
        self.row.cache.set_aux(key.key(), data)
    }

    fn aux_data(&self) -> Option<&Fts5UserData> {
        self.row.cache.aux(self.auxiliary.as_ref()?.key())
    }

    fn take_aux_data(&mut self) -> Option<Box<Fts5UserData>> {
        self.row.cache.take_aux(self.auxiliary.as_ref()?.key())
    }

    fn phrase_first(
        &mut self,
        phrase: i32,
    ) -> DbResult<(Fts5PhraseIter, Option<Fts5PhrasePosition>)> {
        self.ensure_positions(phrase)?;
        let mut iter = Fts5PhraseIter {
            phrase,
            remaining: 0..self.poslist(phrase)?.len(),
        };
        let first = self.phrase_next(
            &mut iter,
            Fts5PhrasePosition {
                column: 0,
                offset: 0,
            },
        )?;
        Ok((iter, first))
    }

    fn phrase_next(
        &self,
        iter: &mut Fts5PhraseIter,
        previous: Fts5PhrasePosition,
    ) -> DbResult<Option<Fts5PhrasePosition>> {
        next_position(
            self.poslist(iter.phrase)?,
            &mut iter.remaining,
            previous,
            self.column_count(),
        )
    }

    fn phrase_first_column(&mut self, phrase: i32) -> DbResult<(Fts5PhraseIter, Option<i32>)> {
        let detail = self.table.table.config.detail;
        let list = if detail == Fts5Detail::Columns {
            self.cache_column_list(phrase)?;
            self.column_list(phrase)?
        } else {
            self.ensure_positions(phrase)?;
            self.poslist(phrase)?
        };
        let mut iter = Fts5PhraseIter {
            phrase,
            remaining: 0..list.len(),
        };
        let first = match list.first() {
            None => None,
            Some(&1) if detail != Fts5Detail::Columns => {
                next_column(list, &mut iter.remaining, 0, detail)?
            }
            Some(_) if detail != Fts5Detail::Columns => Some(0),
            Some(_) => next_column(list, &mut iter.remaining, 0, detail)?,
        };
        Ok((iter, first))
    }

    fn phrase_next_column(
        &self,
        iter: &mut Fts5PhraseIter,
        previous: i32,
    ) -> DbResult<Option<i32>> {
        let detail = self.table.table.config.detail;
        let list = if detail == Fts5Detail::Columns {
            self.column_list(iter.phrase)?
        } else {
            self.poslist(iter.phrase)?
        };
        next_column(list, &mut iter.remaining, previous, detail)
    }

    fn query_token(&self, phrase: i32, token: i32) -> DbResult<&[u8]> {
        self.row
            .expression
            .as_deref()
            .ok_or_else(range)?
            .expression()
            .query_token(phrase, token)
    }

    fn inst_token(&mut self, index: i32, token: i32) -> DbResult<Option<&[u8]>> {
        let instance = self.inst(index)?;
        self.row
            .expression
            .as_deref_mut()
            .ok_or_else(range)?
            .inst_token(
                &mut self.table.expr_index(),
                Fts5ExprInstance {
                    rowid: self.row.rowid,
                    phrase: instance.phrase,
                    column: instance.position.column,
                    offset: instance.position.offset,
                },
                token,
            )
    }

    fn column_locale(&mut self, column: i32) -> DbResult<Option<&[u8]>> {
        let column = self.column_index(column)?;
        let config = &self.table.table.config;
        if config.columns[column].unindexed || !config.locale || self.contentless(true) {
            return Ok(None);
        }
        let stmt = self.seek(false)?;
        self.row.cache.row.column = self.read_text(stmt, column)?;
        Ok(self.row.cache.row.column.locale.as_deref())
    }

    fn tokenize_v2(
        &mut self,
        text: Option<&[u8]>,
        locale: Option<&[u8]>,
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        self.table.tokenize(text, locale, emit)
    }
}

/// Lookup is owned by the connection's live virtual-table cursor collection.
/// Table lookup is valid even before the cursor has selected its query plan.
pub trait Fts5CursorDirectory {
    type TableId;

    fn table_for_cursor(&self, cursor_id: i64) -> Option<Self::TableId>;
}

pub fn sqlite3_fts5_table_from_csrid<T: Fts5CursorDirectory>(
    cursors: &T,
    cursor_id: i64,
) -> Option<T::TableId> {
    cursors.table_for_cursor(cursor_id)
}

pub fn fts5_api_callback<'a, 'table: 'a, 'row>(
    id: Fts5AuxiliaryId,
    sql: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
    resolve: impl FnOnce(i64) -> Option<Fts5CursorCallbacks<'a, 'table, 'row>>,
    clear_table_error: impl FnOnce(),
) {
    let cursor_id = args.first().map_or(0, |value| value.int_value());
    if let Some((_, args)) = args.split_first() {
        if let Some(mut cursor) = resolve(cursor_id) {
            if cursor.row.cursor_id == cursor_id
                && cursor.row.plan.is_some()
                && cursor.row.plan != Some(Fts5Plan::Special)
            {
                cursor.invoke(id, sql, args);
                clear_table_error();
                return;
            }
        }
    }
    let error = fts5_mprintf(b"no such cursor: %lld", &[Integer(cursor_id)])
        .and_then(|message| copy_bytes(&message))
        .map(|message| DbError::from_bytes(ResultCode::ERROR, message));
    report_error(sql, error.unwrap_or_else(|error| error));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::phrases::{Fts5Expr, Fts5ExprNearset, Fts5ExprPhrase, Fts5ParseNode};
    use crate::index::format::FTS5_STRUCTURE_ROWID;
    use crate::storage::{Fts5StorageIndex, Fts5StorageStatement};
    use crate::vocab::Fts5VocabModule;
    use core::sqliteint::ResolvedCollation;
    use core::vdbemem::Mem;
    use std::any::Any;
    use std::sync::atomic::AtomicUsize;

    #[derive(Default)]
    struct InitHost {
        events: Vec<Vec<u8>>,
        scalars: Vec<FuncDef>,
        fail_at: Option<&'static [u8]>,
    }

    impl InitHost {
        fn record(&mut self, name: &[u8]) -> DbResult<()> {
            self.events.push(name.to_vec());
            if self.fail_at == Some(name) {
                return Err(DbError::new(ResultCode::AUTH, "registration denied"));
            }
            Ok(())
        }

        fn scalar(&self, name: &[u8]) -> &FunctionStep {
            let definition = self.scalars.iter().find(|def| &*def.name == name).unwrap();
            let FunctionImplementation::Scalar(call) = &definition.implementation else {
                panic!("not a scalar");
            };
            call
        }
    }

    impl Fts5VocabRegistry for InitHost {
        fn register_vocab(&mut self, _: Fts5VocabModule) -> DbResult<()> {
            self.record(b"fts5vocab")
        }
    }

    impl Fts5InitHost for InitHost {
        fn register_fts5_module(&mut self, version: i32, handle: Fts5ApiHandle) -> DbResult<()> {
            assert_eq!((version, handle.version()), (4, 3));
            self.record(b"module")
        }

        fn overload_function(&mut self, name: &[u8], arity: i16) -> DbResult<()> {
            assert_eq!(arity, -1);
            self.record(name)
        }

        fn register_scalar(&mut self, definition: FuncDef) -> DbResult<()> {
            self.record(&definition.name)?;
            self.scalars.push(definition);
            Ok(())
        }
    }

    #[derive(Default)]
    struct SqlResult {
        value: Option<Value>,
        subtype: Option<u8>,
        error: Option<DbError>,
        aggregate: Option<Box<dyn Any + Send>>,
    }

    impl FunctionContext for SqlResult {
        fn set_result(&mut self, value: Value) {
            self.value = Some(value);
        }
        fn set_result_transient(&mut self, bytes: &[u8], encoding: Option<Encoding>) {
            self.set_result(match encoding {
                Some(encoding) => Value::Text {
                    bytes: bytes.to_vec(),
                    encoding,
                },
                None => Value::Blob(bytes.to_vec()),
            });
        }
        fn set_result_pointer(
            &mut self,
            _: Box<dyn std::any::Any + Send + Sync>,
            _: &[u8],
            _: Option<core::sqliteint::FuncDestructor>,
        ) {
            panic!("unexpected pointer result");
        }
        fn set_result_subtype(&mut self, subtype: u8) {
            self.subtype = Some(subtype);
        }
        fn argument_subtype(&self, _: usize) -> Option<u8> {
            None
        }
        fn set_error(&mut self, error: DbError) {
            self.error = Some(error);
        }
        fn set_error_nomem(&mut self) {
            self.set_error(DbError::new(ResultCode::NOMEM, "out of memory"));
        }
        fn collation(&self) -> Option<ResolvedCollation<'_>> {
            None
        }
        fn aggregate_state(&mut self) -> &mut Option<Box<dyn Any + Send>> {
            &mut self.aggregate
        }
    }

    fn registry(seed: u8) -> Fts5Registry {
        Fts5Registry::new(|bytes| {
            bytes.fill(seed);
            Ok(())
        })
        .unwrap()
    }

    #[test]
    fn initialization_short_circuits_and_sql_callbacks_carry_typed_results() {
        let mut failed = InitHost {
            fail_at: Some(b"highlight"),
            ..InitHost::default()
        };
        let mut stopped = registry(1);
        assert_eq!(
            sqlite3_fts5_init(&mut failed, &mut stopped)
                .unwrap_err()
                .code,
            ResultCode::AUTH
        );
        assert_eq!(
            failed.events,
            [
                b"module".to_vec(),
                b"snippet".to_vec(),
                b"highlight".to_vec()
            ]
        );
        assert!(stopped.find_function(b"SNIPPET").is_some());
        assert_eq!(stopped.find_function(b"highlight"), None);
        assert!(stopped.load_tokenizer(None, &[]).is_err());

        let mut host = InitHost::default();
        let mut registry = registry(2);
        sqlite3_fts5_init(&mut host, &mut registry).unwrap();
        assert_eq!(
            host.events,
            [
                b"module".as_slice(),
                b"snippet",
                b"highlight",
                b"bm25",
                b"fts5_get_locale",
                b"fts5vocab",
                b"fts5",
                b"fts5_source_id",
                b"fts5_locale",
                b"fts5_insttoken",
            ],
        );
        let slot = Fts5ApiSlot::default();
        let mut arg = Mem::default();
        arg.set_pointer(slot.clone(), b"wrong_tag", None).unwrap();
        let mut sql = SqlResult::default();
        host.scalar(b"fts5")(&mut sql, &[arg.callback_value()]);
        assert!(slot.take().unwrap().is_none());
        arg.set_pointer(slot.clone(), Fts5ApiSlot::TAG, None)
            .unwrap();
        host.scalar(b"fts5")(&mut sql, &[arg.callback_value()]);
        assert!(slot
            .take()
            .unwrap()
            .unwrap()
            .same_registry(&registry.handle()));
        assert!(sql.value.is_none());

        arg.set_int64(42);
        host.scalar(b"fts5_insttoken")(&mut sql, &[arg.callback_value()]);
        assert_eq!(sql.value, Some(Value::Integer(42)));
        assert_eq!(sql.subtype, Some(FTS5_INSTTOKEN_SUBTYPE));
    }

    struct EchoFactory;

    impl Fts5TokenizerFactory for EchoFactory {
        fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> {
            if args == [b"fail".as_slice()] {
                return Err(DbError::new(ResultCode(266), "injected I/O error"));
            }
            Ok(Box::new(Echo))
        }
    }

    struct Echo;

    impl Fts5Tokenizer for Echo {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            emit(Fts5Token {
                text: input.locale.unwrap_or(input.text),
                start: 0,
                end: input.text.len(),
                flags: 0,
            })
        }
    }

    fn echo_registration() -> Fts5TokenizerRegistration {
        Fts5Registration {
            implementation: Box::new(EchoFactory),
            user_data: Some(Box::new(17i32)),
        }
    }

    struct DropCount(Arc<AtomicUsize>);

    impl Drop for DropCount {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    struct NoOpAux;

    impl<'a> crate::spine::Fts5Auxiliary<crate::types::Fts5Context<'a>> for NoOpAux {
        fn call(
            &self,
            _: &mut crate::types::Fts5Context<'a>,
            _: &mut dyn FunctionContext,
            _: &[FunctionValue<'_>],
        ) {
        }
    }

    #[test]
    fn rejected_registrations_keep_client_destructors_with_the_caller() {
        let destroyed = Arc::new(AtomicUsize::new(0));
        let data = || Some(Box::new(DropCount(destroyed.clone())) as Box<Fts5UserData>);
        let mut registry = registry(0);
        let denied = DbError::new(ResultCode::AUTH, "overload denied");
        let mut overload = |name: &[u8]| {
            if name == b"denied" {
                Err(denied.clone())
            } else {
                Ok(())
            }
        };
        let mut api = registry.registration_api(&mut overload);
        let rejected = api
            .create_tokenizer_versioned(
                3,
                b"echo",
                Fts5Registration {
                    implementation: Box::new(EchoFactory),
                    user_data: data(),
                },
            )
            .unwrap_err();
        assert_eq!(rejected.error.code, ResultCode::ERROR);
        assert!(api.find_tokenizer_v2(Some(b"echo")).is_err());
        assert_eq!(destroyed.load(Ordering::Relaxed), 0);
        api.create_tokenizer_versioned(1, b"echo", rejected.registration)
            .unwrap();

        let rejected = api
            .create_function(
                b"denied",
                Fts5Registration {
                    implementation: Box::new(NoOpAux),
                    user_data: data(),
                },
            )
            .unwrap_err();
        assert_eq!(rejected.error, denied);
        assert_eq!(destroyed.load(Ordering::Relaxed), 0);
        api.create_function(b"accepted", rejected.registration)
            .unwrap();
        assert_eq!(registry.find_function(b"denied"), None);
        assert!(registry.find_function(b"accepted").is_some());
        assert_eq!(destroyed.load(Ordering::Relaxed), 0);
        drop(registry);
        assert_eq!(destroyed.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn tokenizer_constructor_can_reenter_the_same_registration_via_legacy_adapter() {
        struct ReentrantFactory {
            names: std::sync::Weak<Mutex<TokenizerNames>>,
            seen: RefCell<Vec<Vec<u8>>>,
            events: Arc<Mutex<Vec<Vec<u8>>>>,
        }

        impl Fts5TokenizerFactory for ReentrantFactory {
            fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> {
                self.seen.borrow_mut().push(args[0].to_vec());
                if args == [b"outer".as_slice()] {
                    let names = self.names.upgrade().unwrap();
                    let factory = {
                        let names = names_lock(&names)?;
                        names[tokenizer_index(&names, Some(b"reentrant"))?]
                            .1
                            .clone()
                    };
                    let legacy = Fts5LegacyTokenizerFactory::create(&factory, &[b"inner"])?;
                    let flow = legacy.tokenize(Fts5TokenizeMode::Query, b"done", &mut |token| {
                        assert_eq!(token.text, b"done");
                        Ok(ControlFlow::Continue(()))
                    })?;
                    assert!(flow.is_continue());
                    *self.events.lock().unwrap() = self.seen.borrow().clone();
                }
                Ok(Box::new(Echo))
            }
        }

        let mut registry = registry(0);
        let events = Arc::new(Mutex::new(Vec::new()));
        let factory = ReentrantFactory {
            names: Arc::downgrade(&registry.names),
            seen: RefCell::default(),
            events: events.clone(),
        };
        registry
            .registration_api(&mut |_| unreachable!())
            .create_tokenizer_versioned(
                2,
                b"reentrant",
                Fts5Registration {
                    implementation: Box::new(factory),
                    user_data: None,
                },
            )
            .unwrap();
        registry.load_tokenizer(None, &[b"outer"]).unwrap();
        assert_eq!(
            *events.lock().unwrap(),
            [b"outer".to_vec(), b"inner".to_vec()]
        );
    }

    #[test]
    fn tokenizer_versions_preserve_default_locale_and_callback_errors() {
        let mut registry = registry(0);
        let mut overload = |_: &[u8]| panic!("tokenizers do not overload SQL functions");
        registry.init_tokenizers(&mut overload).unwrap();
        let mut api = registry.registration_api(&mut overload);
        assert_eq!(
            api.create_tokenizer_versioned(3, b"rejected", echo_registration())
                .unwrap_err()
                .error
                .code,
            ResultCode::ERROR,
        );
        assert!(api.find_tokenizer(Some(b"rejected")).is_err());
        api.create_tokenizer_versioned(1, b"UNICODE61", echo_registration())
            .unwrap();

        let v1 = api.find_tokenizer(Some(b"unicode61")).unwrap();
        let lookup = api.find_tokenizer_v2_versioned(Some(b"UnIcOdE61")).unwrap();
        assert_eq!((lookup.version, lookup.is_native), (1, true));
        let v2 = lookup.registration;
        assert!(v1.user_data.is_none());
        assert_eq!(
            v2.user_data.as_deref().unwrap().downcast_ref::<i32>(),
            Some(&17)
        );
        let legacy = v1.implementation.create(&[]).unwrap();
        assert_eq!(
            legacy.tokenize(Fts5TokenizeMode::Query, b"raw\0", &mut |token| {
                assert_eq!((token.text, token.end), (b"raw\0".as_slice(), 4));
                Ok(ControlFlow::Break(()))
            }),
            Ok(ControlFlow::Break(()))
        );
        let native = v2.implementation.create(&[]).unwrap();
        let injected = DbError::new(ResultCode(266), "callback read error");
        assert_eq!(
            native.tokenize(
                Fts5TokenizeInput {
                    mode: Fts5TokenizeMode::Auxiliary,
                    text: b"text",
                    locale: Some(b"\xff\0"),
                },
                &mut |token| {
                    assert_eq!(token.text, b"\xff\0");
                    Err(injected.clone())
                }
            ),
            Err(injected)
        );

        let lookup = api.find_tokenizer_v2_versioned(None).unwrap();
        assert_eq!((lookup.version, lookup.is_native), (0, false));
        let default = lookup.registration.implementation.create(&[]).unwrap();
        assert_eq!(
            default.tokenize(
                Fts5TokenizeInput {
                    mode: Fts5TokenizeMode::Document,
                    text: b"UPPER",
                    locale: Some(b"ignored"),
                },
                &mut |token| {
                    assert_eq!(token.text, b"upper");
                    Ok(ControlFlow::Continue(()))
                }
            ),
            Ok(ControlFlow::Continue(()))
        );
        let porter = api
            .find_tokenizer_v2(Some(b"porter"))
            .unwrap()
            .implementation
            .create(&[])
            .unwrap();
        assert_eq!(
            porter.tokenize(
                Fts5TokenizeInput {
                    mode: Fts5TokenizeMode::Auxiliary,
                    text: b"AB",
                    locale: None,
                },
                &mut |token| {
                    assert_eq!(token.text, b"AB");
                    Ok(ControlFlow::Continue(()))
                }
            ),
            Ok(ControlFlow::Continue(()))
        );

        let error = registry
            .load_tokenizer(Some(b"unicode61"), &[b"fail"])
            .err()
            .unwrap();
        assert_eq!(
            (error.code, error.message_bytes()),
            (
                ResultCode(266),
                b"error in tokenizer constructor".as_slice()
            )
        );
        let missing = registry.load_tokenizer(Some(b"\xff"), &[]).err().unwrap();
        assert_eq!(missing.message_bytes(), b"no such tokenizer: \xff");
    }

    #[test]
    fn locale_payloads_preserve_null_text_bytes_and_first_separator() {
        let first = registry(0);
        let other = registry(1);
        let header = first.locale_header();
        assert_eq!(encode_locale(header, Some(b"\0x"), None), Ok(Value::Null));
        assert_eq!(
            encode_locale(header, None, Some(b"")),
            Ok(Value::Text {
                bytes: Vec::new(),
                encoding: Encoding::Utf8,
            })
        );
        let Value::Blob(blob) = encode_locale(header, Some(b"en\0US"), Some(b"\xff\0")).unwrap()
        else {
            panic!("expected a locale blob");
        };
        assert_eq!(&blob[header.len()..], b"en\0US\0\xff\0");
        assert_eq!(
            decode_locale(&blob, header),
            Ok((b"US\0\xff\0".as_slice(), b"en".as_slice()))
        );
        assert!(!is_locale_blob(&Value::Blob(blob), other.locale_header()));

        let Value::Blob(blob) = encode_locale(header, Some(b"en"), None).unwrap() else {
            panic!("expected a locale blob for NULL text with locale");
        };
        assert_eq!(
            decode_locale(&blob, header),
            Ok((b"".as_slice(), b"en".as_slice()))
        );
        assert_eq!(
            decode_locale(&blob[..blob.len() - 1], header)
                .unwrap_err()
                .code,
            ResultCode::MISMATCH
        );
    }

    #[test]
    fn auxiliary_data_survives_rows_but_not_query_reset_or_replacement() {
        struct Tracked(u8, Arc<Mutex<Vec<u8>>>);
        impl Drop for Tracked {
            fn drop(&mut self) {
                self.1.lock().unwrap().push(self.0);
            }
        }

        let log = Arc::new(Mutex::new(Vec::new()));
        let data = |value| -> Box<Fts5UserData> { Box::new(Tracked(value, log.clone())) };
        let mut cache = Fts5CallbackCache::default();
        let first = AuxDataKey::Registered(Fts5AuxiliaryId(0));
        let second = AuxDataKey::Registered(Fts5AuxiliaryId(1));
        cache.set_aux(first, Some(data(1))).unwrap();
        cache.set_aux(second, Some(data(2))).unwrap();
        cache.set_aux(first, Some(data(3))).unwrap();
        cache.reset_row();
        assert_eq!(*log.lock().unwrap(), [1]);
        assert_eq!(
            cache
                .aux(first)
                .unwrap()
                .downcast_ref::<Tracked>()
                .unwrap()
                .0,
            3
        );

        let transferred = cache.take_aux(second).unwrap();
        assert!(cache.aux(second).is_none());
        cache.reset_query();
        assert_eq!(*log.lock().unwrap(), [1, 3]);
        drop(transferred);
        assert_eq!(*log.lock().unwrap(), [1, 3, 2]);

        let mut arg = Mem::default();
        arg.set_int64(i64::MIN);
        let mut sql = SqlResult::default();
        fts5_api_callback(
            Fts5AuxiliaryId(0),
            &mut sql,
            &[arg.callback_value()],
            |id| {
                assert_eq!(id, i64::MIN);
                None
            },
            || panic!("no table to clear"),
        );
        assert_eq!(
            sql.error.unwrap().message_bytes(),
            b"no such cursor: -9223372036854775808"
        );
    }

    type Events = Arc<Mutex<Vec<&'static str>>>;

    #[derive(Default)]
    struct CallbackHost {
        events: Events,
        scan_prepare_error: Option<DbError>,
        scan_step_error: Option<DbError>,
        docsize_prepare_error: Option<DbError>,
        docsize_rowid: Option<i64>,
        structure: Option<Vec<u8>>,
        reader_open: bool,
    }

    impl SqlHost for CallbackHost {
        fn prepare(&mut self, sql: &[u8], _: PrepareFlags) -> DbResult<Option<StatementId>> {
            let id = if sql.starts_with(b"PRAGMA") {
                1
            } else if sql.ends_with(b" AS T") {
                if let Some(error) = self.scan_prepare_error.take() {
                    return Err(error);
                }
                2
            } else if sql.ends_with(b"_docsize' WHERE id=?") {
                if let Some(error) = self.docsize_prepare_error.take() {
                    return Err(error);
                }
                4
            } else if sql.ends_with(b"=?") {
                3
            } else {
                panic!("unexpected SQL: {}", String::from_utf8_lossy(sql));
            };
            Ok(Some(StatementId(id)))
        }

        fn bind(
            &mut self,
            stmt: StatementId,
            parameter: VariableNumber,
            value: &Value,
        ) -> DbResult<()> {
            if stmt == StatementId(4) {
                let Value::Integer(rowid) = value else {
                    panic!("expected docsize rowid")
                };
                self.docsize_rowid = Some(*rowid);
                return Ok(());
            }
            assert_eq!((stmt, parameter), (StatementId(3), 1));
            Ok(())
        }

        fn step(&mut self, stmt: StatementId) -> DbResult<StepOutcome> {
            if stmt == StatementId(4) && self.docsize_rowid != Some(1) {
                return Ok(StepOutcome::Done);
            }
            if stmt == StatementId(2) {
                if let Some(error) = self.scan_step_error.take() {
                    return Err(error);
                }
            }
            Ok(StepOutcome::Row)
        }

        fn column(&self, stmt: StatementId, col: usize) -> DbResult<&Value> {
            match (stmt.0, col) {
                (1..=3, 0) => Ok(&Value::Integer(1)),
                (3, 1) => Ok(&Value::Null),
                _ => panic!("unexpected column"),
            }
        }

        fn column_blob(&mut self, stmt: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
            assert_eq!(
                (stmt, column, self.docsize_rowid),
                (StatementId(4), 0, Some(1))
            );
            Ok(Some(&[5]))
        }

        fn reset(&mut self, stmt: StatementId) -> DbResult<()> {
            if stmt == StatementId(2) {
                self.events.lock().unwrap().push("scan reset");
            }
            Ok(())
        }

        fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }

        fn finalize(&mut self, stmt: StatementId) -> DbResult<()> {
            assert_eq!(stmt, StatementId(3));
            self.events.lock().unwrap().push("content finalized");
            Err(DbError::new(ResultCode::ABORT, "content close error"))
        }

        fn changes(&self) -> i64 {
            unreachable!()
        }

        fn last_insert_rowid(&self) -> i64 {
            unreachable!()
        }

        fn set_last_insert_rowid(&mut self, _: i64) {
            unreachable!()
        }

        fn blob_open(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            rowid: i64,
            _: BlobMode,
        ) -> DbResult<BlobId> {
            assert_eq!(rowid, FTS5_STRUCTURE_ROWID);
            assert!(!std::mem::replace(&mut self.reader_open, true));
            Ok(BlobId(1))
        }

        fn blob_reopen(&mut self, _: BlobId, _: i64) -> DbResult<()> {
            unreachable!()
        }

        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            Ok(self.structure.as_ref().map_or(7, Vec::len))
        }

        fn blob_read(&mut self, _: BlobId, offset: usize, output: &mut [u8]) -> DbResult<()> {
            assert_eq!(offset, 0);
            output.copy_from_slice(self.structure.as_deref().unwrap_or(&[0; 7]));
            Ok(())
        }

        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }

        fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
            assert!(std::mem::take(&mut self.reader_open));
            self.events.lock().unwrap().push("reader closed");
            Ok(())
        }
    }

    struct ContentCursor {
        events: Events,
        stmt: Option<StatementId>,
    }

    impl Fts5ContentCursor for ContentCursor {
        fn seek(
            &mut self,
            ctx: &mut Fts5StorageContext<'_>,
            storage: &mut Fts5Storage,
            rowid: i64,
            _: bool,
        ) -> DbResult<StatementId> {
            let stmt = match self.stmt {
                Some(stmt) => {
                    ctx.host.reset(stmt)?;
                    stmt
                }
                None => {
                    let stmt = storage.stmt(ctx, Fts5StorageStatement::Lookup)?;
                    self.stmt = Some(stmt);
                    stmt
                }
            };
            ctx.host.bind(stmt, 1, &Value::Integer(rowid))?;
            assert_eq!(ctx.host.step(stmt)?, StepOutcome::Row);
            Ok(stmt)
        }

        fn open_query(&mut self) -> DbResult<Box<dyn Fts5ContentCursor>> {
            self.events.lock().unwrap().push("child opened");
            Ok(Box::new(Self {
                events: self.events.clone(),
                stmt: None,
            }))
        }

        fn close_query(
            self: Box<Self>,
            ctx: &mut Fts5StorageContext<'_>,
            _: &mut Fts5Storage,
        ) -> DbResult<()> {
            if let Some(stmt) = self.stmt {
                ctx.host.finalize(stmt)
            } else {
                self.events.lock().unwrap().push("child closed before seek");
                Ok(())
            }
        }
    }

    fn callback_storage(host: &mut CallbackHost) -> (Fts5CallbackStorage, Fts5ConfigState) {
        let (mut config, mut state) = Fts5Config::parse(&[b"fts5", b"main", b"t", b"x"]).unwrap();
        config.settings.page_size = Some(128);
        config.settings.cookie = 0;
        let storage = Fts5Storage::open(
            &mut Fts5StorageContext {
                host,
                config: &mut config,
                state: &mut state,
                locale_header: &[0; 16],
                load_tokenizer: &mut |_, _| unreachable!(),
            },
            Encoding::Utf8,
            false,
        )
        .unwrap();
        let index = Fts5Index::new(&config).unwrap();
        (Fts5Table::new(config, index, storage), state)
    }

    fn add_match(table: &mut Fts5CallbackTable<'_>, rowid: i64, pos: i32) {
        let index = &mut table.table.index;
        let config = &mut table.table.config;
        index
            .begin_write(table.host, config, table.encoding, false, rowid)
            .unwrap();
        index.write(config, 0, pos, b"term").unwrap();
    }

    fn term_expr(config: &Fts5Config) -> Fts5Expr {
        let phrase = Fts5ExprPhrase::parse_term(None, b"term", false, false, None, &Echo).unwrap();
        let near = Fts5ExprNearset::new(phrase).unwrap();
        Fts5Expr::parse_finished(
            Fts5ParseNode::near(near, config.detail, false).unwrap(),
            config,
        )
        .unwrap()
    }

    #[test]
    fn match_advance_keeps_the_first_surviving_row_after_rollback() {
        let registry = registry(0);
        let mut host = CallbackHost::default();
        let (mut storage, mut config_state) = callback_storage(&mut host);
        let expr = term_expr(&storage.config);
        let mut cursor = Fts5ExprCursor::new(Arc::new(expr)).unwrap();
        let mut table = Fts5CallbackTable {
            table: &mut storage,
            state: &mut config_state,
            host: &mut host,
            registry: &registry,
            encoding: Encoding::Utf8,
        };
        add_match(&mut table, 7, 0);
        add_match(&mut table, 13, 4);
        cursor
            .first(
                &mut table.expr_index(),
                i64::MIN,
                i64::MAX,
                Fts5ExprOrder::Ascending,
            )
            .unwrap();
        assert_eq!(cursor.rowid(), Some(7));

        let mut state = Fts5CursorState {
            plan: Some(Fts5Plan::Match),
            needs_reseek: false,
        };
        table
            .transaction(Fts5TransactionOp::Rollback, [&mut state])
            .unwrap();
        table.table.config.settings.page_size = Some(128);
        add_match(&mut table, 13, 4);
        let mut cache = Fts5CallbackCache::default();
        table
            .advance_match(&mut state, &mut cursor, &mut cache, i64::MAX)
            .unwrap();
        assert_eq!(cursor.rowid(), Some(13));
        table
            .advance_match(&mut state, &mut cursor, &mut cache, i64::MAX)
            .unwrap();
        assert_eq!(cursor.rowid(), None);
        cursor.close(&mut table.table.index, table.host).unwrap();
    }

    #[test]
    fn rejected_update_trips_private_phrase_scans_on_the_same_table_only() {
        use crate::table::cursor::{fts5_update, Fts5UpdateError};
        use core::sqliteint::ConflictAction;

        let registry = registry(0);
        let mut host = CallbackHost::default();
        let (mut storage, mut state) = callback_storage(&mut host);
        let scan = registry.open_phrase_scan(&storage).unwrap();
        let (other_storage, _) = callback_storage(&mut host);
        let other = registry.open_phrase_scan(&other_storage).unwrap();
        let mut table = Fts5CallbackTable {
            table: &mut storage,
            state: &mut state,
            host: &mut host,
            registry: &registry,
            encoding: Encoding::Utf8,
        };
        let null = Mem::default();
        let command = Mem::from_value(
            Value::Text {
                bytes: b"delete-all".to_vec(),
                encoding: Encoding::Utf8,
            },
            Default::default(),
        );
        let n = null.callback_value();
        let args = [n, n, n, command.callback_value(), n];
        let Fts5UpdateError::Diagnostic(error) =
            fts5_update(&mut table, &args, ConflictAction::Abort, []).unwrap_err()
        else {
            panic!("expected an FTS5 diagnostic");
        };
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"'delete-all' may only be used with a contentless or external content fts5 table"
        );
        assert!(scan.scan.needs_reseek.load(Ordering::Relaxed));
        assert!(!other.scan.needs_reseek.load(Ordering::Relaxed));
        scan.scan.needs_reseek.store(false, Ordering::Relaxed);
        table
            .transaction(Fts5TransactionOp::RollbackTo(0), [])
            .unwrap();
        assert!(scan.scan.needs_reseek.load(Ordering::Relaxed));
        assert!(!other.scan.needs_reseek.load(Ordering::Relaxed));
    }

    #[test]
    fn phrase_query_visitor_owns_child_context_and_cleans_up_on_every_exit() {
        struct ChildData(Events);
        impl Drop for ChildData {
            fn drop(&mut self) {
                self.0.lock().unwrap().push("child aux dropped");
            }
        }

        let registry = registry(0);
        let abort = DbError::from_bytes(ResultCode(266), b"visitor error \xff".as_slice());
        for stop in [
            Ok(ControlFlow::Continue(())),
            Ok(ControlFlow::Break(())),
            Err(DbError::new(ResultCode::DONE, "visitor finished")),
            Err(abort.clone()),
        ] {
            let mut host = CallbackHost::default();
            let events = host.events.clone();
            let (mut storage, mut config_state) = callback_storage(&mut host);
            let expr = term_expr(&storage.config);
            let mut expression = Fts5ExprCursor::new(Arc::new(expr)).unwrap();
            let mut table = Fts5CallbackTable {
                table: &mut storage,
                state: &mut config_state,
                host: &mut host,
                registry: &registry,
                encoding: Encoding::Utf8,
            };
            add_match(&mut table, 7, 0);
            add_match(&mut table, 13, 4);

            let mut reentrant_host = CallbackHost::default();
            let (mut reentrant_storage, mut reentrant_state) =
                callback_storage(&mut reentrant_host);
            let mut reentrant_table = Fts5CallbackTable {
                table: &mut reentrant_storage,
                state: &mut reentrant_state,
                host: &mut reentrant_host,
                registry: &registry,
                encoding: Encoding::Utf8,
            };
            let mut cache = Fts5CallbackCache::default();
            let mut content = ContentCursor {
                events: events.clone(),
                stmt: None,
            };
            let mut parent = Fts5CursorCallbacks::new(
                &mut table,
                Fts5CallbackRow {
                    cursor_id: 1,
                    plan: Some(Fts5Plan::Match),
                    rowid: 42,
                    special: 0,
                    expression: Some(&mut expression),
                    sorted: None,
                    cache: &mut cache,
                    content: &mut content,
                },
            );
            let parent_data = 123i32;
            parent.auxiliary = Some(ActiveAuxiliary::QueryPhrase(Some(&parent_data)));
            parent.set_aux_data(Some(Box::new(456i32))).unwrap();
            let mut visited = Vec::new();
            let data = b"visitor";
            let result = parent.query_phrase(0, Some(&data), &mut |child| {
                assert_eq!(
                    child.user_data().and_then(|d| d.downcast_ref::<&[u8; 7]>()),
                    Some(&data)
                );
                assert_eq!(child.column_text(0)?, None);
                let rowid = child.rowid();
                visited.push((rowid, child.inst(0)?.position.offset));
                if rowid == 7 {
                    assert!(child.aux_data().is_none());
                    child.set_aux_data(Some(Box::new(ChildData(events.clone()))))?;
                    reentrant_table.transaction(Fts5TransactionOp::RollbackTo(0), [])?;
                    assert_eq!(*events.lock().unwrap(), ["child opened"]);
                } else {
                    assert!(child.aux_data().unwrap().is::<ChildData>());
                    assert_eq!(*events.lock().unwrap(), ["child opened"]);
                }
                stop.clone()
            });
            let continued = stop == Ok(ControlFlow::Continue(()));
            assert_eq!(
                visited.as_slice(),
                if continued {
                    &[(7, 0), (13, 4)][..]
                } else {
                    &[(7, 0)][..]
                }
            );
            assert_eq!(
                result,
                if stop.as_ref().err() == Some(&abort) {
                    Err(abort.clone())
                } else {
                    Ok(())
                }
            );
            assert_eq!(parent.rowid(), 42);
            assert_eq!(
                parent.user_data().unwrap().downcast_ref::<i32>(),
                Some(&123)
            );
            assert_eq!(parent.aux_data().unwrap().downcast_ref::<i32>(), Some(&456));
            assert!(content.stmt.is_none());
            assert!(registry.phrase_scans().unwrap().is_empty());
            assert!(!host.reader_open);
            assert_eq!(
                *events.lock().unwrap(),
                [
                    "child opened",
                    "content finalized",
                    "reader closed",
                    "child aux dropped"
                ]
            );
        }
    }

    #[test]
    fn invalid_phrase_closes_the_child_without_visiting_rows() {
        let registry = registry(0);
        let mut host = CallbackHost::default();
        let events = host.events.clone();
        let (mut storage, mut config_state) = callback_storage(&mut host);
        let expr = term_expr(&storage.config);
        let mut expression = Fts5ExprCursor::new(Arc::new(expr)).unwrap();
        let mut table = Fts5CallbackTable {
            table: &mut storage,
            state: &mut config_state,
            host: &mut host,
            registry: &registry,
            encoding: Encoding::Utf8,
        };
        let mut cache = Fts5CallbackCache::default();
        let mut content = ContentCursor {
            events: events.clone(),
            stmt: None,
        };
        let mut parent = Fts5CursorCallbacks::new(
            &mut table,
            Fts5CallbackRow {
                cursor_id: 1,
                plan: Some(Fts5Plan::Match),
                rowid: 42,
                special: 0,
                expression: Some(&mut expression),
                sorted: None,
                cache: &mut cache,
                content: &mut content,
            },
        );
        let error = parent
            .query_phrase(-1, None, &mut |_| panic!("invalid phrase visited a row"))
            .unwrap_err();
        assert_eq!(error.code, ResultCode::RANGE);
        assert_eq!(parent.rowid(), 42);
        assert!(registry.phrase_scans().unwrap().is_empty());
        assert_eq!(
            *events.lock().unwrap(),
            ["child opened", "child closed before seek"]
        );
    }

    #[test]
    fn integrity_reports_only_diagnostics_from_reporting_prepare_paths() {
        let registry = registry(0);
        let missing = DbError::new(ResultCode::ERROR, "no such table: main.t_content");
        let read = DbError::new(ResultCode(266), "failed while reading content");
        let docsize = DbError::new(ResultCode::ERROR, "no such table: main.t_docsize");
        let corrupt = DbError::new(
            ResultCode(267),
            "schema is corrupt preparing the content scan",
        );
        for (mut host, expected, resets) in [
            (
                CallbackHost {
                    scan_prepare_error: Some(missing.clone()),
                    ..Default::default()
                },
                Err(missing),
                false,
            ),
            (
                CallbackHost {
                    scan_step_error: Some(read),
                    ..Default::default()
                },
                Err(DbError::new(
                    ResultCode(266),
                    "unable to validate the inverted index for FTS5 table main.t: disk I/O error",
                )),
                true,
            ),
            (
                CallbackHost {
                    scan_step_error: Some(DbError::new(
                        FTS5_CORRUPT,
                        "fts5: corruption in table \"other\"",
                    )),
                    ..Default::default()
                },
                Ok(Some(
                    b"malformed inverted index for FTS5 table main.t".to_vec(),
                )),
                true,
            ),
            (
                CallbackHost {
                    docsize_prepare_error: Some(docsize),
                    ..Default::default()
                },
                Ok(Some(
                    b"malformed inverted index for FTS5 table main.t".to_vec(),
                )),
                true,
            ),
            (
                CallbackHost {
                    scan_prepare_error: Some(corrupt.clone()),
                    ..Default::default()
                },
                Ok(Some(corrupt.message_bytes().to_vec())),
                false,
            ),
        ] {
            let (mut storage, mut state) = callback_storage(&mut host);
            let result = Fts5CallbackTable {
                table: &mut storage,
                state: &mut state,
                host: &mut host,
                registry: &registry,
                encoding: Encoding::Utf8,
            }
            .integrity(b"main", b"t", |code| {
                assert_eq!(code, ResultCode(266));
                b"disk I/O error"
            });
            assert_eq!(result, expected);
            assert_eq!(!host.events.lock().unwrap().is_empty(), resets);
        }
    }

    #[test]
    fn integrity_reports_index_diagnostics_and_closes_the_blob_reader() {
        let registry = registry(0);
        for (structure, expected) in [
            (None, None),
            (
                Some(vec![0, 0, 0, 0, 0, 1, 0]), // One segment declared, no levels.
                Some(b"fts5: corrupt structure record for table \"t\"".to_vec()),
            ),
        ] {
            let mut host = CallbackHost {
                structure,
                ..Default::default()
            };
            let (mut storage, mut state) = callback_storage(&mut host);
            storage.config.content = Fts5Content::None;
            let result = Fts5CallbackTable {
                table: &mut storage,
                state: &mut state,
                host: &mut host,
                registry: &registry,
                encoding: Encoding::Utf8,
            }
            .integrity(b"main", b"t", |_| unreachable!());
            assert_eq!(result, Ok(expected));
            assert!(!host.reader_open);
            assert_eq!(*host.events.lock().unwrap(), ["reader closed"]);
        }
    }

    #[test]
    fn document_size_load_attempt_keeps_previous_sizes_after_a_missing_next_row() {
        let registry = registry(0);
        let mut host = CallbackHost::default();
        let (mut storage, mut state) = callback_storage(&mut host);
        let mut table = Fts5CallbackTable {
            table: &mut storage,
            state: &mut state,
            host: &mut host,
            registry: &registry,
            encoding: Encoding::Utf8,
        };
        let mut content = ContentCursor {
            events: Events::default(),
            stmt: None,
        };
        let mut cache = Fts5CallbackCache::default();
        for rowid in [1, 2] {
            cache.reset_row();
            let mut callbacks = Fts5CursorCallbacks::new(
                &mut table,
                Fts5CallbackRow {
                    cursor_id: 1,
                    plan: Some(Fts5Plan::Scan),
                    rowid,
                    special: 0,
                    expression: None,
                    sorted: None,
                    content: &mut content,
                    cache: &mut cache,
                },
            );
            if rowid == 2 {
                assert_eq!(callbacks.column_size(0).unwrap_err().code, FTS5_CORRUPT);
            }
            assert_eq!(callbacks.column_size(0), Ok(5));
        }
    }

    #[test]
    fn instance_count_reuses_the_corrupt_instance_stored_on_the_first_call() {
        let registry = registry(0);
        let mut host = CallbackHost::default();
        let (mut storage, mut state) = callback_storage(&mut host);
        let expr = term_expr(&storage.config);
        let mut cursor = Fts5ExprCursor::new(Arc::new(expr)).unwrap();
        let sorted = Fts5SortedPoslists::new(&[1, 8, 2], 1, Fts5Detail::Full).unwrap();
        let mut table = Fts5CallbackTable {
            table: &mut storage,
            state: &mut state,
            host: &mut host,
            registry: &registry,
            encoding: Encoding::Utf8,
        };
        let mut content = ContentCursor {
            events: Events::default(),
            stmt: None,
        };
        let mut cache = Fts5CallbackCache::default();
        let mut callbacks = Fts5CursorCallbacks::new(
            &mut table,
            Fts5CallbackRow {
                cursor_id: 1,
                plan: Some(Fts5Plan::SortedMatch),
                rowid: 1,
                special: 0,
                expression: Some(&mut cursor),
                sorted: Some(&sorted),
                content: &mut content,
                cache: &mut cache,
            },
        );
        assert_eq!(callbacks.inst_count().unwrap_err().code, FTS5_CORRUPT);
        assert_eq!(callbacks.inst_count(), Ok(1));
        assert_eq!(callbacks.inst(0).unwrap().position.column, 8);
    }

    #[test]
    fn sorter_position_blob_and_phrase_iteration_preserve_order_and_bounds() {
        let lists = [vec![2, 4, 1, 2, 3], vec![2, 1, 1, 2], vec![]];
        let blob = encode_poslists(&lists).unwrap();
        assert_eq!(&blob[..2], &[5, 4]);
        let sorted = Fts5SortedPoslists::new(&blob, 3, Fts5Detail::Full).unwrap();
        assert_eq!(sorted.get(2), Ok([].as_slice()));
        let mut readers: [_; 3] = std::array::from_fn(|_| Fts5PoslistReader::default());
        for (phrase, reader) in readers.iter_mut().enumerate() {
            fts5_poslist_reader_init(sorted.get(phrase).unwrap(), reader).unwrap();
        }
        let mut instances = Vec::new();
        collect_instances(&mut readers, 3, &mut instances).unwrap();
        assert_eq!(
            instances
                .iter()
                .map(|inst| (inst.phrase, inst.position.column, inst.position.offset))
                .collect::<Vec<_>>(),
            [(0, 0, 0), (1, 0, 0), (0, 0, 2), (1, 1, 0), (0, 2, 1)]
        );

        let overflow_column = &[1, 8, 2];
        let previous = Fts5PhrasePosition {
            column: 0,
            offset: 0,
        };
        assert_eq!(
            next_position(overflow_column, &mut (0..3), previous, 3),
            Ok(Some(Fts5PhrasePosition {
                column: 2,
                offset: 0
            }))
        );
        let mut reader = Fts5PoslistReader::default();
        fts5_poslist_reader_init(overflow_column, &mut reader).unwrap();
        assert_eq!(
            collect_instances(&mut [reader], 3, &mut Vec::new())
                .unwrap_err()
                .code,
            FTS5_CORRUPT
        );
        assert!(Fts5SortedPoslists::new(&[5, 2], 2, Fts5Detail::Full).is_err());

        let mut remaining = 0..2;
        assert_eq!(
            next_column(&[3, 4], &mut remaining, 0, Fts5Detail::Columns),
            Ok(Some(1))
        );
        assert_eq!(
            next_column(&[3, 4], &mut remaining, 1, Fts5Detail::Columns),
            Ok(Some(3))
        );
        assert_eq!(
            next_column(&[3, 4], &mut remaining, 3, Fts5Detail::Columns),
            Ok(None)
        );
    }
}
