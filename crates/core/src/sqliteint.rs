//! Shared SQLite vocabulary and safe contracts for engine-owned operations.

use crate::global;
use crate::hash::Hash;
use crate::malloc::Allocation;
use crate::printf::{AccumulatorAllocator, FormattedString, RcString};
use crate::util::DecodedBlob;
pub use crate::util::VList;
use crate::vdbemem::{Mem, ValueSettings};
use std::any::Any;
use std::borrow::{Borrow, Cow};
use std::cmp::Ordering;
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering as AtomicOrdering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct ResultCode(pub i32);

impl ResultCode {
    pub const OK: Self = Self(0);
    pub const ERROR: Self = Self(1);
    pub const INTERNAL: Self = Self(2);
    pub const PERM: Self = Self(3);
    pub const ABORT: Self = Self(4);
    pub const BUSY: Self = Self(5);
    pub const LOCKED: Self = Self(6);
    pub const NOMEM: Self = Self(7);
    pub const READONLY: Self = Self(8);
    pub const INTERRUPT: Self = Self(9);
    pub const IOERR: Self = Self(10);
    pub const CORRUPT: Self = Self(11);
    pub const NOTFOUND: Self = Self(12);
    pub const FULL: Self = Self(13);
    pub const CANTOPEN: Self = Self(14);
    pub const PROTOCOL: Self = Self(15);
    pub const EMPTY: Self = Self(16);
    pub const SCHEMA: Self = Self(17);
    pub const TOOBIG: Self = Self(18);
    pub const CONSTRAINT: Self = Self(19);
    pub const MISMATCH: Self = Self(20);
    pub const MISUSE: Self = Self(21);
    pub const NOLFS: Self = Self(22);
    pub const AUTH: Self = Self(23);
    pub const FORMAT: Self = Self(24);
    pub const RANGE: Self = Self(25);
    pub const NOTADB: Self = Self(26);
    pub const NOTICE: Self = Self(27);
    pub const WARNING: Self = Self(28);
    pub const ROW: Self = Self(100);
    pub const DONE: Self = Self(101);
    pub const ERROR_MISSING_COLLSEQ: Self = Self(257);
    pub const ERROR_RETRY: Self = Self(513);
    pub const CONSTRAINT_TRIGGER: Self = Self(1811);
    pub const CONSTRAINT_PINNED: Self = Self(2835);
    pub const IOERR_NOMEM: Self = Self(3082);

    pub const fn primary(self) -> Self {
        Self(self.0 & 0xff)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DbError {
    pub code: ResultCode,
    message: Cow<'static, [u8]>,
}

impl DbError {
    pub fn new(code: ResultCode, message: impl Into<Cow<'static, str>>) -> Self {
        let bytes = match message.into() {
            Cow::Borrowed(text) => Cow::Borrowed(text.as_bytes()),
            Cow::Owned(text) => Cow::Owned(text.into_bytes()),
        };
        Self::from_bytes(code, bytes)
    }

    pub fn from_bytes(code: ResultCode, message: impl Into<Cow<'static, [u8]>>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    /// The original diagnostic bytes for SQLite clients, including the C API.
    pub fn message_bytes(&self) -> &[u8] {
        &self.message
    }
}

impl fmt::Display for DbError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            out,
            "{} (SQLite code {})",
            String::from_utf8_lossy(self.message_bytes()),
            self.code.0
        )
    }
}

impl std::error::Error for DbError {}

impl From<std::collections::TryReserveError> for DbError {
    fn from(_: std::collections::TryReserveError) -> Self {
        Self::new(ResultCode::NOMEM, "out of memory")
    }
}

pub type DbResult<T> = Result<T, DbError>;
pub type Bitmask = u64;
pub type LogEst = i16;
pub type RowCount = u64;
pub type VariableNumber = i16;

pub const BMS: u32 = Bitmask::BITS;
pub const TOPBIT: Bitmask = 1 << (BMS - 1);
pub const ALLBITS: Bitmask = Bitmask::MAX;
pub const SQLITE_MAX_U32: u32 = u32::MAX;
pub const LARGEST_INT64: i64 = i64::MAX;
pub const SMALLEST_INT64: i64 = i64::MIN;
pub const LARGEST_UINT64: u64 = u64::MAX;
pub const SQLITE_N_LIMIT: usize = 16;
pub const SQLITE_N_STDTYPE: usize = 6;
pub const SQLITE_MAX_DB: usize = 12;
pub const SQLITE_MAX_FUNCTION_ARG: i16 = 1000;
pub const SQLITE_DEFAULT_FILE_FORMAT: u8 = 4;
pub const SQLITE_MAX_FILE_FORMAT: u8 = 4;
pub const SQLITE_DEFAULT_SYNCHRONOUS: u8 = 2;
pub const SQLITE_DEFAULT_WAL_SYNCHRONOUS: u8 = SQLITE_DEFAULT_SYNCHRONOUS;
pub const SQLITE_DEFAULT_MEMSTATUS: bool = true;
pub const SQLITE_DEFAULT_MMAP_SIZE: i64 = 0;
pub const SQLITE_MAX_MMAP_SIZE: i64 = 0x10_0000_0000;
pub const SQLITE_DEFAULT_PCACHE_INITSZ: i32 = 20;
pub const SQLITE_DEFAULT_WORKER_THREADS: u32 = 0;
pub const SQLITE_MAX_WORKER_THREADS: u32 = 8;
pub const SQLITE_DEFAULT_RECURSIVE_TRIGGERS: bool = false;
pub const SQLITE_DEFAULT_SORTERREF_SIZE: u32 = 0x7fff_ffff;
pub const SQLITE_DIRECT_OVERFLOW_READ: bool = true;
pub const SQLITE_POWERSAFE_OVERWRITE: bool = true;
pub const SQLITE_MALLOC_SOFT_LIMIT: usize = 1024;
pub const SQLITE_TEMP_STORE: u8 = 1;
pub const SQLITE_VNBMC: usize = 2;
pub const SQLITE_DIGIT_SEPARATOR: u8 = b'_';
pub const LOOKASIDE_SMALL: usize = 128;
pub const PREFERRED_SCHEMA_TABLE: &[u8] = b"sqlite_schema";
pub const PREFERRED_TEMP_SCHEMA_TABLE: &[u8] = b"sqlite_temp_schema";
pub const LEGACY_SCHEMA_TABLE: &[u8] = b"sqlite_master";
pub const LEGACY_TEMP_SCHEMA_TABLE: &[u8] = b"sqlite_temp_master";
pub const SCHEMA_ROOT: u32 = 1;
pub const LOGEST_MIN: LogEst = i16::MIN;
pub const LOGEST_MAX: LogEst = i16::MAX;
pub const SQLITE_BIG_DBL: f64 = 1e99;
pub const SQLITE_U64_DIGITS: usize = 20;
pub const SQLITE_FAULTINJECTOR_COUNT: i32 = 1;
pub const SQLITE_MUTEX_STATIC_TEMPDIR: i32 = 11;
pub const SQLITE_TRACE_LEGACY: u8 = 0x40;
pub const SQLITE_TRACE_XPROFILE: u8 = 0x80;
pub const SQLITE_TRACE_NONLEGACY_MASK: u8 = 0x0f;
pub const MEMTYPE_HEAP: u8 = 0x01;
pub const MEMTYPE_LOOKASIDE: u8 = 0x02;
pub const MEMTYPE_PCACHE: u8 = 0x04;
pub const SQLITE_ASCII: bool = true;
pub const OMIT_TEMPDB: bool = false;
pub const SQLITE_PTRSIZE: usize = std::mem::size_of::<usize>();
pub const SQLITE_BIGENDIAN: bool = cfg!(target_endian = "big");
pub const SQLITE_LITTLEENDIAN: bool = cfg!(target_endian = "little");
pub const SQLITE_BYTEORDER: i32 = if SQLITE_LITTLEENDIAN { 1234 } else { 4321 };
pub const EXP754: u64 = 0x7ff << 52;
pub const MAN754: u64 = (1 << 52) - 1;

pub const fn is_nan_bits(bits: u64) -> bool {
    bits & EXP754 == EXP754 && bits & MAN754 != 0
}

pub const fn is_overflow_bits(bits: u64) -> bool {
    bits & EXP754 == EXP754
}

pub const fn hi(bits: u32) -> u64 {
    (bits as u64) << 32
}

pub const fn mask_bit(n: u32) -> u64 {
    1 << n
}

pub const fn mask_bit32(n: u32) -> u32 {
    1 << n
}

pub const fn safe_mask_bit32(n: u32) -> u32 {
    if n < u32::BITS {
        mask_bit32(n)
    } else {
        0
    }
}

pub const fn is_big_int(value: i64) -> bool {
    value & !0xffff_ffff != 0
}

pub const fn is_power_of_two_or_zero(value: usize) -> bool {
    value & value.wrapping_sub(1) == 0
}

pub const fn within(offset: usize, range: std::ops::Range<usize>) -> bool {
    offset >= range.start && offset < range.end
}

pub const fn crosses_end(end: usize, range: std::ops::Range<usize>) -> bool {
    range.start < end && range.end > end
}

pub const fn schema_table(db: DbId) -> &'static [u8] {
    if db.0 == 1 {
        LEGACY_TEMP_SCHEMA_TABLE
    } else {
        LEGACY_SCHEMA_TABLE
    }
}

pub const fn round_down_8(value: usize) -> usize {
    value & !7
}

pub const fn round_8(value: usize) -> Option<usize> {
    match value.checked_add(7) {
        Some(value) => Some(round_down_8(value)),
        None => None,
    }
}

pub const fn round_pointer_units_8(value: usize) -> Option<usize> {
    if SQLITE_PTRSIZE == 8 {
        Some(value)
    } else {
        round_8(value)
    }
}

pub const fn skip_utf8(bytes: &[u8]) -> usize {
    if bytes.is_empty() {
        return 0;
    }
    let mut i = 1;
    if bytes[0] >= 0xc0 {
        while i < bytes.len() && bytes[i] & 0xc0 == 0x80 {
            i += 1;
        }
    }
    i
}

pub const fn strlen30_nn(bytes: &[u8]) -> usize {
    let mut i = 0;
    while i < bytes.len() && bytes[i] != 0 {
        i += 1;
    }
    i & 0x3fff_ffff
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct DbMask(u32);

impl DbMask {
    pub const fn test(self, db: DbId) -> bool {
        self.0 & (1 << db.0) != 0
    }

    pub fn set(&mut self, db: DbId) {
        self.0 |= 1 << db.0;
    }

    pub fn clear(&mut self) {
        self.0 = 0;
    }

    pub fn union(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DbId(u8);

impl DbId {
    pub const MAIN: Self = Self(0);
    pub const TEMP: Self = Self(1);

    pub const fn new(index: u8) -> Option<Self> {
        if (index as usize) < SQLITE_MAX_DB {
            Some(Self(index))
        } else {
            None
        }
    }

    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

macro_rules! ids {
    ($($name:ident),+ $(,)?) => {$(
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);
    )+};
}

ids!(
    AggInfoId,
    BlobId,
    BtreeId,
    ConnectionId,
    CteUseId,
    CursorId,
    ExprId,
    ExprListId,
    ForeignKeyId,
    FunctionId,
    IdListId,
    IndexId,
    ModuleId,
    Pc,
    Register,
    SchemaId,
    SelectId,
    SourceListId,
    StatementId,
    SubProgramId,
    TableId,
    TriggerId,
    UpsertId,
    VirtualTableId,
    WindowId,
);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[repr(u8)]
pub enum Encoding {
    #[default]
    Utf8 = 1,
    Utf16Le = 2,
    Utf16Be = 3,
}

pub const SQLITE_UTF16NATIVE: Encoding = if cfg!(target_endian = "little") {
    Encoding::Utf16Le
} else {
    Encoding::Utf16Be
};
pub const ENC_MASK: u8 = 0x1f;
pub const ENC_KEEPBOM: u8 = 0x80;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum Affinity {
    #[default]
    None = b'@',
    Blob = b'A',
    Text = b'B',
    Numeric = b'C',
    Integer = b'D',
    Real = b'E',
    FlexNum = b'F',
    Defer = b'X',
}

impl Affinity {
    pub const fn is_numeric(self) -> bool {
        self as u8 >= Self::Numeric as u8
    }
}

pub const SQLITE_AFF_MASK: u8 = 0x47;
pub const SQLITE_JUMPIFNULL: u8 = 0x10;
pub const SQLITE_NULLEQ: u8 = 0x80;
pub const SQLITE_NOTNULL: u8 = SQLITE_JUMPIFNULL | SQLITE_NULLEQ;

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Null,
    /// Internal virtual-table update marker. Its SQL type is NULL.
    NoChange,
    Integer(i64),
    IntReal(i64),
    Real(f64),
    Text {
        bytes: Vec<u8>,
        encoding: Encoding,
    },
    Blob(Vec<u8>),
    ZeroBlob(u64),
    BlobWithZeros {
        prefix: Vec<u8>,
        tail: u64,
    },
}

impl Value {
    pub const fn is_null(&self) -> bool {
        matches!(self, Self::Null | Self::NoChange)
    }

    pub const fn is_no_change(&self) -> bool {
        matches!(self, Self::NoChange)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum ConflictAction {
    #[default]
    None = 0,
    Rollback = 1,
    Abort = 2,
    Fail = 3,
    Ignore = 4,
    Replace = 5,
    Update = 6,
    Restrict = 7,
    SetNull = 8,
    SetDefault = 9,
    Cascade = 10,
    Default = 11,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum RaiseAction {
    Rollback = ConflictAction::Rollback as u8,
    Abort = ConflictAction::Abort as u8,
    Fail = ConflictAction::Fail as u8,
    Ignore = ConflictAction::Ignore as u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RaiseEffect {
    RollbackTransaction,
    RollbackStatement,
    KeepPriorChanges,
    Ignore,
}

impl RaiseAction {
    pub const fn effect(self) -> RaiseEffect {
        match self {
            Self::Rollback => RaiseEffect::RollbackTransaction,
            Self::Abort => RaiseEffect::RollbackStatement,
            Self::Fail => RaiseEffect::KeepPriorChanges,
            Self::Ignore => RaiseEffect::Ignore,
        }
    }

    pub const fn result_code(self) -> ResultCode {
        match self {
            Self::Ignore => ResultCode::OK,
            _ => ResultCode::CONSTRAINT_TRIGGER,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum SavepointOp {
    Begin = 0,
    Release = 1,
    Rollback = 2,
}

#[derive(Debug)]
pub struct Savepoint {
    pub name: Box<[u8]>,
    pub deferred_constraints: i64,
    pub deferred_immediate_constraints: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum OpenState {
    Open = 0x76,
    Closed = 0xce,
    Sick = 0xba,
    Busy = 0x6d,
    Error = 0xd5,
    Zombie = 0xa7,
}

pub const SQLITE_PRINTF_INTERNAL: u8 = 0x01;
pub const SQLITE_PRINTF_SQLFUNC: u8 = 0x02;
pub const SQLITE_PRINTF_MALLOCED: u8 = 0x04;

#[derive(Debug)]
pub struct StrAccum<A = ()> {
    pub(crate) buffer: FormattedString,
    pub(crate) descriptor: Option<Allocation>,
    pub(crate) max_allocation: u32,
    pub(crate) printf_flags: u8,
    pub(crate) error: Option<ResultCode>,
    pub(crate) fixed_buffer: bool,
    pub(crate) allocator: A,
}

#[derive(Debug, PartialEq, Eq)]
pub struct AccumulatedString {
    pub bytes: FormattedString,
    pub truncated: bool,
}

impl StrAccum {
    pub const fn new(max_allocation: u32, printf_flags: u8) -> Self {
        Self {
            buffer: FormattedString::empty(),
            descriptor: None,
            max_allocation,
            printf_flags,
            error: None,
            fixed_buffer: false,
            allocator: (),
        }
    }

    pub const fn failed(code: ResultCode) -> Self {
        Self {
            buffer: FormattedString::empty(),
            descriptor: None,
            max_allocation: 0,
            printf_flags: 0,
            error: Some(code),
            fixed_buffer: false,
            allocator: (),
        }
    }

    pub fn from_buffer(buffer: Vec<u8>, max_allocation: u32, printf_flags: u8) -> Self {
        Self {
            buffer: FormattedString::from_base(buffer),
            descriptor: None,
            max_allocation,
            printf_flags,
            error: None,
            fixed_buffer: max_allocation == 0,
            allocator: (),
        }
    }

    pub(crate) fn with_allocator<A>(self, allocator: A) -> StrAccum<A> {
        StrAccum {
            buffer: self.buffer,
            descriptor: self.descriptor,
            max_allocation: self.max_allocation,
            printf_flags: self.printf_flags,
            error: self.error,
            fixed_buffer: self.fixed_buffer,
            allocator,
        }
    }
}

impl<A> StrAccum<A> {
    pub const fn error(&self) -> Option<ResultCode> {
        self.error
    }

    pub const fn printf_flags(&self) -> u8 {
        self.printf_flags
    }

    pub const fn is_malloced(&self) -> bool {
        self.printf_flags & SQLITE_PRINTF_MALLOCED != 0
    }

    pub fn text(&self) -> &[u8] {
        &self.buffer
    }
}

impl<A: AccumulatorAllocator> StrAccum<A> {
    pub fn append(&mut self, bytes: &[u8]) -> DbResult<()> {
        if let Some(code) = self.error {
            return Err(DbError::new(
                code,
                "string accumulator is in an error state",
            ));
        }
        crate::printf::sqlite3_str_append(self, bytes)
    }

    pub fn finish(self) -> DbResult<AccumulatedString> {
        crate::printf::finish_accumulator(self)
    }
}

pub type Sqlite3Str = StrAccum;
pub type RCStr = Arc<RcString>;

pub type LogSink = Arc<dyn Fn(ResultCode, &[u8]) + Send + Sync>;
pub type FaultHook = Arc<dyn Fn(i32) -> ResultCode + Send + Sync>;
pub type LocaltimeHook = Arc<dyn Fn(i64) -> DbResult<LocalTime> + Send + Sync>;

/// Test controls on the owner of the generator state, not just its initial seed.
pub trait PrngStateControl {
    fn prng_save_state(&mut self);
    /// Restore the last snapshot, or reset to uninitialized if none has been saved.
    fn prng_restore_state(&mut self);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LocalTime {
    pub year: i32,
    pub month: u8,
    pub day: u8,
    pub hour: u8,
    pub minute: u8,
    pub second: u8,
}

/// Connection-independent page slots owned by an embedding application.
pub trait PageCacheBacking: Send + Sync {
    fn with_slot(&self, index: usize, len: usize, visit: &mut dyn FnMut(&mut [u8]));
}

pub struct Sqlite3Config {
    pub memory_status: bool,
    pub core_mutex: bool,
    pub full_mutex: bool,
    pub open_uri: bool,
    pub covering_index_scan: bool,
    pub small_malloc: bool,
    pub extra_schema_checks: bool,
    pub max_string_len: i32,
    pub never_corrupt: bool,
    pub lookaside_size: u16,
    pub lookaside_count: u32,
    pub statement_spill: i32,
    pub heap: Option<Box<[u8]>>,
    pub min_heap_request: i32,
    pub max_heap_request: i32,
    pub mmap_size: i64,
    pub max_mmap_size: i64,
    pub page_buffer: Option<Box<[u8]>>,
    pub external_page_buffer: Option<Arc<dyn PageCacheBacking>>,
    pub page_size: i32,
    pub page_count: i32,
    pub max_parser_stack: i32,
    pub shared_cache_enabled: bool,
    pub sorter_pma_size: u32,
    pub initialized: bool,
    pub init_in_progress: bool,
    pub mutex_initialized: bool,
    pub allocator_initialized: bool,
    pub page_cache_initialized: bool,
    pub init_mutex_refs: u32,
    pub log: Option<LogSink>,
    pub memdb_max_size: i64,
    pub fault_hook: Option<FaultHook>,
    pub fail_localtime: bool,
    pub alternate_localtime: Option<LocaltimeHook>,
    pub once_reset_threshold: i32,
    pub sorter_ref_size: u32,
    pub prng_seed: u32,
}

impl Default for Sqlite3Config {
    fn default() -> Self {
        Self {
            memory_status: SQLITE_DEFAULT_MEMSTATUS,
            core_mutex: true,
            full_mutex: true,
            open_uri: global::SQLITE_USE_URI,
            covering_index_scan: global::SQLITE_ALLOW_COVERING_INDEX_SCAN,
            small_malloc: false,
            extra_schema_checks: true,
            max_string_len: 0x7fff_fffe,
            never_corrupt: false,
            lookaside_size: global::SQLITE_DEFAULT_LOOKASIDE.0,
            lookaside_count: global::SQLITE_DEFAULT_LOOKASIDE.1,
            statement_spill: global::SQLITE_STMTJRNL_SPILL,
            heap: None,
            min_heap_request: 0,
            max_heap_request: 0,
            mmap_size: SQLITE_DEFAULT_MMAP_SIZE,
            max_mmap_size: SQLITE_MAX_MMAP_SIZE,
            page_buffer: None,
            external_page_buffer: None,
            page_size: 0,
            page_count: SQLITE_DEFAULT_PCACHE_INITSZ,
            max_parser_stack: 0,
            shared_cache_enabled: false,
            sorter_pma_size: global::SQLITE_SORTER_PMASZ,
            initialized: false,
            init_in_progress: false,
            mutex_initialized: false,
            allocator_initialized: false,
            page_cache_initialized: false,
            init_mutex_refs: 0,
            log: None,
            memdb_max_size: global::SQLITE_MEMDB_DEFAULT_MAXSIZE,
            fault_hook: None,
            fail_localtime: false,
            alternate_localtime: None,
            once_reset_threshold: 0x7fff_fffe,
            sorter_ref_size: SQLITE_DEFAULT_SORTERREF_SIZE,
            prng_seed: 0,
        }
    }
}

impl Sqlite3Config {
    pub const fn corrupt_db(&self) -> bool {
        !self.never_corrupt
    }
}

pub struct BusyHandler {
    callback: Option<Box<dyn FnMut(i32) -> bool + Send>>,
    pub count: i32,
}

impl BusyHandler {
    pub fn new(callback: Option<Box<dyn FnMut(i32) -> bool + Send>>) -> Self {
        Self { callback, count: 0 }
    }

    pub fn reset(&mut self) {
        self.count = 0;
    }

    pub fn invoke(&mut self) -> bool {
        if self.count < 0 {
            return false;
        }
        let Some(callback) = &mut self.callback else {
            return false;
        };
        if callback(self.count) {
            self.count = self.count.saturating_add(1);
            true
        } else {
            self.count = -1;
            false
        }
    }
}

#[derive(Default)]
pub struct InterruptFlag(AtomicBool);

impl InterruptFlag {
    pub fn load(&self) -> bool {
        self.0.load(AtomicOrdering::Relaxed)
    }

    pub fn store(&self, interrupted: bool) {
        self.0.store(interrupted, AtomicOrdering::Relaxed);
    }
}

#[derive(Debug)]
pub enum SQLiteThread<T> {
    Spawned(JoinHandle<T>),
    Completed(T),
}

impl<T: Send + 'static> SQLiteThread<T> {
    pub fn start(task: impl FnOnce() -> T + Send + 'static, fault: Option<&FaultHook>) -> Self {
        if fault.is_some_and(|callback| callback(200) != ResultCode::OK) {
            return Self::Completed(task());
        }
        // Builder::spawn consumes its closure even on failure. Keep the task
        // in a shared slot so the caller can still execute it on that path.
        let slot = Arc::new(Mutex::new(Some(task)));
        let worker = Arc::clone(&slot);
        let take_task = |slot: &Mutex<Option<_>>| {
            slot.lock()
                .expect("worker task lock")
                .take()
                .expect("worker task taken once")
        };
        match thread::Builder::new().spawn(move || {
            let task = take_task(&worker);
            task()
        }) {
            Ok(thread) => Self::Spawned(thread),
            Err(_) => {
                let task = take_task(&slot);
                Self::Completed(task())
            }
        }
    }

    pub fn join(self) -> DbResult<T> {
        match self {
            Self::Completed(result) => Ok(result),
            Self::Spawned(thread) => thread
                .join()
                .map_err(|_| DbError::new(ResultCode::ERROR, "SQLite worker panicked")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(i32)]
pub enum CheckpointMode {
    Noop = -1,
    Passive = 0,
    Full = 1,
    Restart = 2,
    Truncate = 3,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckpointFrames {
    pub log: i32,
    pub backfilled: i32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckpointOutcome {
    Complete(Option<CheckpointFrames>),
    Busy(Option<CheckpointFrames>),
}

impl CheckpointOutcome {
    pub const fn after_backfill(
        requested: CheckpointMode,
        effective: CheckpointMode,
        interrupted_by_busy: bool,
        frames: CheckpointFrames,
    ) -> Self {
        if interrupted_by_busy || requested as i32 != effective as i32 {
            Self::Busy(Some(frames))
        } else {
            Self::Complete(Some(frames))
        }
    }

    pub const fn status(self) -> ResultCode {
        match self {
            Self::Complete(_) => ResultCode::OK,
            Self::Busy(_) => ResultCode::BUSY,
        }
    }

    pub const fn frames(self) -> Option<CheckpointFrames> {
        match self {
            Self::Complete(frames) | Self::Busy(frames) => frames,
        }
    }
}

pub trait CheckpointHost {
    fn checkpoint(&mut self, db: Option<DbId>, mode: CheckpointMode)
        -> DbResult<CheckpointOutcome>;
}

pub const INITFLAG_ALTER_MASK: u32 = 0x0007;
pub const INITFLAG_ALTER_RENAME: u32 = 0x0001;
pub const INITFLAG_ALTER_DROP: u32 = 0x0002;
pub const INITFLAG_ALTER_ADD: u32 = 0x0003;
pub const INITFLAG_ALTER_DROP_CONS: u32 = 0x0004;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum SchemaLoadState {
    #[default]
    Idle = 0,
    Loading = 1,
    StrictAlterReload = 2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum ImposterMode {
    #[default]
    Off = 0,
    Writable = 1,
    ReadOnly = 2,
}

impl ImposterMode {
    pub const fn table_flags(self) -> TableFlags {
        match self {
            Self::Off => TableFlags(0),
            Self::Writable => TableFlags::IMPOSTER,
            Self::ReadOnly => TableFlags::IMPOSTER.union(TableFlags::READONLY),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnresolvedFunction {
    Unknown,
    InternalOnly,
}

impl SchemaLoadState {
    pub const fn for_reload(init_flags: u32) -> Self {
        if init_flags & INITFLAG_ALTER_ADD != 0 {
            Self::StrictAlterReload
        } else {
            Self::Loading
        }
    }

    pub const fn reports_unresolved(self, unresolved: UnresolvedFunction) -> bool {
        match self {
            Self::Idle => true,
            Self::Loading => false,
            Self::StrictAlterReload => matches!(unresolved, UnresolvedFunction::InternalOnly),
        }
    }
}

#[derive(Debug, Default)]
pub struct SchemaInitInfo {
    pub new_root_page: u32,
    pub db: Option<DbId>,
    pub busy: SchemaLoadState,
    pub orphan_trigger: bool,
    pub imposter_table: ImposterMode,
    pub reopen_memdb: bool,
}

impl SchemaInitInfo {
    pub fn begin_reload(&mut self, flags: u32) {
        self.busy = SchemaLoadState::for_reload(flags);
    }

    pub fn end_reload(&mut self) {
        self.busy = SchemaLoadState::Idle;
    }
}

#[derive(Debug)]
pub struct InitData {
    pub db: DbId,
    pub error: Option<DbError>,
    pub flags: u32,
    pub rows_processed: u32,
    pub max_page: u32,
}

pub trait VarintCodec {
    fn read_varint32(&self, input: &[u8]) -> DbResult<(u32, u8)>;
    fn write_varint(&self, output: &mut [u8], value: u64) -> DbResult<u8>;
}

pub fn get_varint32(codec: &impl VarintCodec, input: &[u8]) -> DbResult<(u32, u8)> {
    let first = *input
        .first()
        .ok_or_else(|| DbError::new(ResultCode::CORRUPT, "empty varint input"))?;
    if first < 0x80 {
        Ok((u32::from(first), 1))
    } else {
        codec.read_varint32(input)
    }
}

pub fn get_varint32_nr(codec: &impl VarintCodec, input: &[u8]) -> DbResult<u32> {
    get_varint32(codec, input).map(|(value, _)| value)
}

pub fn put_varint32(codec: &impl VarintCodec, output: &mut [u8], value: u32) -> DbResult<u8> {
    let first = output
        .first_mut()
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "empty varint output"))?;
    if value < 0x80 {
        *first = value as u8;
        Ok(1)
    } else {
        codec.write_varint(output, u64::from(value))
    }
}

pub const SQLITE_FUNC_ENCMASK: u32 = 0x0000_0003;
pub const SQLITE_FUNC_LIKE: u32 = 0x0000_0004;
pub const SQLITE_FUNC_CASE: u32 = 0x0000_0008;
pub const SQLITE_FUNC_EPHEM: u32 = 0x0000_0010;
pub const SQLITE_FUNC_NEEDCOLL: u32 = 0x0000_0020;
pub const SQLITE_FUNC_LENGTH: u32 = 0x0000_0040;
pub const SQLITE_FUNC_TYPEOF: u32 = 0x0000_0080;
pub const SQLITE_FUNC_BYTELEN: u32 = SQLITE_FUNC_LENGTH | SQLITE_FUNC_TYPEOF;
pub const SQLITE_FUNC_COUNT: u32 = 0x0000_0100;
pub const SQLITE_FUNC_UNLIKELY: u32 = 0x0000_0400;
pub const SQLITE_FUNC_CONSTANT: u32 = 0x0000_0800;
pub const SQLITE_FUNC_MINMAX: u32 = 0x0000_1000;
pub const SQLITE_FUNC_SLOCHNG: u32 = 0x0000_2000;
pub const SQLITE_FUNC_TEST: u32 = 0x0000_4000;
pub const SQLITE_FUNC_RUNONLY: u32 = 0x0000_8000;
pub const SQLITE_FUNC_WINDOW: u32 = 0x0001_0000;
pub const SQLITE_FUNC_INTERNAL: u32 = 0x0004_0000;
pub const SQLITE_FUNC_DIRECT: u32 = 0x0008_0000;
pub const SQLITE_SUBTYPE: u32 = 0x0010_0000;
pub const SQLITE_FUNC_UNSAFE: u32 = 0x0020_0000;
pub const SQLITE_FUNC_INLINE: u32 = 0x0040_0000;
pub const SQLITE_FUNC_BUILTIN: u32 = 0x0080_0000;
pub const SQLITE_RESULT_SUBTYPE: u32 = 0x0100_0000;
pub const SQLITE_FUNC_ANYORDER: u32 = 0x0800_0000;
/// The adapter invokes this scalar with a scoped loan of the live connection.
pub const SQLITE_FUNC_ADAPTER_SCOPED: u32 = 0x1000_0000;
pub const SQLITE_FUNC_NATIVE_SCOPED: u32 = 0x2000_0000;
pub const SQLITE_SELFORDER1: u32 = 0x0200_0000;
pub const SQLITE_FUNC_HASH_SZ: usize = 23;

pub const fn function_hash(first_folded: u8, len: usize) -> usize {
    ((first_folded as usize) + len) % SQLITE_FUNC_HASH_SZ
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum InlineFunction {
    Coalesce = 0,
    ImpliesNonnullRow = 1,
    ExprImpliesExpr = 2,
    ExprCompare = 3,
    Affinity = 4,
    Iif = 5,
    SqliteOffset = 6,
    Unlikely = 99,
}

pub struct FuncDestructor(Option<Box<dyn FnOnce() + Send + Sync>>);

impl FuncDestructor {
    pub fn new(callback: impl FnOnce() + Send + Sync + 'static) -> Self {
        Self(Some(Box::new(callback)))
    }
}

impl Drop for FuncDestructor {
    fn drop(&mut self) {
        if let Some(callback) = self.0.take() {
            callback();
        }
    }
}

/// Internal auxiliary data shared by function opcodes in one statement execution.
pub trait StatementAuxData {
    /// Borrow the state at a negative key for in-place mutation or downcasting.
    /// Nonnegative keys are reserved for opcode-local argument data and are not found here.
    fn get_mut(&mut self, key: i32) -> Option<&mut (dyn Any + Send)>;

    /// Store owned state at a negative key, dropping any previous value on replacement.
    /// An error (MISUSE for a nonnegative key or NOMEM on allocation failure)
    /// drops the incoming value and leaves existing state intact.
    /// Callbacks can report NOMEM with [`FunctionContext::set_error_nomem`].
    fn insert(&mut self, key: i32, value: Box<dyn Any + Send>) -> DbResult<()>;
}

/// A statement-owned store. Reuse it across calls and clear it when execution halts or resets.
#[derive(Default)]
pub struct StatementAuxDataStore {
    entries: Vec<(i32, Box<dyn Any + Send>)>,
}

impl StatementAuxDataStore {
    pub fn clear(&mut self) {
        // SQLite releases the most recently inserted keys first.
        while let Some((_, value)) = self.entries.pop() {
            drop(value);
        }
    }

    fn entry_mut(&mut self, key: i32) -> Option<&mut Box<dyn Any + Send>> {
        self.entries
            .iter_mut()
            .find(|(entry_key, _)| *entry_key == key)
            .map(|(_, value)| value)
    }
}

impl StatementAuxData for StatementAuxDataStore {
    fn get_mut(&mut self, key: i32) -> Option<&mut (dyn Any + Send)> {
        self.entry_mut(key).map(Box::as_mut)
    }

    fn insert(&mut self, key: i32, value: Box<dyn Any + Send>) -> DbResult<()> {
        if key >= 0 {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "statement auxiliary data key must be negative",
            ));
        }
        if let Some(entry) = self.entry_mut(key) {
            *entry = value;
        } else {
            self.entries.try_reserve(1)?;
            self.entries.push((key, value));
        }
        Ok(())
    }
}

impl Drop for StatementAuxDataStore {
    fn drop(&mut self) {
        self.clear();
    }
}

/// Auxiliary data for the current function opcode, separate from statement-wide keys.
pub trait ArgumentAuxData {
    /// Borrow state for a zero-based argument index for mutation or downcasting.
    fn get_mut(&mut self, index: usize) -> Option<&mut (dyn Any + Send)>;

    /// Replace the argument's state, dropping any previous value.
    /// On allocation failure, drop the incoming value and leave the store unchanged.
    fn insert(&mut self, index: usize, value: Box<dyn Any + Send>) -> DbResult<()>;
}

/// State for one function opcode in one execution frame.
#[derive(Default)]
pub struct ArgumentAuxDataStore {
    // Newest first, matching SQLite's destructor order within an opcode.
    entries: Vec<(usize, Box<dyn Any + Send>)>,
}

impl ArgumentAuxDataStore {
    /// After a callback, keep only entries whose zero-based index is set in P1.
    /// Indices 32 and above are always evicted.
    pub fn retain_mask(&mut self, mask: u32) {
        self.entries
            .retain(|(index, _)| *index < u32::BITS as usize && mask & (1 << *index) != 0);
    }

    /// Drop all entries when the execution frame is discarded or reset.
    pub fn clear(&mut self) {
        for (_, value) in self.entries.drain(..) {
            drop(value);
        }
    }

    fn entry_mut(&mut self, index: usize) -> Option<&mut Box<dyn Any + Send>> {
        self.entries
            .iter_mut()
            .find(|(entry_index, _)| *entry_index == index)
            .map(|(_, value)| value)
    }
}

impl ArgumentAuxData for ArgumentAuxDataStore {
    fn get_mut(&mut self, index: usize) -> Option<&mut (dyn Any + Send)> {
        self.entry_mut(index).map(Box::as_mut)
    }

    fn insert(&mut self, index: usize, value: Box<dyn Any + Send>) -> DbResult<()> {
        if let Some(entry) = self.entry_mut(index) {
            *entry = value;
        } else {
            self.entries.try_reserve(1)?;
            self.entries.insert(0, (index, value));
        }
        Ok(())
    }
}

impl Drop for ArgumentAuxDataStore {
    fn drop(&mut self) {
        self.clear();
    }
}

pub(crate) fn function_host_unavailable() -> DbError {
    DbError::new(
        ResultCode::MISUSE,
        "function context has no connection host",
    )
}

pub(crate) fn sql_extension_loading_denied() -> DbError {
    DbError::new(ResultCode::ERROR, "not authorized")
}

pub(crate) fn aggregate_step_required() -> DbError {
    DbError::new(ResultCode::MISUSE, "aggregate step context required")
}

pub(crate) fn mutable_function_arguments_required() -> DbError {
    DbError::new(ResultCode::MISUSE, "mutable function arguments required")
}

pub trait FunctionContext {
    /// The database encoding, which need not match the argument or function encoding.
    fn connection_encoding(&self) -> Encoding {
        Encoding::Utf8
    }

    /// Read the current connection error without changing it or the callback result.
    /// Preserve the extended code and the connection's usual diagnostic bytes,
    /// even when there is no custom message. Return `None` if there is no
    /// connection error or the context cannot access it.
    fn connection_error(&self) -> Option<DbError> {
        None
    }

    /// The current SQLITE_LIMIT_LIKE_PATTERN_LENGTH in bytes.
    fn like_pattern_length_limit(&self) -> usize {
        crate::sqlitelimit::SQLITE_MAX_LIKE_PATTERN_LENGTH as usize
    }

    /// The current SQLITE_LIMIT_LENGTH in bytes. Standalone contexts use SQLite's default.
    fn result_length_limit(&self) -> usize {
        crate::sqlitelimit::SQLITE_MAX_LENGTH as usize
    }

    /// Render SQLite's SQL `format()` arguments as UTF-8 bytes using the current length limit.
    fn format_sql(&mut self, format: &[u8], args: &[FunctionValue<'_>]) -> DbResult<Vec<u8>> {
        crate::printf::format_callback_values(None, self.result_length_limit(), format, args)
    }

    /// Fill the buffer with bytes from SQLite's VFS-seeded PRNG.
    fn random_bytes(&mut self, _output: &mut [u8]) -> DbResult<()> {
        Err(function_host_unavailable())
    }

    fn last_insert_rowid(&self) -> DbResult<i64> {
        Err(function_host_unavailable())
    }

    fn changes(&self) -> DbResult<i64> {
        Err(function_host_unavailable())
    }

    fn total_changes(&self) -> DbResult<i64> {
        Err(function_host_unavailable())
    }

    fn extension_loading_allowed(&self) -> bool {
        false
    }

    fn load_extension(&mut self, _path: &[u8], _entry: Option<&[u8]>) -> DbResult<()> {
        Err(sql_extension_loading_denied())
    }

    /// Signal that this aggregate step did not select the current row.
    fn skip_accumulator_load(&mut self) {
        self.set_error(aggregate_step_required());
    }

    /// Transfer ownership of the value to the output cell.
    fn set_result(&mut self, value: Value);
    /// Retag the live output cell's integer result without overwriting its metadata.
    fn result_int_real(&mut self) -> DbResult<()> {
        Err(function_host_unavailable())
    }
    /// Forward a callback value with its subtype. A Mem-backed result aliases
    /// a pointer payload without extending the source's ownership.
    /// The default supports SQL values only and reports MISUSE for pointers.
    fn set_result_value(&mut self, value: FunctionValue<'_>) {
        match value.to_sql_result() {
            Ok(result) => {
                self.set_result(result);
                if let Some(subtype) = value.subtype() {
                    self.set_result_subtype(subtype);
                }
            }
            Err(error) if error.code == ResultCode::NOMEM => self.set_error_nomem(),
            Err(error) => self.set_error(error),
        }
    }
    /// Publish owned text and return its origin if its bytes and encoding are retained.
    /// Contexts without origin tracking still publish the text, but return `None`.
    fn set_result_text_with_origin(
        &mut self,
        bytes: Vec<u8>,
        encoding: Encoding,
    ) -> Option<TextOrigin> {
        self.set_result(Value::Text { bytes, encoding });
        None
    }
    /// Copy the bytes into the output cell, using its allocation budget.
    /// Pass an encoding for text or `None` for a blob.
    fn set_result_transient(&mut self, bytes: &[u8], encoding: Option<Encoding>);
    /// Publish bytes with a release callback owned by the resulting cell.
    fn set_result_managed(
        &mut self,
        bytes: Vec<u8>,
        encoding: Option<Encoding>,
        destructor: FuncDestructor,
    ) {
        self.set_result_transient(&bytes, encoding);
        drop(destructor);
    }
    fn set_result_pointer(
        &mut self,
        value: Box<dyn std::any::Any + Send + Sync>,
        tag: &[u8],
        destructor: Option<FuncDestructor>,
    );
    fn set_result_subtype(&mut self, subtype: u8);
    fn argument_subtype(&self, index: usize) -> Option<u8>;
    /// Report a callback error without signaling an allocation failure.
    fn set_error(&mut self, error: DbError);
    /// Clear the result and record a sticky allocation failure.
    fn set_error_nomem(&mut self);
    /// Borrow the statement's auxiliary data if this invocation has a statement store.
    fn statement_aux_data(&mut self) -> Option<&mut dyn StatementAuxData> {
        None
    }
    /// Borrow the current function opcode's argument data, if supplied by the VM.
    fn argument_aux_data(&mut self) -> Option<&mut dyn ArgumentAuxData> {
        None
    }
    /// Read the statement's cached VFS time in Julian-day milliseconds, if available.
    /// Standalone contexts have no statement clock.
    fn stmt_current_time(&mut self) -> Option<i64> {
        None
    }
    /// Check before using a nondeterministic feature, not before every call to the function.
    /// The callback should report any returned error with [`Self::set_error`].
    fn check_nondeterministic(&self, _function: &str) -> DbResult<()> {
        Ok(())
    }
    fn aggregate_state(&mut self) -> &mut Option<Box<dyn std::any::Any + Send>>;
    fn collation(&self) -> Option<ResolvedCollation<'_>>;

    #[doc(hidden)]
    fn request_mutable_step(&mut self, _step: &MutableFunctionStep) {
        self.set_error(mutable_function_arguments_required());
    }
}

pub use crate::vdbemem::{FunctionValue, MutableFunctionContext, TextOrigin};

pub type FunctionStep = Arc<dyn Fn(&mut dyn FunctionContext, &[FunctionValue<'_>]) + Send + Sync>;
pub type MutableFunctionStep = Arc<dyn Fn(&mut dyn MutableFunctionContext<'_>) + Send + Sync>;
pub type FunctionFinal = Arc<dyn Fn(&mut dyn FunctionContext) + Send + Sync>;

#[derive(Clone)]
pub struct WindowCallbacks {
    pub value: FunctionFinal,
    pub inverse: FunctionStep,
}

#[derive(Clone)]
pub enum FunctionImplementation {
    Scalar(FunctionStep),
    Aggregate {
        step: FunctionStep,
        finalize: FunctionFinal,
        window: Option<WindowCallbacks>,
    },
    Inline(InlineFunction),
    Disabled,
}

impl FunctionImplementation {
    /// Register a scalar callback that converts its original argument cells in place.
    /// It must be invoked with live arguments, not immutable `FunctionValue` views.
    pub fn scalar_mut(step: MutableFunctionStep) -> Self {
        Self::Scalar(Self::mutable_step_adapter(step))
    }

    /// Register an aggregate xStep that converts its original argument cells in place.
    /// Finalization and window callbacks retain their existing signatures.
    pub fn aggregate_mut(
        step: MutableFunctionStep,
        finalize: FunctionFinal,
        window: Option<WindowCallbacks>,
    ) -> Self {
        Self::Aggregate {
            step: Self::mutable_step_adapter(step),
            finalize,
            window,
        }
    }

    fn mutable_step_adapter(step: MutableFunctionStep) -> FunctionStep {
        Arc::new(move |ctx, _| ctx.request_mutable_step(&step))
    }
}

pub struct FuncDef {
    pub name: Arc<[u8]>,
    pub arity: i16,
    pub encoding: Encoding,
    pub flags: u32,
    pub implementation: FunctionImplementation,
    pub destructor: Option<Arc<FuncDestructor>>,
}

impl FuncDef {
    pub fn disabled(name: Arc<[u8]>, arity: i16, encoding: Encoding) -> Self {
        Self {
            name,
            arity,
            encoding,
            flags: encoding as u32,
            implementation: FunctionImplementation::Disabled,
            destructor: None,
        }
    }

    pub fn builtin(
        name: Arc<[u8]>,
        arity: i16,
        flavor: BuiltinFunction,
        implementation: FunctionImplementation,
    ) -> Self {
        Self {
            name,
            arity,
            encoding: Encoding::Utf8,
            flags: flavor.flags() | SQLITE_FUNC_BUILTIN | Encoding::Utf8 as u32,
            implementation,
            destructor: None,
        }
    }

    pub fn is_callable(&self) -> bool {
        !matches!(self.implementation, FunctionImplementation::Disabled)
    }

    fn score(&self, arity: i16, encoding: Encoding) -> u8 {
        let score = if self.arity == arity {
            4
        } else if arity == -2 {
            return if self.is_callable() { 6 } else { 0 };
        } else if self.arity >= 0 || (self.arity < -2 && arity < -2 - self.arity) {
            return 0;
        } else {
            1
        };
        score
            + if encoding == self.encoding {
                2
            } else if encoding != Encoding::Utf8 && self.encoding != Encoding::Utf8 {
                1
            } else {
                0
            }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinFunction {
    Constant {
        needs_collation: bool,
        extra_flags: u32,
    },
    Volatile {
        needs_collation: bool,
    },
    Direct,
    Math,
    Json {
        cache: bool,
        reads_subtype: bool,
        writes_subtype: bool,
    },
    Inline {
        test: bool,
        flags: u32,
    },
    Date,
    PureDate,
    String {
        needs_collation: bool,
    },
    Like {
        flags: u32,
    },
    Aggregate {
        needs_collation: bool,
        flags: u32,
    },
    Internal,
}

impl BuiltinFunction {
    fn flags(self) -> u32 {
        use BuiltinFunction::*;
        let coll = |needed| if needed { SQLITE_FUNC_NEEDCOLL } else { 0 };
        match self {
            Constant {
                needs_collation,
                extra_flags,
            } => SQLITE_FUNC_CONSTANT | coll(needs_collation) | extra_flags,
            Volatile { needs_collation } => coll(needs_collation),
            Direct => SQLITE_FUNC_DIRECT | SQLITE_FUNC_UNSAFE,
            Math => SQLITE_FUNC_CONSTANT,
            Json {
                cache,
                reads_subtype,
                writes_subtype,
            } => {
                SQLITE_FUNC_CONSTANT
                    | (cache as u32 * SQLITE_FUNC_RUNONLY)
                    | (reads_subtype as u32 * SQLITE_SUBTYPE)
                    | (writes_subtype as u32 * SQLITE_RESULT_SUBTYPE)
            }
            Inline { test, flags } => {
                SQLITE_FUNC_CONSTANT
                    | SQLITE_FUNC_INLINE
                    | flags
                    | (test as u32 * (SQLITE_FUNC_INTERNAL | SQLITE_FUNC_TEST))
            }
            Date => SQLITE_FUNC_SLOCHNG,
            PureDate => SQLITE_FUNC_SLOCHNG | SQLITE_FUNC_CONSTANT,
            String { needs_collation } => SQLITE_FUNC_SLOCHNG | coll(needs_collation),
            Like { flags } => SQLITE_FUNC_CONSTANT | flags,
            Aggregate {
                needs_collation,
                flags,
            } => coll(needs_collation) | flags,
            Internal => SQLITE_FUNC_DIRECT | SQLITE_FUNC_INTERNAL | SQLITE_FUNC_CONSTANT,
        }
    }
}

#[derive(Default)]
pub struct FuncDefHash {
    buckets: [Vec<FuncDef>; SQLITE_FUNC_HASH_SZ],
}

impl FuncDefHash {
    fn bucket(name: &[u8]) -> usize {
        function_hash(
            name.first().copied().map_or(0, global::to_lower),
            name.len(),
        )
    }

    pub fn insert(&mut self, definition: FuncDef) -> DbResult<()> {
        let bucket = &mut self.buckets[Self::bucket(&definition.name)];
        let index = bucket
            .iter()
            .position(|entry| entry.name.eq_ignore_ascii_case(&definition.name))
            .map_or(0, |head| head + 1);
        bucket.try_reserve(1)?;
        bucket.insert(index, definition);
        Ok(())
    }

    pub fn overloads<'a>(&'a self, name: &'a [u8]) -> impl Iterator<Item = &'a FuncDef> + 'a {
        self.buckets[Self::bucket(name)]
            .iter()
            .filter(move |definition| definition.name.eq_ignore_ascii_case(name))
    }

    pub fn definitions(&self) -> impl Iterator<Item = &FuncDef> {
        self.buckets.iter().flatten()
    }
}

#[derive(Clone, Copy)]
pub enum FunctionResolution<'a> {
    Callable(&'a FuncDef),
    Disabled(&'a FuncDef),
    Missing,
}

impl<'a> FunctionResolution<'a> {
    pub fn callable(self) -> Option<&'a FuncDef> {
        match self {
            Self::Callable(definition) => Some(definition),
            Self::Disabled(_) | Self::Missing => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionEncoding {
    One(Encoding),
    Any,
}

#[derive(Default)]
pub struct FunctionRegistry {
    // Lookups scan in reverse so newly appended overloads are tried first.
    definitions: Vec<FuncDef>,
    names: Hash<usize>,
}

impl FunctionRegistry {
    pub fn application_functions(&self) -> impl Iterator<Item = &FuncDef> {
        self.definitions.iter().filter(|def| def.is_callable())
    }

    pub fn functions_in_hash_order(&self) -> impl Iterator<Item = &FuncDef> {
        self.names.iter().flat_map(|name| {
            self.definitions
                .iter()
                .rev()
                .filter(move |def| def.name.as_ref() == name.key.as_ref())
        })
    }

    /// Identify an exact registry entry. Replacing or disabling an overload
    /// leaves its slot in place, so later overloads keep their IDs.
    pub fn function_id(
        &self,
        builtins: &FuncDefHash,
        definition: &FuncDef,
    ) -> DbResult<FunctionId> {
        let index = builtins
            .buckets
            .iter()
            .flatten()
            .chain(&self.definitions)
            .position(|entry| std::ptr::eq(entry, definition))
            .ok_or_else(|| {
                DbError::new(
                    ResultCode::INTERNAL,
                    "function definition is not registered",
                )
            })?;
        u32::try_from(index)
            .map(FunctionId)
            .map_err(|_| DbError::new(ResultCode::FULL, "function ID space exhausted"))
    }

    /// Return the exact application overload, including disabled ones, or insert a
    /// blank disabled overload without consulting built-ins or fallback matches.
    /// The caller handles statement invalidation and must leave the overload's key unchanged.
    pub fn find_or_create_exact(
        &mut self,
        name: &[u8],
        arity: i16,
        encoding: Encoding,
    ) -> DbResult<&mut FuncDef> {
        if !Self::valid_signature(name, arity) {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "invalid function registration",
            ));
        }
        if let Some(index) = self.definitions.iter().rposition(|entry| {
            entry.arity == arity
                && entry.encoding == encoding
                && entry.name.eq_ignore_ascii_case(name)
        }) {
            return Ok(&mut self.definitions[index]);
        }

        let name = match self.canonical_name(name) {
            Some(name) => name,
            None => Self::fold_name(name)?,
        };
        self.push_definition(FuncDef::disabled(name, arity, encoding))
    }

    fn push_definition(&mut self, definition: FuncDef) -> DbResult<&mut FuncDef> {
        self.definitions.try_reserve(1)?;
        let index = self.definitions.len();
        if self.names.find(&definition.name).is_none() {
            let mut name = Vec::new();
            name.try_reserve_exact(definition.name.len())?;
            name.extend_from_slice(&definition.name);
            self.names
                .insert(name.into_boxed_slice(), Some(index))
                .map_err(|(error, _)| error)?;
        }
        self.definitions.push(definition);
        Ok(&mut self.definitions[index])
    }

    fn valid_signature(name: &[u8], arity: i16) -> bool {
        name.len() <= u8::MAX as usize
            && !name.contains(&0)
            && (-1..=SQLITE_MAX_FUNCTION_ARG).contains(&arity)
    }

    fn canonical_name(&self, name: &[u8]) -> Option<Arc<[u8]>> {
        self.names
            .find(name)
            .map(|&index| Arc::clone(&self.definitions[index].name))
    }

    fn fold_name(name: &[u8]) -> DbResult<Arc<[u8]>> {
        let mut folded = Vec::new();
        folded.try_reserve_exact(name.len())?;
        folded.extend(name.iter().map(u8::to_ascii_lowercase));
        Ok(Arc::from(folded))
    }

    pub fn find_function<'a>(
        &'a self,
        builtins: &'a FuncDefHash,
        name: &[u8],
        arity: i16,
        encoding: Encoding,
        prefer_builtin: bool,
    ) -> FunctionResolution<'a> {
        fn best<'a>(
            definitions: impl Iterator<Item = &'a FuncDef>,
            arity: i16,
            encoding: Encoding,
        ) -> Option<&'a FuncDef> {
            let mut best = None;
            let mut score = 0;
            for definition in definitions {
                let candidate = definition.score(arity, encoding);
                if candidate > score {
                    best = Some(definition);
                    score = candidate;
                }
            }
            best
        }

        let mut candidate = best(
            self.definitions
                .iter()
                .rev()
                .filter(|def| def.name.eq_ignore_ascii_case(name)),
            arity,
            encoding,
        );
        if candidate.is_none() || prefer_builtin {
            candidate = best(
                builtins.buckets[FuncDefHash::bucket(name)]
                    .iter()
                    .filter(|def| def.name.eq_ignore_ascii_case(name)),
                arity,
                encoding,
            )
            .or(candidate);
        }
        match candidate {
            Some(definition) if definition.is_callable() => {
                FunctionResolution::Callable(definition)
            }
            Some(definition) => FunctionResolution::Disabled(definition),
            None => FunctionResolution::Missing,
        }
    }

    /// Connection-owned registration; publish invalidation before replacing the old callbacks.
    pub fn create_func(
        &mut self,
        builtins: &FuncDefHash,
        mut definition: FuncDef,
        encodings: FunctionEncoding,
        active_statements: bool,
        prefer_builtin: bool,
        expire_statements: impl FnMut(),
    ) -> DbResult<()> {
        definition.flags = (definition.flags
            & (SQLITE_FUNC_CONSTANT
                | SQLITE_FUNC_DIRECT
                | SQLITE_SUBTYPE
                | SQLITE_FUNC_UNSAFE
                | SQLITE_RESULT_SUBTYPE
                | SQLITE_SELFORDER1
                | SQLITE_FUNC_ADAPTER_SCOPED))
            ^ SQLITE_FUNC_UNSAFE;
        self.create_builtin_override(
            builtins,
            definition,
            encodings,
            active_statements,
            prefer_builtin,
            expire_statements,
        )
    }

    /// Register a connection-local function, such as a built-in override,
    /// with the replacement and invalidation rules of [`Self::create_func`].
    /// `definition.flags` uses trusted internal flags, not public registration flags.
    pub fn create_builtin_override(
        &mut self,
        builtins: &FuncDefHash,
        definition: FuncDef,
        encodings: FunctionEncoding,
        active_statements: bool,
        prefer_builtin: bool,
        mut expire_statements: impl FnMut(),
    ) -> DbResult<()> {
        if !Self::valid_signature(&definition.name, definition.arity)
            || matches!(definition.implementation, FunctionImplementation::Inline(_))
        {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "invalid function registration",
            ));
        }
        let EncodingList { values, count } = EncodingList::new(encodings);
        let extra_flags = definition.flags & !SQLITE_FUNC_ENCMASK;
        let mut canonical_name = self.canonical_name(&definition.name);
        for encoding in values.into_iter().take(count) {
            let existing = self.find_function(
                builtins,
                &definition.name,
                definition.arity,
                encoding,
                prefer_builtin,
            );
            let replacing = existing
                .callable()
                .is_some_and(|entry| entry.arity == definition.arity && entry.encoding == encoding);
            if replacing {
                if active_statements {
                    return Err(DbError::new(
                        ResultCode::BUSY,
                        "unable to delete/modify user-function due to active statements",
                    ));
                }
                expire_statements();
            } else if !definition.is_callable() {
                continue;
            }
            if canonical_name.is_none() {
                let name = if definition.name.iter().any(u8::is_ascii_uppercase) {
                    Self::fold_name(&definition.name)?
                } else {
                    Arc::clone(&definition.name)
                };
                canonical_name = Some(name);
            }
            let new_def = FuncDef {
                name: Arc::clone(canonical_name.as_ref().expect("canonical function name")),
                arity: definition.arity,
                encoding,
                flags: extra_flags | u32::from(encoding as u8),
                implementation: definition.implementation.clone(),
                destructor: definition.destructor.clone(),
            };
            if let Some(entry) = self.definitions.iter_mut().find(|entry| {
                entry.arity == new_def.arity
                    && entry.encoding == encoding
                    && entry.name == new_def.name
            }) {
                *entry = new_def;
            } else {
                self.push_definition(new_def)?;
            }
        }
        Ok(())
    }
}

struct EncodingList {
    values: [Encoding; 3],
    count: usize,
}

impl EncodingList {
    fn new(encodings: FunctionEncoding) -> Self {
        match encodings {
            FunctionEncoding::One(encoding) => Self {
                values: [encoding; 3],
                count: 1,
            },
            FunctionEncoding::Any => Self {
                values: [Encoding::Utf8, Encoding::Utf16Le, Encoding::Utf16Be],
                count: 3,
            },
        }
    }
}

pub type CollationComparator = dyn Fn(&[u8], &[u8]) -> Ordering + Send + Sync;

pub struct CollSeq {
    pub name: Box<[u8]>,
    pub encoding: Encoding,
    pub compare: Option<Box<CollationComparator>>,
    pub aligned: bool,
    /// Called for an installed registration on replacement or close, not on rejection.
    pub destructor: Option<Box<dyn FnOnce() + Send + Sync>>,
}

#[derive(Clone, Copy)]
pub struct ResolvedCollation<'a> {
    pub name: &'a [u8],
    pub encoding: Encoding,
    pub aligned: bool,
    pub compare: &'a CollationComparator,
}

#[derive(Clone, Copy)]
pub enum CollationLookup<'a> {
    Absent,
    Unresolved { name: &'a [u8], encoding: Encoding },
    Callable(ResolvedCollation<'a>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollationLookupMode {
    Existing,
    Create,
}

impl CollSeq {
    pub fn resolved(&self) -> Option<ResolvedCollation<'_>> {
        Some(ResolvedCollation {
            name: &self.name,
            encoding: self.encoding,
            aligned: self.aligned,
            compare: self.compare.as_deref()?,
        })
    }
}

#[derive(Default)]
struct CollationSlot {
    sequence: Option<CollSeq>,
    alias: Option<Encoding>,
    destructor: Option<FuncDestructor>,
}

impl CollationSlot {
    fn disarm_unresolved_destructor(&mut self) {
        if self
            .sequence
            .as_ref()
            .is_none_or(|seq| seq.compare.is_none())
        {
            if let Some(mut destructor) = self.destructor.take() {
                destructor.0.take();
            }
        }
    }
}

#[derive(Default)]
pub struct CollationRegistry {
    families: Hash<[CollationSlot; 3]>,
}

impl CollationRegistry {
    /// Visit each name once in hash traversal order, including unresolved families.
    pub fn family_names(&self) -> impl Iterator<Item = &[u8]> {
        self.families.iter().map(|family| family.key.as_ref())
    }

    fn slot(encoding: Encoding) -> usize {
        encoding as usize - 1
    }

    fn resolved_slot(
        slots: &[CollationSlot; 3],
        encoding: Encoding,
    ) -> Option<ResolvedCollation<'_>> {
        let slot = &slots[Self::slot(encoding)];
        let slot = slot.alias.map_or(slot, |target| &slots[Self::slot(target)]);
        slot.sequence.as_ref()?.resolved()
    }

    /// Inspect a callable slot, including existing aliases, without resolving a comparator.
    pub fn resolved_coll_seq(
        &self,
        name: &[u8],
        encoding: Encoding,
    ) -> Option<ResolvedCollation<'_>> {
        let family = self.families.find_entry(name)?;
        Some(ResolvedCollation {
            name: &family.key,
            ..Self::resolved_slot(family.data(), encoding)?
        })
    }

    fn ensure_family(&mut self, name: &[u8]) -> DbResult<()> {
        if self.families.find(name).is_none() {
            let mut stored_name = Vec::new();
            stored_name.try_reserve_exact(name.len())?;
            stored_name.extend_from_slice(name);
            self.families
                .insert(stored_name.into_boxed_slice(), Some(Default::default()))
                .map_err(|(error, _)| error)?;
        }
        Ok(())
    }

    pub fn find_coll_seq(
        &mut self,
        encoding: Encoding,
        name: &[u8],
        mode: CollationLookupMode,
    ) -> DbResult<CollationLookup<'_>> {
        if mode == CollationLookupMode::Create {
            self.ensure_family(name)?;
        }
        let Some(family) = self.families.find_entry(name) else {
            return Ok(CollationLookup::Absent);
        };
        Ok(match Self::resolved_slot(family.data(), encoding) {
            Some(sequence) => CollationLookup::Callable(ResolvedCollation {
                name: &family.key,
                ..sequence
            }),
            None => CollationLookup::Unresolved {
                name: &family.key,
                encoding,
            },
        })
    }

    pub fn locate_coll_seq(
        &mut self,
        encoding: Encoding,
        name: &[u8],
        schema_load: SchemaLoadState,
        needed: impl FnOnce(&mut Self, Encoding, &[u8]) -> DbResult<()>,
    ) -> DbResult<CollationLookup<'_>> {
        if schema_load == SchemaLoadState::Idle {
            self.get_coll_seq(name, encoding, needed)
                .map(CollationLookup::Callable)
        } else {
            self.find_coll_seq(encoding, name, CollationLookupMode::Create)
        }
    }

    pub fn register(&mut self, sequence: CollSeq) -> DbResult<()> {
        self.register_with(sequence, Self::ensure_family)
    }

    fn register_with(
        &mut self,
        mut sequence: CollSeq,
        ensure_family: impl FnOnce(&mut Self, &[u8]) -> DbResult<()>,
    ) -> DbResult<()> {
        ensure_family(self, &sequence.name)?;
        let slots = self
            .families
            .find_mut(&sequence.name)
            .expect("registered collation family");
        for slot in &mut *slots {
            if slot.alias == Some(sequence.encoding) {
                slot.alias = None;
            }
        }
        let slot_index = Self::slot(sequence.encoding);
        let destructor = sequence
            .destructor
            .take()
            .map(|callback| FuncDestructor(Some(callback)));
        slots[slot_index].disarm_unresolved_destructor();
        slots[slot_index] = CollationSlot {
            sequence: Some(sequence),
            alias: None,
            destructor,
        };
        Ok(())
    }

    /// Resolve an undefined comparator, including the encoding that it actually accepts.
    pub fn get_coll_seq(
        &mut self,
        name: &[u8],
        encoding: Encoding,
        needed: impl FnOnce(&mut Self, Encoding, &[u8]) -> DbResult<()>,
    ) -> DbResult<ResolvedCollation<'_>> {
        if self.resolved_coll_seq(name, encoding).is_some() {
            return Ok(self.resolved_coll_seq(name, encoding).expect("defined comparator"));
        }
        needed(self, encoding, name)?;
        let missing = || Self::missing_collation(name);
        let slots = self.families.find_mut(name).ok_or_else(missing)?;
        if Self::resolved_slot(slots, encoding).is_none() {
            let alternate = [Encoding::Utf16Be, Encoding::Utf16Le, Encoding::Utf8]
                .into_iter()
                .find_map(|candidate| Self::resolved_slot(slots, candidate).map(|seq| seq.encoding))
                .ok_or_else(missing)?;
            let slot = &mut slots[Self::slot(encoding)];
            slot.disarm_unresolved_destructor();
            *slot = CollationSlot {
                alias: Some(alternate),
                ..CollationSlot::default()
            };
        }
        self.resolved_coll_seq(name, encoding).ok_or_else(missing)
    }

    fn missing_collation(name: &[u8]) -> DbError {
        const PREFIX: &[u8] = b"no such collation sequence: ";
        let mut message = Vec::new();
        if let Err(error) = message.try_reserve_exact(PREFIX.len().saturating_add(name.len())) {
            return error.into();
        }
        message.extend_from_slice(PREFIX);
        message.extend_from_slice(name);
        DbError::from_bytes(ResultCode::ERROR_MISSING_COLLSEQ, message)
    }

    pub fn check_coll_seq(
        &mut self,
        requested: Option<(&[u8], Encoding)>,
        needed: impl FnOnce(&mut Self, Encoding, &[u8]) -> DbResult<()>,
    ) -> DbResult<Option<ResolvedCollation<'_>>> {
        requested
            .map(|(name, encoding)| self.get_coll_seq(name, encoding, needed))
            .transpose()
    }
}

macro_rules! flags {
    ($name:ident: $int:ty { $($flag:ident = $value:expr),+ $(,)? }) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
        #[repr(transparent)]
        pub struct $name(pub $int);

        impl $name {
            $(pub const $flag: Self = Self($value);)+

            pub const fn contains(self, mask: Self) -> bool {
                self.0 & mask.0 == mask.0
            }

            pub const fn intersects(self, mask: Self) -> bool {
                self.0 & mask.0 != 0
            }

            pub const fn union(self, mask: Self) -> Self {
                Self(self.0 | mask.0)
            }

            pub fn insert(&mut self, mask: Self) {
                self.0 |= mask.0;
            }

            pub fn remove(&mut self, mask: Self) {
                self.0 &= !mask.0;
            }
        }
    };
}

flags!(ColumnFlags: u16 {
    PRIMARY_KEY = 0x0001, HIDDEN = 0x0002, HAS_TYPE = 0x0004, UNIQUE = 0x0008,
    SORTER_REF = 0x0010, VIRTUAL = 0x0020, STORED = 0x0040, NOT_AVAILABLE = 0x0080,
    BUSY = 0x0100, HAS_COLLATION = 0x0200, NO_EXPAND = 0x0400, GENERATED = 0x0060,
    NO_INSERT = 0x0062,
});

flags!(TableFlags: u32 {
    READONLY = 0x0000_0001, HAS_HIDDEN = 0x0000_0002, HAS_PRIMARY_KEY = 0x0000_0004,
    AUTOINCREMENT = 0x0000_0008, HAS_STAT1 = 0x0000_0010, HAS_VIRTUAL = 0x0000_0020,
    HAS_STORED = 0x0000_0040, HAS_GENERATED = 0x0000_0060, WITHOUT_ROWID = 0x0000_0080,
    MAYBE_REANALYZE = 0x0000_0100, NO_VISIBLE_ROWID = 0x0000_0200,
    OUT_OF_ORDER_HIDDEN = 0x0000_0400, HAS_NOT_NULL = 0x0000_0800, SHADOW = 0x0000_1000,
    HAS_STAT4 = 0x0000_2000, EPHEMERAL = 0x0000_4000, EPONYMOUS = 0x0000_8000,
    STRICT = 0x0001_0000, IMPOSTER = 0x0002_0000,
});

flags!(SchemaFlags: u16 {
    LOADED = 0x0001, UNRESET_VIEWS = 0x0002, RESET_WANTED = 0x0008,
});

flags!(DbFlags: u32 {
    SCHEMA_CHANGE = 0x0001, PREFER_BUILTIN = 0x0002, VACUUM = 0x0004,
    VACUUM_INTO = 0x0008, SCHEMA_KNOWN_OK = 0x0010, INTERNAL_FUNC = 0x0020,
    ENCODING_FIXED = 0x0040,
});

flags!(ConnectionFlags: u64 {
    WRITE_SCHEMA = 1 << 0, LEGACY_FILE_FORMAT = 1 << 1, FULL_COLUMN_NAMES = 1 << 2,
    FULL_FSYNC = 1 << 3, CHECKPOINT_FULL_FSYNC = 1 << 4, CACHE_SPILL = 1 << 5,
    SHORT_COLUMN_NAMES = 1 << 6, TRUSTED_SCHEMA = 1 << 7, NULL_CALLBACK = 1 << 8,
    IGNORE_CHECKS = 1 << 9, STMT_SCAN_STATUS = 1 << 10, NO_CHECKPOINT_ON_CLOSE = 1 << 11,
    REVERSE_ORDER = 1 << 12, RECURSIVE_TRIGGERS = 1 << 13, FOREIGN_KEYS = 1 << 14,
    AUTO_INDEX = 1 << 15, LOAD_EXTENSION = 1 << 16, LOAD_EXTENSION_FUNC = 1 << 17,
    ENABLE_TRIGGER = 1 << 18, DEFER_FOREIGN_KEYS = 1 << 19, QUERY_ONLY = 1 << 20,
    CELL_SIZE_CHECK = 1 << 21, FTS3_TOKENIZER = 1 << 22, ENABLE_QPSG = 1 << 23,
    TRIGGER_EQP = 1 << 24, RESET_DATABASE = 1 << 25, LEGACY_ALTER = 1 << 26,
    NO_SCHEMA_ERROR = 1 << 27, DEFENSIVE = 1 << 28, DQS_DDL = 1 << 29, DQS_DML = 1 << 30,
    ENABLE_VIEW = 1 << 31, COUNT_ROWS = 1 << 32, CORRUPT_READONLY = 1 << 33,
    READ_UNCOMMITTED = 1 << 34, FK_NO_ACTION = 1 << 35, ATTACH_CREATE = 1 << 36,
    ATTACH_WRITE = 1 << 37, COMMENTS = 1 << 38,
});

impl ConnectionFlags {
    pub const fn with_default_recursive_triggers(self) -> Self {
        self.with_recursive_triggers(SQLITE_DEFAULT_RECURSIVE_TRIGGERS)
    }

    pub const fn with_recursive_triggers(self, enabled: bool) -> Self {
        if enabled {
            self.union(Self::RECURSIVE_TRIGGERS)
        } else {
            Self(self.0 & !Self::RECURSIVE_TRIGGERS.0)
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Optimization {
    QueryFlattener = 1,
    WindowFunc,
    GroupByOrder,
    JoinMiss,
    DistinctOpt,
    CoverIdxScan,
    OrderByIdxJoin,
    Transitive,
    OmitNoopJoin,
    CountOfView,
    CursorHints,
    Stat4,
    PushDown,
    SimplifyJoin,
    SkipScan,
    PropagateConst,
    MinMaxOpt,
    SeekScan,
    OmitOrderBy,
    BloomFilter,
    DevTest,
    BalancedMerge,
    ReleaseReg,
    FlattnUnionAll,
    IndexedExpr,
    Coroutines,
    NullUnusedCols,
    OnePass,
    OrderBySubq,
    StarQuery,
    ExistsToJoin,
    UnionLimit,
    HavingToWhere,
    OmitStmtJrnl,
}

impl Optimization {
    pub const fn mask(self) -> u64 {
        1 << (self as u8 - 1)
    }

    pub const fn disabled(self, disabled_mask: u64) -> bool {
        disabled_mask & self.mask() != 0
    }

    pub const fn enabled(self, disabled_mask: u64) -> bool {
        !self.disabled(disabled_mask)
    }

    pub const fn both_enabled(self, other: Self, disabled_mask: u64) -> bool {
        disabled_mask & (self.mask() | other.mask()) == 0
    }
}

flags!(ExprFlags: u32 {
    OUTER_ON = 0x0000_0001, INNER_ON = 0x0000_0002, DISTINCT = 0x0000_0004,
    HAS_FUNC = 0x0000_0008, AGG = 0x0000_0010, FIXED_COL = 0x0000_0020,
    VAR_SELECT = 0x0000_0040, DBL_QUOTED = 0x0000_0080, INFIX_FUNC = 0x0000_0100,
    COLLATE = 0x0000_0200, COMMUTED = 0x0000_0400, INT_VALUE = 0x0000_0800,
    X_IS_SELECT = 0x0000_1000, SKIP = 0x0000_2000, REDUCED = 0x0000_4000, WIN = 0x0000_8000,
    TOKEN_ONLY = 0x0001_0000, FULL_SIZE = 0x0002_0000, IF_NULL_ROW = 0x0004_0000,
    UNLIKELY = 0x0008_0000, CONST_FUNC = 0x0010_0000, CAN_BE_NULL = 0x0020_0000,
    SUBQUERY = 0x0040_0000, LEAF = 0x0080_0000, WIN_FUNC = 0x0100_0000, SUBROUTINE = 0x0200_0000,
    QUOTED = 0x0400_0000, STATIC = 0x0800_0000, IS_TRUE = 0x1000_0000, IS_FALSE = 0x2000_0000,
    FROM_DDL = 0x4000_0000, SUBTYPE_ARG = 0x8000_0000,
    PROPAGATE = Self::COLLATE.0 | Self::SUBQUERY.0 | Self::HAS_FUNC.0,
});

flags!(NameFlags: u32 {
    ALLOW_AGG = 0x0000_0001, PART_IDX = 0x0000_0002, IS_CHECK = 0x0000_0004, GEN_COL = 0x0000_0008,
    HAS_AGG = ExprFlags::AGG.0, IDX_EXPR = 0x0000_0020, SELF_REF = 0x0000_002e,
    SUBQUERY = 0x0000_0040, U_ELIST = 0x0000_0080, U_AGG_INFO = 0x0000_0100,
    U_UPSERT = 0x0000_0200, U_BASE_REG = 0x0000_0400, MIN_MAX_AGG = SQLITE_FUNC_MINMAX,
    ALLOW_WIN = 0x0000_4000, HAS_WIN = ExprFlags::WIN.0, IS_DDL = 0x0001_0000,
    IN_AGG_FUNC = 0x0002_0000, FROM_DDL = 0x0004_0000, NO_SELECT = 0x0008_0000,
    WHERE = 0x0010_0000, ORDER_AGG = SQLITE_FUNC_ANYORDER,
});

flags!(SelectFlags: u32 {
    DISTINCT = 0x0000_0001, ALL = 0x0000_0002, RESOLVED = 0x0000_0004, AGGREGATE = 0x0000_0008,
    HAS_AGG = NameFlags::HAS_AGG.0, CLONED_RHS_IN = 0x0000_0020, EXPANDED = 0x0000_0040,
    HAS_TYPE_INFO = 0x0000_0080, COMPOUND = 0x0000_0100, VALUES = 0x0000_0200,
    MULTI_VALUE = 0x0000_0400, NESTED_FROM = 0x0000_0800, MIN_MAX_AGG = NameFlags::MIN_MAX_AGG.0,
    RECURSIVE = 0x0000_2000, FIXED_LIMIT = 0x0000_4000, CONVERTED = 0x0001_0000,
    INCLUDE_HIDDEN = 0x0002_0000, COMPLEX_RESULT = 0x0004_0000, WHERE_BEGIN = 0x0008_0000,
    WIN_REWRITE = 0x0010_0000, VIEW = 0x0020_0000, UPDATE_FROM_SRC_CHECK = 0x0080_0000,
    PUSH_DOWN = 0x0100_0000, MULTI_PART = 0x0200_0000, COPY_CTE = 0x0400_0000,
    ORDER_BY_REQUIRED = NameFlags::ORDER_AGG.0, UPDATE_FROM = 0x1000_0000,
    CORRELATED = 0x2000_0000, ON_TO_WHERE = 0x4000_0000,
});

flags!(WhereFlags: u16 {
    ORDER_BY_NORMAL = 0x0000, ORDER_BY_MIN = 0x0001, ORDER_BY_MAX = 0x0002,
    ONEPASS_DESIRED = 0x0004, ONEPASS_MULTIROW = 0x0008, DUPLICATES_OK = 0x0010,
    OR_SUBCLAUSE = 0x0020, GROUP_BY = 0x0040, DISTINCT_BY = 0x0080,
    WANT_DISTINCT = 0x0100, SORT_BY_GROUP = 0x0200, AGG_DISTINCT = 0x0400,
    ORDER_BY_LIMIT = 0x0800, RIGHT_JOIN = 0x1000, KEEP_ALL_JOINS = 0x2000, USE_LIMIT = 0x4000,
});

flags!(JoinType: u8 {
    INNER = 0x01, CROSS = 0x02, NATURAL = 0x04, LEFT = 0x08, RIGHT = 0x10,
    OUTER = 0x20, LEFT_OF_RIGHT_JOIN = 0x40, ERROR = 0x80,
});

flags!(SortFlags: u8 { DESC = 0x01, BIG_NULL = 0x02 });

pub const OPFLAG_NCHANGE: u8 = 0x01;
pub const OPFLAG_NOCHNG: u8 = 0x01;
pub const OPFLAG_EPHEM: u8 = 0x01;
pub const OPFLAG_LASTROWID: u8 = 0x20;
pub const OPFLAG_ISUPDATE: u8 = 0x04;
pub const OPFLAG_APPEND: u8 = 0x08;
pub const OPFLAG_USESEEKRESULT: u8 = 0x10;
pub const OPFLAG_ISNOOP: u8 = 0x40;
pub const OPFLAG_LENGTHARG: u8 = SQLITE_FUNC_LENGTH as u8;
pub const OPFLAG_TYPEOFARG: u8 = SQLITE_FUNC_TYPEOF as u8;
pub const OPFLAG_BYTELENARG: u8 = SQLITE_FUNC_BYTELEN as u8;
pub const OPFLAG_BULKCSR: u8 = 0x01;
pub const OPFLAG_SEEKEQ: u8 = 0x02;
pub const OPFLAG_FORDELETE: u8 = 0x08;
pub const OPFLAG_P2ISREG: u8 = 0x10;
pub const OPFLAG_PERMUTE: u8 = 0x01;
pub const OPFLAG_SAVEPOSITION: u8 = 0x02;
pub const OPFLAG_AUXDELETE: u8 = 0x04;
pub const OPFLAG_NOCHNG_MAGIC: u8 = 0x6d;
pub const OPFLAG_PREFORMAT: u8 = 0x80;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum ColumnType {
    #[default]
    Custom = 0,
    Any = 1,
    Blob = 2,
    Int = 3,
    Integer = 4,
    Real = 5,
    Text = 6,
}

impl ColumnType {
    const fn standard_index(self) -> Option<usize> {
        (self as usize).checked_sub(1)
    }

    pub const fn standard_name(self) -> Option<&'static [u8]> {
        match self.standard_index() {
            Some(index) => Some(global::SQLITE3_STD_TYPE[index]),
            None => None,
        }
    }

    pub const fn standard_affinity(self) -> Option<Affinity> {
        match self.standard_index() {
            Some(index) => Some(global::SQLITE3_STD_TYPE_AFFINITY[index]),
            None => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct Column {
    pub name: Box<[u8]>,
    pub declared_type: Option<Box<[u8]>>,
    pub standard_type: ColumnType,
    pub collation: Option<Box<[u8]>>,
    pub affinity: Affinity,
    pub not_null: ConflictAction,
    pub size_estimate: u8,
    pub name_hash: u8,
    pub default_index: Option<std::num::NonZeroU16>,
    pub flags: ColumnFlags,
}

impl Column {
    pub const fn is_hidden(&self) -> bool {
        self.flags.intersects(ColumnFlags::HIDDEN)
    }

    pub const fn is_ordinary_hidden(&self) -> bool {
        false
    }
}

#[derive(Debug)]
pub enum TableKind {
    Ordinary {
        add_column_offset: usize,
        foreign_keys: Vec<FKey>,
        defaults: ExprList,
    },
    Virtual {
        arguments: Vec<Box<[u8]>>,
    },
    View {
        select: Box<Select>,
    },
}

#[derive(Debug)]
pub struct Table {
    pub name: Box<[u8]>,
    pub columns: Vec<Column>,
    pub indexes: Vec<IndexId>,
    pub affinities: Vec<Affinity>,
    pub checks_or_view_column_names: ExprList,
    pub root: SchemaRoot,
    pub flags: TableFlags,
    pub integer_primary_key_column: Option<u16>,
    pub non_virtual_columns: u16,
    pub row_estimate: LogEst,
    pub row_size_estimate: LogEst,
    pub key_conflict: ConflictAction,
    pub kind: TableKind,
    pub triggers: Vec<TriggerId>,
    pub schema: SchemaId,
    pub column_hashes: [u8; 16],
}

impl Table {
    pub const fn is_view(&self) -> bool {
        matches!(self.kind, TableKind::View { .. })
    }

    pub const fn is_ordinary(&self) -> bool {
        matches!(self.kind, TableKind::Ordinary { .. })
    }

    pub const fn is_virtual(&self) -> bool {
        matches!(self.kind, TableKind::Virtual { .. })
    }

    pub const fn has_rowid(&self) -> bool {
        !self.flags.intersects(TableFlags::WITHOUT_ROWID)
    }

    pub const fn visible_rowid(&self) -> bool {
        !self.flags.intersects(TableFlags::NO_VISIBLE_ROWID)
    }
}

pub const VIEW_CAN_HAVE_ROWID: bool = false;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SchemaRoot {
    Unassigned,
    Page(u32),
    CreateInstruction(Pc),
}

#[derive(Debug)]
pub struct ForeignKeyColumn {
    pub child_index: u16,
    pub parent_name: Option<Box<[u8]>>,
}

#[derive(Debug)]
pub struct FKey {
    pub child: TableId,
    pub parent_name: Box<[u8]>,
    pub columns: Vec<ForeignKeyColumn>,
    pub deferred: bool,
    pub on_delete: ConflictAction,
    pub on_update: ConflictAction,
    pub action_triggers: [Option<TriggerId>; 2],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum FkRequirement {
    None = 0,
    Check = 1,
    CheckAfterRemovingOldRow = 2,
}

impl FkRequirement {
    pub const fn for_child_update(is_self_reference: bool) -> Self {
        if is_self_reference {
            Self::CheckAfterRemovingOldRow
        } else {
            Self::Check
        }
    }

    pub const fn for_parent_update(
        is_self_reference: bool,
        action: ConflictAction,
        force_no_action: bool,
    ) -> Self {
        Self::for_child_update(
            is_self_reference || (!force_no_action && !matches!(action, ConflictAction::None)),
        )
    }
}

pub trait ForeignKeyHost {
    fn fk_required(
        &self,
        table: TableId,
        updated_columns: Option<&[Option<usize>]>,
        changes_rowid: bool,
    ) -> FkRequirement;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum IndexKind {
    Application = 0,
    Unique = 1,
    PrimaryKey = 2,
    IntegerPrimaryKey = 3,
}

pub const XN_ROWID: i16 = -1;
pub const XN_EXPR: i16 = -2;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndexedColumn {
    Column(u16),
    Rowid,
    Expression,
}

#[derive(Debug)]
pub struct Index {
    pub name: Box<[u8]>,
    pub columns: Vec<IndexedColumn>,
    pub row_estimates: Vec<LogEst>,
    pub table: TableId,
    pub affinities: Vec<Affinity>,
    pub schema: SchemaId,
    pub sort_orders: Vec<SortFlags>,
    pub collations: Vec<KeyCollation>,
    pub predicate: Option<Expr>,
    pub expressions: ExprList,
    pub root: SchemaRoot,
    pub row_size_estimate: LogEst,
    pub key_columns: u16,
    pub on_error: ConflictAction,
    pub kind: IndexKind,
    pub unordered: bool,
    pub unique_not_null: bool,
    pub resized: bool,
    pub covering: bool,
    pub no_skip_scan: bool,
    pub has_stat1: bool,
    pub no_query: bool,
    pub ascending_key_bug: bool,
    pub has_virtual_column: bool,
    pub has_expression: bool,
    pub not_indexed_columns: Bitmask,
}

impl Index {
    pub const fn is_primary_key(&self) -> bool {
        matches!(self.kind, IndexKind::PrimaryKey)
    }

    pub const fn is_unique(&self) -> bool {
        !matches!(self.on_error, ConflictAction::None)
    }

    /// Validate named comparator availability while building the key descriptor.
    /// `installed` describes this exact index in the owning schema.
    pub fn build_key_info(
        &mut self,
        installed: bool,
        encoding: Encoding,
        registry: &mut CollationRegistry,
        mut needed: impl FnMut(&mut CollationRegistry, Encoding, &[u8]) -> DbResult<()>,
    ) -> DbResult<KeyInfo> {
        let count = self.columns.len();
        if self.collations.len() != count || self.sort_orders.len() != count {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "incomplete index key descriptor",
            ));
        }
        let mut fields = Vec::new();
        fields.try_reserve_exact(count)?;
        for (collation, &sort) in self.collations.iter().zip(&self.sort_orders) {
            fields.push(KeyField {
                collation: collation.try_copy()?,
                sort,
            });
        }
        let mut missing = None;
        for field in &fields {
            match field.collation.resolve(registry, encoding, &mut needed) {
                Ok(_) => {}
                Err(error) if error.code == ResultCode::ERROR_MISSING_COLLSEQ => {
                    missing = Some(error);
                }
                Err(error) => return Err(error),
            }
        }
        if let Some(mut error) = missing {
            if installed && !self.no_query {
                self.no_query = true;
                error.code = ResultCode::ERROR_RETRY;
            }
            return Err(error);
        }
        let key_fields = if self.unique_not_null {
            self.key_columns
        } else {
            u16::try_from(count)
                .map_err(|_| DbError::new(ResultCode::INTERNAL, "too many index key fields"))?
        };
        Ok(KeyInfo::Index {
            encoding,
            key_fields,
            fields,
        })
    }
}

#[derive(Debug)]
pub struct IndexSample {
    pub record: Vec<u8>,
    pub equal: Vec<RowCount>,
    pub less_than: Vec<RowCount>,
    pub distinct_less_than: Vec<RowCount>,
}

#[derive(Debug, Default)]
pub struct Schema {
    pub cookie: i32,
    pub generation: u32,
    pub tables: Hash<TableId>,
    pub indexes: Hash<IndexId>,
    pub triggers: Hash<TriggerId>,
    pub foreign_keys: Hash<Vec<ForeignKeyId>>,
    pub sequence_table: Option<TableId>,
    pub file_format: u8,
    pub encoding: Option<Encoding>,
    pub flags: SchemaFlags,
    pub cache_size: i32,
}

#[derive(Debug)]
pub struct Db {
    pub schema_name: Box<[u8]>,
    pub btree: Option<BtreeId>,
    pub safety_level: u8,
    pub explicit_synchronous: bool,
    pub schema: SchemaId,
}

pub const SQLITE_TOKEN_QUOTED: u8 = 0x01;
pub const SQLITE_TOKEN_KEYWORD: u8 = 0x02;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token<'sql> {
    pub bytes: &'sql [u8],
    pub offset: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExprOp {
    Token(u8),
    Column,
    Register,
    Raise(RaiseAction),
}

#[derive(Debug, Default)]
pub enum ExprLiteral {
    #[default]
    None,
    Token(Box<[u8]>),
    Integer(u32),
}

#[derive(Debug, Default)]
pub enum ExprArguments {
    #[default]
    None,
    List(ExprList),
    Select(Box<Select>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExprOrigin {
    Offset(usize),
    Join(CursorId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OnClauseKind {
    Inner,
    Outer,
}

#[derive(Debug, Default)]
pub enum ExprDetail {
    #[default]
    None,
    Table(Option<TableId>),
    Window(Box<Window>),
    RegisterCount(u32),
    Subroutine {
        entry: Pc,
        ret: Register,
    },
}

/// An opaque, process-local key for one tracked expression occurrence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExprOccurrenceId(u64);

/// An owned or borrowed expression with an explicit occurrence identity.
///
/// Retain this handle when revisiting a node; a bare `Expr` does not store an ID.
#[derive(Debug)]
pub struct ExprOccurrence<E> {
    expr: E,
    id: ExprOccurrenceId,
}

impl<E: Borrow<Expr>> ExprOccurrence<E> {
    /// Track a new occurrence. Use `as_borrowed` to reborrow an existing one.
    pub fn new(expr: E) -> Self {
        static NEXT_ID: AtomicU64 = AtomicU64::new(1);
        let id = NEXT_ID
            .try_update(AtomicOrdering::Relaxed, AtomicOrdering::Relaxed, |id| {
                id.checked_add(1)
            })
            .expect("expression occurrence identity space exhausted");
        Self {
            expr,
            id: ExprOccurrenceId(id),
        }
    }

    pub const fn occurrence_id(&self) -> ExprOccurrenceId {
        self.id
    }

    pub fn expr(&self) -> &Expr {
        self.expr.borrow()
    }

    pub fn as_borrowed(&self) -> ExprOccurrence<&Expr> {
        ExprOccurrence {
            expr: self.expr(),
            id: self.id,
        }
    }
}

#[derive(Debug)]
pub struct Expr {
    pub op: ExprOp,
    pub affinity: Affinity,
    pub op2: u8,
    pub flags: ExprFlags,
    pub literal: ExprLiteral,
    pub left: Option<Box<Expr>>,
    pub right: Option<Box<Expr>>,
    pub arguments: ExprArguments,
    pub height: i32,
    pub table_or_register: i32,
    pub column_or_variable: VariableNumber,
    pub aggregate_index: i16,
    pub origin: ExprOrigin,
    pub aggregate: Option<AggInfoId>,
    /// Retained expression ID for an analyzed `TK_IF_NULL_ROW` node.
    /// Its slot is reusable only while it still names this expression in the same aggregate.
    /// Copies of the node must leave this unset.
    pub aggregate_column_source: Option<ExprId>,
    pub detail: ExprDetail,
}

impl Expr {
    pub fn new(op: ExprOp, origin: ExprOrigin) -> Self {
        Self {
            op,
            affinity: Affinity::None,
            op2: 0,
            flags: ExprFlags::default(),
            literal: ExprLiteral::None,
            left: None,
            right: None,
            arguments: ExprArguments::None,
            height: 1,
            table_or_register: 0,
            column_or_variable: 0,
            aggregate_index: 0,
            origin,
            aggregate: None,
            aggregate_column_source: None,
            detail: ExprDetail::None,
        }
    }

    pub const fn raise_action(&self) -> Option<RaiseAction> {
        match self.op {
            ExprOp::Raise(action) => Some(action),
            _ => None,
        }
    }

    pub const fn always_true(&self) -> bool {
        self.flags.intersects(ExprFlags::IS_TRUE) && !self.flags.intersects(ExprFlags::OUTER_ON)
    }

    pub const fn always_false(&self) -> bool {
        self.flags.intersects(ExprFlags::IS_FALSE) && !self.flags.intersects(ExprFlags::OUTER_ON)
    }

    pub const fn is_full_size(&self) -> bool {
        !self
            .flags
            .intersects(ExprFlags::REDUCED.union(ExprFlags::TOKEN_ONLY))
    }

    /// Mark one node; the SELECT rewriter propagates this to its expression children.
    pub fn mark_on_origin(&mut self, join_cursor: CursorId, kind: OnClauseKind) {
        debug_assert!(self.is_full_size());
        self.origin = ExprOrigin::Join(join_cursor);
        self.flags.insert(match kind {
            OnClauseKind::Inner => ExprFlags::INNER_ON,
            OnClauseKind::Outer => ExprFlags::OUTER_ON,
        });
    }

    /// Record a newly materialized RHS. Reuse on a different cursor leaves this state intact.
    pub fn set_in_rhs_materialization(
        &mut self,
        cursor: CursorId,
        subroutine: Option<(Pc, Register)>,
    ) -> DbResult<()> {
        self.table_or_register = i32::try_from(cursor.0)
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "IN RHS cursor out of range"))?;
        if let Some((entry, ret)) = subroutine {
            self.detail = ExprDetail::Subroutine { entry, ret };
            self.flags.insert(ExprFlags::SUBROUTINE);
        } else {
            self.flags.remove(ExprFlags::SUBROUTINE);
            self.detail = ExprDetail::None;
        }
        Ok(())
    }

    pub fn in_rhs_subroutine(&self) -> Option<(CursorId, Pc, Register)> {
        match self.detail {
            ExprDetail::Subroutine { entry, ret } if self.flags.contains(ExprFlags::SUBROUTINE) => {
                Some((
                    CursorId(self.table_or_register.try_into().ok()?),
                    entry,
                    ret,
                ))
            }
            _ => None,
        }
    }

    pub fn is_virtual_column(&self, table: impl FnOnce(TableId) -> bool) -> bool {
        if let (ExprOp::Column, ExprDetail::Table(Some(id))) = (&self.op, &self.detail) {
            table(*id)
        } else {
            false
        }
    }

    pub fn is_window_function(&self) -> bool {
        matches!(&self.detail, ExprDetail::Window(window) if window.frame != WindowFrame::Filter)
    }
}

pub const EXPRDUP_REDUCE: u8 = 0x01;
pub const EP_NO_REDUCE: u8 = 0x01;
pub const EP_IMMUTABLE: u8 = 0x02;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum ExprNameKind {
    #[default]
    Name = 0,
    Span = 1,
    Table = 2,
    Rowid = 3,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExprNameMatch {
    Column,
    ImplicitRowid,
}

#[derive(Debug, Default)]
pub struct ExprList(pub Vec<ExprListItem>);

#[derive(Debug)]
pub struct ExprListItem {
    pub expr: Expr,
    pub name: Option<Box<[u8]>>,
    pub name_kind: ExprNameKind,
    pub sort_flags: SortFlags,
    pub done: bool,
    pub reusable: bool,
    pub sorter_ref: bool,
    pub explicit_nulls_order: bool,
    pub used: bool,
    pub using_term: bool,
    pub star_name: bool,
    pub no_expand: bool,
    pub reference: ExprListRef,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExprListRef {
    OrderBy { result_column: u16, alias: u16 },
    CachedConstant(Register),
}

#[derive(Debug, Default)]
pub struct IdList(pub Vec<IdListItem>);

#[derive(Debug)]
pub struct IdListItem {
    pub name: Box<[u8]>,
}

#[derive(Debug)]
pub struct Subquery {
    pub select: Box<Select>,
    pub materialize_entry: Option<Pc>,
    pub return_register: Option<Register>,
    pub result_register: Option<Register>,
}

#[derive(Debug, Default)]
pub enum OnOrUsing {
    #[default]
    None,
    On(Box<Expr>),
    Using(IdList),
}

#[derive(Debug, Default)]
pub enum SourceBinding {
    #[default]
    Unqualified,
    Database(Box<[u8]>),
    FixedSchema(SchemaId),
    Subquery(Subquery),
}

#[derive(Debug, Default)]
pub enum SourceArguments {
    #[default]
    None,
    IndexedBy {
        name: Box<[u8]>,
        index: Option<IndexId>,
    },
    TableFunction(ExprList),
    ValuesRowCount(u32),
}

#[derive(Debug, Default)]
pub struct SrcItem {
    pub name: Option<Box<[u8]>>,
    pub alias: Option<Box<[u8]>>,
    pub table: Option<TableId>,
    pub join: JoinType,
    pub not_indexed: bool,
    pub correlated: bool,
    pub materialized: bool,
    pub via_coroutine: bool,
    pub recursive: bool,
    pub from_ddl: bool,
    pub not_cte: bool,
    pub was_on: bool,
    pub synthesized_using: bool,
    pub had_schema: bool,
    pub from_exists: bool,
    pub cursor: Option<CursorId>,
    pub col_used: Bitmask,
    pub rowid_used: bool,
    pub arguments: SourceArguments,
    pub cte_use: Option<CteUseId>,
    pub on_or_using: OnOrUsing,
    pub binding: SourceBinding,
}

impl SrcItem {
    pub fn is_nested_from(&self) -> bool {
        matches!(&self.binding,
            SourceBinding::Subquery(subquery) if subquery.select.flags.contains(SelectFlags::NESTED_FROM))
    }

    pub fn record_use(&mut self, usage: SourceUse) -> DbResult<()> {
        if let SourceBinding::Subquery(subquery) = &mut self.binding {
            if subquery.select.flags.contains(SelectFlags::NESTED_FROM) {
                let results = &mut subquery.select.result.0;
                let out_of_range =
                    || DbError::new(ResultCode::INTERNAL, "nested FROM column out of range");
                match usage {
                    SourceUse::Column(index) => {
                        results
                            .get_mut(usize::from(index))
                            .ok_or_else(out_of_range)?
                            .used = true;
                    }
                    SourceUse::AllColumns(count) => {
                        for item in results
                            .get_mut(..usize::from(count))
                            .ok_or_else(out_of_range)?
                        {
                            item.used = true;
                        }
                    }
                    SourceUse::Rowid => {}
                }
            }
        }
        match usage {
            SourceUse::Column(index) => self.col_used |= 1 << u32::from(index).min(BMS - 1),
            SourceUse::AllColumns(count) => {
                self.col_used |= if u32::from(count) >= BMS {
                    ALLBITS
                } else {
                    (1 << count) - 1
                };
            }
            SourceUse::Rowid => self.rowid_used = true,
        }
        Ok(())
    }
}

#[derive(Debug, Default)]
pub struct SrcList(pub Vec<SrcItem>);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceUse {
    Column(u16),
    AllColumns(u16),
    Rowid,
}

impl SourceUse {
    pub const fn column(index: u16) -> Self {
        Self::Column(index)
    }

    pub const fn all_columns(count: u16) -> Self {
        Self::AllColumns(count)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompoundOp {
    Union,
    UnionAll,
    Intersect,
    Except,
}

#[derive(Debug, Default)]
pub struct Select {
    pub compound_op: Option<CompoundOp>,
    pub row_estimate: LogEst,
    pub flags: SelectFlags,
    pub limit_register: Option<Register>,
    pub offset_register: Option<Register>,
    pub id: Option<SelectId>,
    pub result: ExprList,
    pub source: SrcList,
    pub predicate: Option<Expr>,
    pub group_by: ExprList,
    pub having: Option<Expr>,
    pub order_by: ExprList,
    pub prior: Option<Box<Select>>,
    pub limit: Option<Expr>,
    pub with: Option<With>,
    pub window_exprs: Vec<ExprId>,
    pub window_defs: Vec<Window>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum SelectDestKind {
    Exists = 1,
    Discard,
    DistinctFifo,
    DistinctQueue,
    Queue,
    Fifo,
    Output,
    Memory,
    Set,
    EphemeralTable,
    Coroutine,
    Table,
    UpdateFrom,
}

#[derive(Debug)]
pub struct SelectDest {
    pub kind: SelectDestKind,
    pub parameter: i32,
    pub second_parameter: i32,
    pub first_register: Option<Register>,
    pub registers: u32,
    pub affinities: Vec<Affinity>,
    pub queue_order: ExprList,
}

impl SelectDest {
    pub const fn ignorable_distinct(&self) -> bool {
        self.kind as u8 <= SelectDestKind::DistinctQueue as u8
    }

    pub const fn ignorable_order_by(&self) -> bool {
        self.kind as u8 <= SelectDestKind::Fifo as u8
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum Materialization {
    Yes = 0,
    #[default]
    Any = 1,
    No = 2,
}

#[derive(Debug)]
pub struct Cte {
    pub name: Box<[u8]>,
    pub columns: ExprList,
    pub query: Box<Select>,
    pub circular_error: Option<Box<[u8]>>,
    pub usage: Option<CteUseId>,
    pub materialization: Materialization,
}

#[derive(Debug, Default)]
pub struct With {
    pub ctes: Vec<Cte>,
    pub outermost_view: bool,
}

#[derive(Debug, Default)]
pub struct CteUse {
    pub uses: u32,
    pub materialize_entry: Option<Pc>,
    pub return_register: Option<Register>,
    pub cursor: Option<CursorId>,
    pub row_estimate: LogEst,
    pub materialization: Materialization,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WindowFrame {
    None,
    Range,
    Groups,
    Rows,
    Filter,
}

#[derive(Debug)]
pub enum FrameBound {
    Unbounded,
    Current,
    Preceding(Box<Expr>),
    Following(Box<Expr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameExclude {
    Unspecified,
    NoOthers,
    Current,
    Ties,
    Group,
}

#[derive(Debug)]
pub struct Window {
    pub name: Option<Box<[u8]>>,
    pub base: Option<Box<[u8]>>,
    pub partition: ExprList,
    pub order_by: ExprList,
    pub frame: WindowFrame,
    pub start: FrameBound,
    pub end: FrameBound,
    pub implicit_frame: bool,
    pub exclude: FrameExclude,
    pub filter: Option<Box<Expr>>,
    pub function: Option<FunctionId>,
    pub owner: Option<ExprId>,
    pub cursor: Option<CursorId>,
    pub accumulator: Option<Register>,
    pub result: Option<Register>,
    pub app_cursor: Option<CursorId>,
    pub app_register: Option<Register>,
    pub partition_registers: Option<Register>,
    pub buffer_columns: u16,
    pub argument_column: u16,
    pub one_register: Option<Register>,
    pub start_rowid: Option<Register>,
    pub end_rowid: Option<Register>,
    pub defer_argument_evaluation: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NameContextId(usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameContextUse {
    None,
    ResultColumns(SelectId),
    Aggregate(AggInfoId),
    Upsert(UpsertId),
    BaseRegister(Register),
}

#[derive(Debug)]
pub struct NameContext {
    source: Option<SourceListId>,
    parent: Option<NameContextId>,
    pub context_use: NameContextUse,
    pub references: u32,
    pub errors: u32,
    pub flags: NameFlags,
    pub nested_selects: u32,
    pub window_select: Option<SelectId>,
}

impl NameContext {
    pub fn new(source: Option<SourceListId>, parent: Option<NameContextId>) -> Self {
        Self {
            source,
            parent,
            context_use: NameContextUse::None,
            references: 0,
            errors: 0,
            flags: NameFlags::default(),
            nested_selects: 0,
            window_select: None,
        }
    }

    pub const fn source(&self) -> Option<SourceListId> {
        self.source
    }

    pub const fn parent(&self) -> Option<NameContextId> {
        self.parent
    }
}

#[derive(Default)]
pub struct ResolverScopes<'a> {
    contexts: Vec<NameContext>,
    sources: Vec<&'a mut SrcList>,
}

impl<'a> ResolverScopes<'a> {
    pub fn add_sources(&mut self, sources: &'a mut SrcList) -> DbResult<SourceListId> {
        let id = u32::try_from(self.sources.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many name-resolution sources"))?;
        self.sources.try_reserve(1)?;
        self.sources.push(sources);
        Ok(SourceListId(id))
    }

    pub fn push(&mut self, context: NameContext) -> DbResult<NameContextId> {
        if context.parent.is_some_and(|id| id.0 >= self.contexts.len())
            || context
                .source
                .is_some_and(|id| id.0 as usize >= self.sources.len())
        {
            return Err(DbError::new(
                ResultCode::INTERNAL,
                "invalid name context links",
            ));
        }
        self.contexts.try_reserve(1)?;
        let id = NameContextId(self.contexts.len());
        self.contexts.push(context);
        Ok(id)
    }

    pub fn context(&self, id: NameContextId) -> &NameContext {
        &self.contexts[id.0]
    }

    pub fn context_mut(&mut self, id: NameContextId) -> &mut NameContext {
        &mut self.contexts[id.0]
    }

    pub fn sources(&self, id: SourceListId) -> &SrcList {
        self.sources[id.0 as usize]
    }

    pub fn sources_mut(&mut self, id: SourceListId) -> &mut SrcList {
        self.sources[id.0 as usize]
    }

    /// Write back a successful lookup, including correlations in intervening scopes.
    pub fn record_reference(
        &mut self,
        start: NameContextId,
        matched: NameContextId,
        usage: Option<(usize, SourceUse)>,
    ) -> DbResult<()> {
        let invalid = || DbError::new(ResultCode::INTERNAL, "reference is outside resolver scope");
        let mut current = start;
        loop {
            let context = self.contexts.get(current.0).ok_or_else(invalid)?;
            if current == matched {
                if let Some((source_index, usage)) = usage {
                    let source = context.source.ok_or_else(invalid)?;
                    self.sources_mut(source)
                        .0
                        .get_mut(source_index)
                        .ok_or_else(invalid)?
                        .record_use(usage)?;
                }
                break;
            }
            current = context.parent.ok_or_else(invalid)?;
        }
        let mut current = start;
        loop {
            let context = self.context_mut(current);
            context.references = context.references.saturating_add(1);
            if current == matched {
                return Ok(());
            }
            current = context.parent.expect("validated resolver scope chain");
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RenameTarget {
    Expression(ExprId),
    TableName(TableId),
    ColumnName { table: TableId, column: u16 },
    ForeignKeyParent(ForeignKeyId),
    ForeignKeyColumn { key: ForeignKeyId, column: u16 },
    Identifier { list: IdListId, item: u16 },
    IndexName(IndexId),
    TriggerName(TriggerId),
    SourceName { list: SourceListId, item: u16 },
    ExpressionListName { list: ExprListId, item: u16 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RenameToken<'sql> {
    pub target: RenameTarget,
    pub token: Token<'sql>,
}

#[derive(Debug, Default)]
pub struct RenameTokens<'sql>(Vec<RenameToken<'sql>>);

impl<'sql> RenameTokens<'sql> {
    pub fn map(&mut self, target: RenameTarget, token: Token<'sql>) -> DbResult<RenameTarget> {
        self.0.try_reserve(1)?;
        self.0.push(RenameToken { target, token });
        Ok(target)
    }

    pub fn lookup(&self, target: RenameTarget) -> Option<Token<'sql>> {
        self.0
            .iter()
            .rev()
            .find(|entry| entry.target == target)
            .map(|entry| entry.token)
    }

    pub fn remap(&mut self, from: RenameTarget, to: RenameTarget) {
        if let Some(entry) = self.0.iter_mut().rev().find(|entry| entry.target == from) {
            entry.target = to;
        }
    }

    pub fn unmap(&mut self, target: RenameTarget) -> Option<Token<'sql>> {
        let index = self.0.iter().rposition(|entry| entry.target == target)?;
        Some(self.0.remove(index).token)
    }
}

#[derive(Debug)]
pub struct AggInfoColumn {
    pub table: TableId,
    pub expr: ExprId,
    pub cursor: CursorId,
    pub column: i32,
    pub sorter_column: i32,
}

#[derive(Debug)]
pub struct AggInfoFunc {
    pub expr: ExprId,
    pub function: FunctionId,
    pub distinct_cursor: Option<CursorId>,
    pub distinct_open: Option<Pc>,
    pub order_by_cursor: Option<CursorId>,
    pub order_by_payload: bool,
    pub order_by_unique: bool,
    pub use_subtype: bool,
}

#[derive(Debug, Default)]
pub struct AggInfo {
    pub direct_mode: bool,
    pub use_sorting_index: bool,
    pub sorting_columns: u32,
    pub sorting_index: Option<CursorId>,
    pub sorting_pseudo_table: Option<CursorId>,
    pub first_register: Option<Register>,
    pub group_by: Option<SelectId>,
    pub columns: Vec<AggInfoColumn>,
    pub accumulator_columns: usize,
    pub functions: Vec<AggInfoFunc>,
    pub select: Option<SelectId>,
}

impl AggInfo {
    pub fn column_register(&self, index: usize) -> Option<Register> {
        if index >= self.columns.len() {
            return None;
        }
        self.first_register?
            .0
            .checked_add(u32::try_from(index).ok()?)
            .map(Register)
    }

    pub fn function_register(&self, index: usize) -> Option<Register> {
        if index >= self.functions.len() {
            return None;
        }
        self.first_register?
            .0
            .checked_add(u32::try_from(self.columns.len().checked_add(index)?).ok()?)
            .map(Register)
    }
}

#[derive(Debug)]
pub enum KeyInfo {
    Index {
        encoding: Encoding,
        key_fields: u16,
        fields: Vec<KeyField>,
    },
    PreUpdate {
        encoding: Encoding,
        key_fields: u16,
    },
}

#[derive(Debug)]
pub struct KeyField {
    pub collation: KeyCollation,
    pub sort: SortFlags,
}

#[derive(Debug, PartialEq, Eq)]
pub enum KeyCollation {
    IntrinsicBinary,
    Named(Box<[u8]>),
}

impl KeyCollation {
    /// `None` selects intrinsic byte ordering, never a registry entry.
    pub fn resolve<'a>(
        &self,
        registry: &'a mut CollationRegistry,
        encoding: Encoding,
        needed: impl FnOnce(&mut CollationRegistry, Encoding, &[u8]) -> DbResult<()>,
    ) -> DbResult<Option<ResolvedCollation<'a>>> {
        match self {
            Self::IntrinsicBinary => Ok(None),
            Self::Named(name) => registry.get_coll_seq(name, encoding, needed).map(Some),
        }
    }

    fn try_copy(&self) -> DbResult<Self> {
        match self {
            Self::IntrinsicBinary => Ok(Self::IntrinsicBinary),
            Self::Named(name) => {
                let mut copy = Vec::new();
                copy.try_reserve_exact(name.len())?;
                copy.extend_from_slice(name);
                Ok(Self::Named(copy.into_boxed_slice()))
            }
        }
    }
}

#[derive(Debug)]
pub enum RecordPrefix<'a> {
    Integer(i64),
    Text(&'a [u8]),
}

#[derive(Debug)]
pub struct UnpackedRecord<'a> {
    pub info: &'a KeyInfo,
    pub fields: &'a [Value],
    pub cached_prefix: Option<RecordPrefix<'a>>,
    pub default_order: Ordering,
    pub less: Ordering,
    pub greater: Ordering,
    pub error: Option<ResultCode>,
    pub equality_seen: bool,
}

#[derive(Debug)]
pub struct AutoincInfo {
    pub table: TableId,
    pub db: DbId,
    pub counter: Register,
}

#[derive(Debug)]
pub struct IndexedExpr {
    pub expr: Expr,
    pub table_cursor: CursorId,
    pub index_cursor: CursorId,
    pub index_column: i32,
    pub maybe_null_row: bool,
    pub affinity: Affinity,
}

#[derive(Debug)]
pub struct Upsert {
    pub target: Option<ExprList>,
    pub target_where: Option<Expr>,
    pub set: Option<ExprList>,
    pub predicate: Option<Expr>,
    pub duplicate: bool,
    pub index: Option<IndexId>,
    pub source: Option<SourceListId>,
    pub data_register: Option<Register>,
    pub data_cursor: Option<CursorId>,
    pub index_cursor: Option<CursorId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TriggerOp {
    Delete,
    Insert,
    Update,
}

flags!(TriggerTiming: u8 { BEFORE = 1, AFTER = 2 });

#[derive(Debug)]
pub struct Trigger {
    pub name: Box<[u8]>,
    pub table: Box<[u8]>,
    pub op: TriggerOp,
    pub timing: TriggerTiming,
    pub returning: bool,
    pub next_select_id: u32,
    pub when: Option<Expr>,
    pub columns: Option<IdList>,
    pub schema: SchemaId,
    pub table_schema: SchemaId,
    pub steps: Vec<TriggerStep>,
}

#[derive(Debug)]
pub enum TriggerStepKind {
    Select(Select),
    Insert {
        values: Select,
        columns: Option<IdList>,
        upsert: Vec<Upsert>,
    },
    Update {
        set: ExprList,
        predicate: Option<Expr>,
    },
    Delete {
        predicate: Option<Expr>,
    },
    Returning(ExprList),
}

#[derive(Debug)]
pub struct TriggerStep {
    pub kind: TriggerStepKind,
    pub target: Option<Box<[u8]>>,
    pub source: SrcList,
    pub conflict: ConflictAction,
    pub span: Box<[u8]>,
}

impl TriggerStep {
    pub const fn effective_conflict(&self, outer: ConflictAction) -> ConflictAction {
        match outer {
            ConflictAction::Default => self.conflict,
            explicit => explicit,
        }
    }
}

#[derive(Debug)]
pub struct TriggerPrg {
    pub trigger: TriggerId,
    pub program: SubProgramId,
    pub conflict: ConflictAction,
    pub column_masks: [u32; 2],
}

#[derive(Debug)]
pub struct Returning {
    pub expressions: ExprList,
    pub trigger: Trigger,
    pub cursor: Option<CursorId>,
    pub first_register: Option<Register>,
}

#[derive(Debug)]
pub struct TableLock {
    pub db: DbId,
    pub root_page: u32,
    pub write: bool,
    pub name: Box<[u8]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum ParseMode {
    #[default]
    Normal = 0,
    DeclareVtab = 1,
    Rename = 2,
    Unmap = 3,
}

impl ParseMode {
    pub const fn in_declare_vtab(self) -> bool {
        matches!(self, Self::DeclareVtab)
    }
    pub const fn in_rename_object(self) -> bool {
        matches!(self, Self::Rename | Self::Unmap)
    }
    pub const fn is_special(self) -> bool {
        !matches!(self, Self::Normal)
    }
}

pub struct ParseCleanup(Box<dyn FnOnce() + Send>);

impl ParseCleanup {
    pub fn new(cleanup: impl FnOnce() + Send + 'static) -> Self {
        Self(Box::new(cleanup))
    }

    pub fn run(self) {
        (self.0)();
    }
}

#[derive(Default)]
pub struct Parse<'sql> {
    pub error: Option<DbError>,
    pub errors: u32,
    pub query_loop_estimate: LogEst,
    pub nested: u8,
    pub prep_flags: u8,
    pub within_right_join_subroutine: u8,
    pub subroutine_signature: u8,
    pub trigger_op: Option<TriggerOp>,
    pub trigger_conflict: ConflictAction,
    pub disable_triggers: bool,
    pub may_abort: bool,
    pub multi_write: bool,
    pub disable_lookaside: u8,
    pub has_compound: bool,
    pub coding_returning: bool,
    pub has_exists: bool,
    pub column_names_set: bool,
    pub has_with: bool,
    pub ok_const_factor: bool,
    pub check_schema: bool,
    pub write_mask: DbMask,
    pub cookie_mask: DbMask,
    pub max_args: i32,
    pub next_select_id: u32,
    pub progress_steps: u32,
    pub cursors: u32,
    pub registers: u32,
    pub labels: Vec<Option<Pc>>,
    pub constants: ExprList,
    pub indexed_exprs: Vec<IndexedExpr>,
    pub partial_index_exprs: Vec<IndexedExpr>,
    pub trigger_programs: Vec<TriggerPrg>,
    pub temporary_registers: [Option<Register>; 8],
    pub temporary_range: Option<(Register, u32)>,
    pub old_column_mask: u32,
    pub new_column_mask: u32,
    pub returning: Option<Returning>,
    pub autoincrement: Vec<AutoincInfo>,
    pub table_locks: Vec<TableLock>,
    pub cleanup: Vec<ParseCleanup>,
    pub tail: ParseTail<'sql>,
}

#[derive(Default)]
pub struct ParseTail<'sql> {
    pub last_token: Option<Token<'sql>>,
    pub name_token: Option<Token<'sql>>,
    pub variables: VariableNumber,
    pub variable_bitmap: [u64; SQLITE_VNBMC],
    pub primary_key_order: SortFlags,
    pub explain: u8,
    pub mode: ParseMode,
    pub expression_height: i32,
    pub explain_pc: Option<Pc>,
    pub variable_names: VList,
    pub reprepare: Option<StatementId>,
    pub sql_tail: &'sql [u8],
    pub new_table: Option<Table>,
    pub new_index: Option<Index>,
    pub new_trigger: Option<Trigger>,
    pub auth_context: Option<Arc<[u8]>>,
    pub module_argument: Option<Token<'sql>>,
    pub virtual_table_locks: Vec<TableId>,
    pub with: Option<With>,
    pub rename_tokens: RenameTokens<'sql>,
}

pub struct AuthContext(pub Option<Arc<[u8]>>);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum WalkControl {
    Continue = 0,
    Prune = 1,
    Abort = 2,
}

pub struct Walker<'a, 'sql, T> {
    pub parse: &'a mut Parse<'sql>,
    pub expr_callback: Option<fn(&mut Self, &mut Expr) -> WalkControl>,
    pub select_callback: Option<fn(&mut Self, &mut Select) -> WalkControl>,
    pub select_exit: Option<fn(&mut Self, &mut Select)>,
    pub depth: i32,
    pub code: u16,
    pub flags: u16,
    pub context: T,
}

pub struct DbFixer<'sql> {
    pub schema: SchemaId,
    pub temp: bool,
    pub database: Box<[u8]>,
    pub object_kind: &'static str,
    pub object_name: Token<'sql>,
}

#[derive(Debug, Default)]
pub struct Lookaside {
    disable_count: u32,
    slot_size: u16,
    pub buffer: Option<Box<[u8]>>,
    pub small_pool_start: usize,
    pub stats: [u32; 3],
    pub slots: Vec<LookasideSlot>,
    pub free: Option<usize>,
    pub unused: Option<usize>,
    pub small_free: Option<usize>,
    pub small_unused: Option<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LookasideSlot {
    pub offset: usize,
    pub next: Option<usize>,
}

impl Lookaside {
    pub fn new(slot_size: u16) -> Self {
        Self {
            slot_size,
            ..Self::default()
        }
    }

    pub const fn slot_size(&self) -> u16 {
        if self.disable_count == 0 {
            self.slot_size
        } else {
            0
        }
    }

    pub fn disable(&mut self) {
        self.disable_count = self
            .disable_count
            .checked_add(1)
            .expect("lookaside disable overflow");
    }

    pub fn enable(&mut self) {
        self.disable_count = self
            .disable_count
            .checked_sub(1)
            .expect("unmatched lookaside enable");
    }
}

pub struct DbClientData<T> {
    pub name: Box<[u8]>,
    pub data: T,
    pub destructor: Option<FuncDestructor>,
}

#[derive(Debug, Clone, Copy)]
pub enum FpSpecial {
    Finite,
    Infinite,
    NaN,
}

#[derive(Debug)]
pub struct FpDecode {
    pub decimal_point: i32,
    pub negative: bool,
    pub special: FpSpecial,
    pub buffer: [u8; SQLITE_U64_DIGITS + 1],
    pub significant_digits: std::ops::Range<usize>,
}

impl FpDecode {
    pub fn digits(&self) -> &[u8] {
        &self.buffer[self.significant_digits.clone()]
    }
}

#[derive(Debug)]
pub struct PrintfArguments<'a> {
    pub args: &'a [Value],
    pub used: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum VtabRisk {
    Low = 0,
    Normal = 1,
    High = 2,
}

pub struct Module {
    pub name: Box<[u8]>,
    pub version: i32,
    pub eponymous_table: Option<TableId>,
    pub destructor: Option<FuncDestructor>,
}

#[derive(Debug)]
pub struct VTable {
    pub connection: ConnectionId,
    pub table: TableId,
    pub module: ModuleId,
    pub handle: VirtualTableId,
    pub supports_constraints: bool,
    pub uses_all_schemas: bool,
    pub risk: VtabRisk,
    pub savepoint: i32,
}

#[derive(Debug)]
pub struct VtabCtx {
    pub table: TableId,
    pub instance: VirtualTableId,
    pub declared: bool,
    pub supports_constraints: bool,
    pub uses_all_schemas: bool,
    pub risk: VtabRisk,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChangeOp {
    Delete,
    Insert,
    Update,
}

pub trait PreUpdateValues {
    /// Returned values remain valid alongside other reads for the entire callback.
    fn old(&self, column: u16) -> DbResult<&Value>;
    fn new_value(&self, column: u16) -> DbResult<&Value>;

    /// Return a callback-scoped cell that can be converted without changing the row.
    /// Providers backed by cells can override this to preserve metadata such as binding origin.
    fn new_cell(&self, column: u16) -> DbResult<Mem<'_>> {
        Mem::try_from_value(self.new_value(column)?, ValueSettings::default())
    }
}

pub struct PreUpdate<'a> {
    pub op: ChangeOp,
    pub database: &'a [u8],
    pub table: &'a [u8],
    pub old_rowid: Option<i64>,
    pub new_rowid: Option<i64>,
    pub column_count: u16,
    pub trigger_depth: u32,
    pub blob_write_column: Option<u16>,
    pub values: &'a dyn PreUpdateValues,
}

#[derive(Debug)]
pub struct UpdateEvent<'a> {
    pub op: ChangeOp,
    pub database: &'a [u8],
    pub table: &'a [u8],
    pub rowid: i64,
}

#[derive(Debug)]
pub enum TraceEvent<'a> {
    Statement { id: StatementId, text: &'a [u8] },
    Profile { id: StatementId, elapsed_ns: u64 },
    Row(StatementId),
    Close(ConnectionId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(i32)]
pub enum AuthorizerDecision {
    Allow = 0,
    Deny = 1,
    Ignore = 2,
}

impl TryFrom<i32> for AuthorizerDecision {
    type Error = DbError;

    fn try_from(value: i32) -> DbResult<Self> {
        match value {
            0 => Ok(Self::Allow),
            1 => Ok(Self::Deny),
            2 => Ok(Self::Ignore),
            _ => Err(DbError::new(ResultCode::ERROR, "authorizer malfunction")),
        }
    }
}

pub struct AuthorizerRequest<'a> {
    pub action: i32,
    pub detail1: Option<&'a [u8]>,
    pub detail2: Option<&'a [u8]>,
    pub database: Option<&'a [u8]>,
    pub context: Option<&'a [u8]>,
}

pub type Authorizer =
    Arc<dyn Fn(AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> + Send + Sync>;
pub type UpdateHook = Arc<dyn Fn(UpdateEvent<'_>) + Send + Sync>;
pub type PreUpdateHook = Arc<dyn Fn(PreUpdate<'_>) + Send + Sync>;
pub type TraceHook = Arc<dyn Fn(TraceEvent<'_>) + Send + Sync>;
pub type WalHook = Arc<dyn Fn(ConnectionId, &[u8], i32) -> DbResult<()> + Send + Sync>;
pub type AutoVacuumHook = Arc<dyn Fn(&[u8], u32, u32, u32) -> u32 + Send + Sync>;

#[derive(Default)]
pub struct ConnectionHooks {
    pub authorizer: Option<Authorizer>,
    pub update: Option<UpdateHook>,
    pub pre_update: Option<PreUpdateHook>,
    pub trace: Option<TraceHook>,
    pub wal: Option<WalHook>,
    pub auto_vacuum: Option<AutoVacuumHook>,
    pub commit_veto: Option<Arc<dyn Fn() -> bool + Send + Sync>>,
    pub rollback: Option<Arc<dyn Fn() + Send + Sync>>,
    pub progress_interrupt: Option<(u32, Arc<dyn Fn() -> bool + Send + Sync>)>,
}

impl ConnectionHooks {
    /// Invoke a registered authorizer for either a general action or a column
    /// read. The compiler supplies action-specific behavior for DENY and IGNORE.
    pub fn authorize(
        &self,
        parse: &mut Parse<'_>,
        request: AuthorizerRequest<'_>,
    ) -> DbResult<AuthorizerDecision> {
        self.authorizer
            .as_ref()
            .map_or(Ok(AuthorizerDecision::Allow), |callback| {
                callback(request).inspect_err(|error| {
                    parse.errors = parse.errors.wrapping_add(1);
                    parse.error = Some(error.clone());
                })
            })
    }
}

/// Read-only connection state needed by syntax, planning, and bytecode compilation.
pub struct ConnectionView<'a> {
    pub id: ConnectionId,
    pub databases: &'a [Db],
    pub encoding: Encoding,
    pub flags: ConnectionFlags,
    pub db_flags: DbFlags,
    pub disabled_optimizations: u64,
    pub limits: &'a [i32; SQLITE_N_LIMIT],
    pub schema_load: &'a SchemaInitInfo,
    pub in_autocommit: bool,
    pub open_state: OpenState,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum OnePass {
    Off = 0,
    Single = 1,
    Multiple = 2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum DistinctMode {
    Noop = 0,
    Unique = 1,
    Ordered = 2,
    Unordered = 3,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum InIndex {
    Rowid = 1,
    Ephemeral = 2,
    Ascending = 3,
    Descending = 4,
    Noop = 5,
}

flags!(InIndexFlags: u32 { NOOP_OK = 0x01, MEMBERSHIP = 0x02, LOOP = 0x04 });
flags!(LocateFlags: u32 { VIEW = 0x01, NO_ERROR = 0x02 });
flags!(ExprCodeListFlags: u8 { DUP = 0x01, FACTOR = 0x02, REF = 0x04, OMIT_REF = 0x08 });

pub trait VmSchemaUsage {
    fn schema_in_use(&self, excluding: Option<StatementId>, output: &mut DbMask);
}

pub trait Bitvec {
    fn size(&self) -> u32;
    fn test(&self, bit: u32) -> bool;
    fn set(&mut self, bit: u32) -> DbResult<()>;
    fn clear(&mut self, bit: u32);
}

pub trait BitvecFactory {
    type Bitmap: Bitvec;

    fn create(&self, size: u32) -> DbResult<Self::Bitmap>;
    fn builtin_test(&self, size: i32, program: &[i32]) -> DbResult<i32>;
}

pub trait RowSet {
    fn clear(&mut self);
    fn insert(&mut self, rowid: i64) -> DbResult<()>;
    fn test(&mut self, batch: i32, rowid: i64) -> bool;
    fn next_rowid(&mut self) -> Option<i64>;
}

pub trait RowSetFactory {
    type Set: RowSet;

    fn row_set_init(&mut self) -> DbResult<Self::Set>;
}

pub trait TreeWalk {
    fn walk_expr<T>(&self, walker: &mut Walker<'_, '_, T>, expr: Option<&mut Expr>) -> WalkControl;
    fn walk_expr_nn<T>(&self, walker: &mut Walker<'_, '_, T>, expr: &mut Expr) -> WalkControl;
    fn walk_expr_list<T>(&self, walker: &mut Walker<'_, '_, T>, list: &mut ExprList)
        -> WalkControl;
    fn walk_select<T>(&self, walker: &mut Walker<'_, '_, T>, select: &mut Select) -> WalkControl;
    fn walk_select_expr<T>(
        &self,
        walker: &mut Walker<'_, '_, T>,
        select: &mut Select,
    ) -> WalkControl;
    fn walk_select_from<T>(
        &self,
        walker: &mut Walker<'_, '_, T>,
        select: &mut Select,
    ) -> WalkControl;
    fn expr_walk_noop<T>(&self, walker: &mut Walker<'_, '_, T>, expr: &mut Expr) -> WalkControl;
    fn select_walk_noop<T>(
        &self,
        walker: &mut Walker<'_, '_, T>,
        select: &mut Select,
    ) -> WalkControl;
    fn select_walk_fail<T>(
        &self,
        walker: &mut Walker<'_, '_, T>,
        select: &mut Select,
    ) -> WalkControl;
    fn walker_depth_increase<T>(
        &self,
        walker: &mut Walker<'_, '_, T>,
        select: &mut Select,
    ) -> WalkControl;
    fn walker_depth_decrease<T>(&self, walker: &mut Walker<'_, '_, T>, select: &mut Select);
    fn walk_win_defn_dummy_callback<T>(&self, walker: &mut Walker<'_, '_, T>, select: &mut Select);
    fn select_pop_with<T>(&self, walker: &mut Walker<'_, '_, T>, select: &mut Select);
}

pub trait WhereInfo {
    fn output_row_count(&self) -> LogEst;
    fn distinct(&self) -> DistinctMode;
    fn ordered_terms(&self) -> usize;
    fn is_sorted(&self) -> bool;
    fn continue_label(&self) -> Pc;
    fn break_label(&self) -> Pc;
    fn order_by_limit_label(&self) -> Pc;
    fn one_pass(&self) -> (OnePass, [Option<CursorId>; 2]);
    fn uses_deferred_seek(&self) -> bool;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WhereAuxiliary {
    None,
    /// An assigned cursor for OR processing or the first index cursor for one-pass DML.
    IndexCursor(CursorId),
    LimitEstimate(LogEst),
}

impl WhereAuxiliary {
    pub fn validate_for(self, flags: WhereFlags) -> DbResult<()> {
        let use_limit = flags.contains(WhereFlags::USE_LIMIT);
        let or_subclause = flags.contains(WhereFlags::OR_SUBCLAUSE);
        let valid = if or_subclause {
            matches!(self, Self::IndexCursor(_))
                && !use_limit
                && !flags.contains(WhereFlags::ONEPASS_MULTIROW)
        } else {
            match self {
                Self::None => !use_limit,
                Self::IndexCursor(_) => !use_limit && flags.contains(WhereFlags::ONEPASS_DESIRED),
                Self::LimitEstimate(_) => use_limit,
            }
        };
        if valid {
            Ok(())
        } else {
            Err(DbError::new(
                ResultCode::INTERNAL,
                "WHERE auxiliary argument does not match planner flags",
            ))
        }
    }
}

#[derive(Debug)]
pub struct WherePlanOptions {
    pub select: Option<SelectId>,
    pub flags: WhereFlags,
    pub auxiliary: WhereAuxiliary,
}

pub trait WhereCompiler {
    type Loop: WhereInfo;

    fn where_begin(
        &mut self,
        parse: &mut Parse<'_>,
        source: &mut SrcList,
        predicate: Option<&Expr>,
        order_by: Option<&mut ExprList>,
        result: Option<&ExprList>,
        options: WherePlanOptions,
    ) -> DbResult<Self::Loop>;
    fn where_end(&mut self, info: Self::Loop) -> DbResult<()>;
    fn where_min_max_early_out(&mut self, info: &Self::Loop) -> DbResult<()>;
}

pub trait WindowOperations {
    fn window_unlink_from_select(&mut self, window: WindowId);
    fn window_remove_expr_from_select(&mut self, select: &mut Select, expr: ExprId);
    fn window_alloc(
        &mut self,
        parse: &mut Parse<'_>,
        frame: WindowFrame,
        start: FrameBound,
        end: FrameBound,
        exclude: FrameExclude,
    ) -> DbResult<Window>;
    fn window_attach(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &mut Expr,
        window: Window,
    ) -> DbResult<()>;
    fn window_link(&mut self, select: &mut Select, window: WindowId);
    fn window_compare(&self, parse: &Parse<'_>, lhs: &Window, rhs: &Window, filter: bool) -> bool;
    fn window_code_init(&mut self, parse: &mut Parse<'_>, select: &mut Select) -> DbResult<()>;
    fn window_code_step(
        &mut self,
        parse: &mut Parse<'_>,
        select: &mut Select,
        info: &dyn WhereInfo,
        subroutine: Pc,
        ret: Register,
    ) -> DbResult<()>;
    fn window_rewrite(&mut self, parse: &mut Parse<'_>, select: &mut Select) -> DbResult<()>;
    fn window_update(
        &mut self,
        parse: &mut Parse<'_>,
        definitions: &[Window],
        window: &mut Window,
        function: &FuncDef,
    ) -> DbResult<()>;
    fn window_dup(&mut self, owner: Option<ExprId>, window: &Window) -> DbResult<Window>;
    fn window_list_dup(&mut self, windows: &[Window]) -> DbResult<Vec<Window>>;
    fn window_functions(&mut self, builtins: &mut FuncDefHash) -> DbResult<()>;
    fn window_chain(
        &mut self,
        parse: &mut Parse<'_>,
        window: &mut Window,
        definitions: &[Window],
    ) -> DbResult<()>;
    fn window_assemble(
        &mut self,
        parse: &mut Parse<'_>,
        window: Window,
        partition: ExprList,
        order: ExprList,
        base: Option<Token<'_>>,
    ) -> DbResult<Window>;
}

/// Schema loading is owned by prepare. The resolver reads `init.busy`
/// throughout the callback, including on an ALTER reload.
pub trait SchemaLoadHost {
    fn init(&mut self, init: &mut SchemaInitInfo) -> DbResult<()>;
    fn init_one(&mut self, init: &mut SchemaInitInfo, data: &mut InitData) -> DbResult<()>;
    fn init_callback(
        &mut self,
        init: &mut SchemaInitInfo,
        data: &mut InitData,
        columns: &[Option<&[u8]>],
    ) -> DbResult<()>;
    fn read_schema(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    fn index_has_duplicate_root_page(&self, index: &Index) -> bool;
    fn reprepare(&mut self, statement: StatementId) -> DbResult<()>;
    fn transfer_bindings(&mut self, source: StatementId, target: StatementId) -> DbResult<()>;
}

pub trait NameResolver {
    /// Match a nested FROM result name. Missing qualifiers are wildcards.
    fn match_e_name(
        &self,
        result: &ExprListItem,
        database: Option<&[u8]>,
        table: Option<&[u8]>,
        column: Option<&[u8]>,
        allow_implicit_rowid: bool,
    ) -> Option<ExprNameMatch>;
    fn resolve_expr_names(
        &mut self,
        parse: &mut Parse<'_>,
        init: &SchemaInitInfo,
        scopes: &mut ResolverScopes<'_>,
        context: NameContextId,
        expression: &mut Expr,
    ) -> DbResult<()>;
    fn resolve_expr_list_names(
        &mut self,
        parse: &mut Parse<'_>,
        init: &SchemaInitInfo,
        scopes: &mut ResolverScopes<'_>,
        context: NameContextId,
        expressions: &mut ExprList,
    ) -> DbResult<()>;
    fn resolve_select_names(
        &mut self,
        parse: &mut Parse<'_>,
        init: &SchemaInitInfo,
        scopes: &mut ResolverScopes<'_>,
        outer: Option<NameContextId>,
        select: &mut Select,
    ) -> DbResult<()>;
    fn resolve_self_reference(
        &mut self,
        parse: &mut Parse<'_>,
        table: TableId,
        flags: NameFlags,
        expr: Option<&mut Expr>,
        list: Option<&mut ExprList>,
    ) -> DbResult<()>;
    fn resolve_order_group_by(
        &mut self,
        parse: &mut Parse<'_>,
        select: &mut Select,
        terms: &mut ExprList,
        kind: &[u8],
    ) -> DbResult<()>;
    fn create_column_expr(
        &mut self,
        source: &mut SrcList,
        item: usize,
        column: i32,
    ) -> DbResult<Expr>;
    fn rename_expr_unmap(&mut self, parse: &mut Parse<'_>, expr: &Expr);
    fn rename_expr_list_unmap(&mut self, parse: &mut Parse<'_>, list: &ExprList);
}

pub trait LexerParser {
    type Parser;

    fn is_id_char(&self, byte: u8) -> bool;
    fn keyword_code(&self, name: &[u8]) -> u8;
    fn get_token(&self, input: &[u8]) -> DbResult<(usize, u8)>;
    fn run_parser<'sql>(&mut self, parse: &mut Parse<'sql>, sql: &'sql [u8]) -> DbResult<()>;
    fn parser_alloc(&mut self) -> DbResult<Self::Parser>;
    fn parser<'sql>(
        &mut self,
        parser: &mut Self::Parser,
        parse: &mut Parse<'sql>,
        code: u8,
        token: Token<'sql>,
    ) -> DbResult<()>;
    fn parser_fallback(&self, code: u8) -> u8;
}

pub trait ExpressionBuilder {
    fn get_temp_reg(&mut self, parse: &mut Parse<'_>) -> DbResult<Register>;
    fn release_temp_reg(&mut self, parse: &mut Parse<'_>, reg: Register);
    fn get_temp_range(&mut self, parse: &mut Parse<'_>, count: u32) -> DbResult<Register>;
    fn release_temp_range(&mut self, parse: &mut Parse<'_>, first: Register, count: u32);
    fn clear_temp_reg_cache(&mut self, parse: &mut Parse<'_>);
    fn touch_register(&mut self, parse: &mut Parse<'_>, reg: Register);
    fn expr_alloc(&mut self, op: ExprOp, token: Option<Token<'_>>, dequote: bool)
        -> DbResult<Expr>;
    fn expr(&mut self, op: ExprOp, token: Option<&[u8]>) -> DbResult<Expr>;
    fn expr_int32(&mut self, value: i32) -> DbResult<Expr>;
    fn expr_attach_subtrees(&mut self, expr: &mut Expr, left: Option<Expr>, right: Option<Expr>);
    fn p_expr(
        &mut self,
        parse: &mut Parse<'_>,
        op: ExprOp,
        left: Option<Expr>,
        right: Option<Expr>,
    ) -> DbResult<Expr>;
    fn p_expr_add_select(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &mut Expr,
        select: Select,
    ) -> DbResult<()>;
    fn expr_and(
        &mut self,
        parse: &mut Parse<'_>,
        left: Option<Expr>,
        right: Option<Expr>,
    ) -> DbResult<Option<Expr>>;
    fn expr_simplified_and_or(&mut self, expr: Expr) -> Expr;
    fn expr_function(
        &mut self,
        parse: &mut Parse<'_>,
        args: ExprList,
        name: Token<'_>,
        distinct: bool,
    ) -> DbResult<Expr>;
    fn expr_add_function_order_by(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &mut Expr,
        order: ExprList,
    ) -> DbResult<()>;
    fn expr_order_by_aggregate_error(&mut self, parse: &mut Parse<'_>, expr: &Expr) -> DbError;
    fn expr_function_usable(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        function: &FuncDef,
    ) -> DbResult<()>;
    fn expr_assign_var_number(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &mut Expr,
        token_len: u32,
    ) -> DbResult<()>;
    fn expr_deferred_delete(&mut self, parse: &mut Parse<'_>, expr: Expr) -> DbResult<()>;
    fn expr_unmap_and_delete(&mut self, parse: &mut Parse<'_>, expr: Expr);
    fn expr_list_append(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut ExprList,
        expr: Expr,
    ) -> DbResult<()>;
    fn expr_list_append_vector(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut ExprList,
        names: IdList,
        vector: Expr,
    ) -> DbResult<()>;
    fn expr_list_to_values(
        &mut self,
        parse: &mut Parse<'_>,
        count: usize,
        row: ExprList,
    ) -> DbResult<Select>;
    fn expr_list_set_sort_order(&mut self, list: &mut ExprList, sort: SortFlags, explicit: bool);
    fn expr_list_set_name(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut ExprList,
        token: Token<'_>,
        dequote: bool,
    ) -> DbResult<()>;
    fn expr_list_set_span(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut ExprList,
        span: &[u8],
    ) -> DbResult<()>;
    fn expr_can_return_subtype(&self, parse: &Parse<'_>, expr: &Expr) -> bool;
    fn expr_list_flags(&self, list: &ExprList) -> ExprFlags;
    /// Deep-copy an expression, leaving `aggregate_column_source` unset on every copied node.
    fn expr_dup(&mut self, expr: &Expr, reduce: bool) -> DbResult<Expr>;
    fn expr_list_dup(&mut self, list: &ExprList, reduce: bool) -> DbResult<ExprList>;
    fn expr_set_height_and_flags(&mut self, parse: &mut Parse<'_>, expr: &mut Expr)
        -> DbResult<()>;
    fn expr_check_height(&self, parse: &Parse<'_>, height: i32) -> DbResult<()>;
    fn expr_set_error_offset(&self, expr: &mut Expr, offset: usize);
    fn clear_on_or_using(&mut self, constraint: &mut OnOrUsing);
}

pub trait ExpressionAnalysis {
    type Compare;

    fn expr_affinity(&self, expr: &Expr) -> Affinity;
    fn compare_affinity(&self, expr: &Expr, other: Affinity) -> Affinity;
    fn expr_data_type(&self, expr: &Expr) -> u32;
    fn index_affinity_ok(&self, expr: &Expr, affinity: Affinity) -> bool;
    fn expr_id_to_true_false(&self, expr: &mut Expr) -> bool;
    fn expr_truth_value(&self, expr: &Expr) -> bool;
    fn expr_is_constant(&self, parse: &mut Parse<'_>, expr: &mut Expr) -> bool;
    fn expr_is_constant_or_function(&self, expr: &mut Expr, init: SchemaLoadState) -> bool;
    fn expr_is_constant_or_group_by(
        &self,
        parse: &mut Parse<'_>,
        expr: &mut Expr,
        group_by: &ExprList,
    ) -> bool;
    fn expr_is_table_constant(&self, expr: &mut Expr, cursor: CursorId, nonconstant: bool) -> bool;
    fn expr_is_single_table_constraint(
        &self,
        expr: &mut Expr,
        source: &SrcList,
        item: usize,
        allow_subquery: bool,
    ) -> bool;
    fn expr_list_is_constant(
        &self,
        parse: &mut Parse<'_>,
        list: &mut ExprList,
        no_is: bool,
    ) -> bool;
    fn expr_contains_subquery(&self, expr: &Expr) -> bool;
    fn expr_is_integer(
        &self,
        expr: &Expr,
        parse: &mut Parse<'_>,
        flags: i32,
    ) -> DbResult<Option<i32>>;
    fn expr_can_be_null(&self, expr: &Expr) -> bool;
    fn expr_needs_no_affinity_change(&self, expr: &Expr, affinity: Affinity) -> bool;
    fn expr_is_like_operator(&self, expr: &Expr) -> bool;
    fn expr_compare(
        &self,
        parse: &Parse<'_>,
        lhs: &Expr,
        rhs: &Expr,
        cursor: Option<CursorId>,
    ) -> Self::Compare;
    fn expr_compare_skip(&self, lhs: &Expr, rhs: &Expr, cursor: Option<CursorId>) -> Self::Compare;
    fn expr_list_compare(
        &self,
        lhs: &ExprList,
        rhs: &ExprList,
        cursor: Option<CursorId>,
    ) -> Self::Compare;
    fn expr_implies_expr(
        &self,
        parse: &Parse<'_>,
        lhs: &Expr,
        rhs: &Expr,
        cursor: CursorId,
    ) -> bool;
    fn expr_implies_non_null_row(&self, expr: &Expr, cursor: CursorId, allow_outer: bool) -> bool;
    fn expr_covered_by_index(&self, expr: &Expr, cursor: CursorId, index: &Index) -> bool;
    fn references_src_list(&self, parse: &Parse<'_>, expr: &Expr, sources: &SrcList) -> bool;
    fn expr_col_used(&self, expr: &Expr) -> Bitmask;
    fn expr_vector_size(&self, expr: &Expr) -> usize;
    fn expr_is_vector(&self, expr: &Expr) -> bool;
    fn vector_field_subexpr<'a>(&self, expr: &'a Expr, field: usize) -> Option<&'a Expr>;
    fn vector_field_coll_expr<'a>(&self, expr: &'a Expr, field: usize) -> Option<&'a Expr>;
    fn expr_for_vector_field(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        field: usize,
        count: usize,
    ) -> DbResult<Expr>;
    fn vector_error(&mut self, parse: &mut Parse<'_>, expr: &Expr) -> DbError;
}

/// The two aggregate-analysis passes over name-resolved SELECT expressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AggregateAnalysisMode {
    /// Discover aggregate functions and columns in the result list, SELECT ORDER BY and HAVING.
    Discover,
    /// Analyze the arguments, ORDER BY expressions and FILTER predicates of known aggregates.
    Arguments,
}

impl AggregateAnalysisMode {
    /// Whether this pass may register aggregate functions.
    pub const fn discovers_aggregate_functions(self) -> bool {
        matches!(self, Self::Discover)
    }

    /// Whether this pass may substitute an eligible expression-index column.
    pub const fn allows_indexed_expr_substitution(self) -> bool {
        matches!(self, Self::Arguments)
    }
}

/// Aggregate expression analysis and retention supplied by the expression compiler.
pub trait AggregateAnalysis {
    type PersistenceContext<'a>;

    fn expr_analyze_aggregates(
        &mut self,
        parse: &mut Parse<'_>,
        sources: &SrcList,
        aggregate: AggInfoId,
        info: &mut AggInfo,
        mode: AggregateAnalysisMode,
        expression: &mut Expr,
    ) -> DbResult<()>;
    /// Analyze each list item in order using the same pass.
    fn expr_analyze_agg_list(
        &mut self,
        parse: &mut Parse<'_>,
        sources: &SrcList,
        aggregate: AggInfoId,
        info: &mut AggInfo,
        mode: AggregateAnalysisMode,
        expressions: &mut ExprList,
    ) -> DbResult<()> {
        for item in &mut expressions.0 {
            self.expr_analyze_aggregates(parse, sources, aggregate, info, mode, &mut item.expr)?;
        }
        Ok(())
    }

    /// Initialize a walk that redirects aggregate references to persisted expressions before rewrites.
    fn agg_info_persist_walker_init<'a, 'sql>(
        &self,
        parse: &'a mut Parse<'sql>,
        context: Self::PersistenceContext<'a>,
    ) -> Walker<'a, 'sql, Self::PersistenceContext<'a>>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InRhsBloom {
    Disallow,
    Allow,
}

impl InRhsBloom {
    /// Whether a SELECT RHS may allocate a filter for a new materialization.
    pub const fn allows_select_filter(
        self,
        materialize_once: bool,
        disabled_optimizations: u64,
        key_collations_are_binary: bool,
    ) -> bool {
        matches!(self, Self::Allow)
            && materialize_once
            && key_collations_are_binary
            && Optimization::BloomFilter.enabled(disabled_optimizations)
    }
}

pub trait ExpressionCompiler {
    fn expr_code(&mut self, parse: &mut Parse<'_>, expr: &Expr, target: Register) -> DbResult<()>;
    fn expr_code_target(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        target: Register,
    ) -> DbResult<Register>;
    fn expr_code_copy(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        target: Register,
    ) -> DbResult<()>;
    fn expr_code_factorable(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        target: Register,
    ) -> DbResult<()>;
    fn expr_code_run_just_once(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        target: Option<Register>,
    ) -> DbResult<Register>;
    fn expr_code_temp(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<(Register, Option<Register>)>;
    fn expr_null_register_range(
        &mut self,
        parse: &mut Parse<'_>,
        start: Register,
        count: u32,
    ) -> DbResult<()>;
    fn expr_code_expr_list(
        &mut self,
        parse: &mut Parse<'_>,
        list: &ExprList,
        target: Register,
        order_offset: usize,
        flags: ExprCodeListFlags,
    ) -> DbResult<usize>;
    fn expr_if_true(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        destination: Pc,
        jump_if_null: bool,
    ) -> DbResult<()>;
    fn expr_if_false(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        destination: Pc,
        jump_if_null: bool,
    ) -> DbResult<()>;
    fn expr_if_false_dup(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
        destination: Pc,
        jump_if_null: bool,
    ) -> DbResult<()>;
    fn expr_code_load_index_column(
        &mut self,
        parse: &mut Parse<'_>,
        index: &Index,
        cursor: CursorId,
        column: usize,
        target: Register,
    ) -> DbResult<()>;
    fn expr_code_get_column(
        &mut self,
        parse: &mut Parse<'_>,
        table: &Table,
        column: i32,
        cursor: CursorId,
        target: Register,
        flags: u8,
    ) -> DbResult<Register>;
    fn expr_code_get_column_of_table(
        &mut self,
        table: &Table,
        cursor: CursorId,
        column: i32,
        target: Register,
    ) -> DbResult<()>;
    fn expr_code_move(
        &mut self,
        parse: &mut Parse<'_>,
        from: Register,
        to: Register,
        count: u32,
    ) -> DbResult<()>;
    fn expr_to_register(&mut self, expr: &mut Expr, register: Register);
    fn expr_code_generated_column(
        &mut self,
        parse: &mut Parse<'_>,
        table: &Table,
        column: &Column,
        target: Register,
    ) -> DbResult<()>;
    /// Update the expression for a new or reused RHS; the compiler chooses any filter register.
    fn code_rhs_of_in(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &mut Expr,
        cursor: CursorId,
        bloom: InRhsBloom,
    ) -> DbResult<()>;
    fn code_subselect(&mut self, parse: &mut Parse<'_>, expr: &mut Expr) -> DbResult<Register>;
    fn expr_check_in(&mut self, parse: &mut Parse<'_>, expr: &mut Expr) -> DbResult<()>;
}

#[derive(Debug)]
pub struct SelectSpec {
    pub result: Option<ExprList>,
    pub sources: SrcList,
    pub predicate: Option<Expr>,
    pub group_by: ExprList,
    pub having: Option<Expr>,
    pub order_by: ExprList,
    pub flags: SelectFlags,
    pub limit: Option<Expr>,
}

pub trait SelectOperations {
    /// Parse one to three modifiers before JOIN using SQLite's join-keyword rules.
    fn join_type(
        &self,
        first: Token<'_>,
        second: Option<Token<'_>>,
        third: Option<Token<'_>>,
    ) -> DbResult<JoinType>;
    /// Mark the expression and its children (but not any SELECT body) before moving it to WHERE.
    fn set_join_expr(&self, expr: &mut Expr, join_cursor: CursorId, kind: OnClauseKind);
    fn select(
        &mut self,
        parse: &mut Parse<'_>,
        select: &mut Select,
        destination: &mut SelectDest,
    ) -> DbResult<()>;
    fn select_new(&mut self, parse: &mut Parse<'_>, spec: SelectSpec) -> DbResult<Select>;
    fn select_prep(
        &mut self,
        parse: &mut Parse<'_>,
        select: &mut Select,
        scopes: &mut ResolverScopes<'_>,
        outer: Option<NameContextId>,
    ) -> DbResult<()>;
    fn select_check_on_clauses(
        &mut self,
        parse: &mut Parse<'_>,
        select: &mut Select,
    ) -> DbResult<()>;
    fn select_dup(&mut self, select: &Select, reduce: bool) -> DbResult<Select>;
    fn select_expr_height(&self, select: &Select) -> i32;
    fn select_wrong_num_terms_error(&mut self, parse: &mut Parse<'_>, select: &Select) -> DbError;
    fn select_op_name(&self, op: CompoundOp) -> &'static [u8];
    fn select_dest_init(&self, kind: SelectDestKind, parameter: i32) -> SelectDest;
    fn generate_column_names(&mut self, parse: &mut Parse<'_>, select: &Select) -> DbResult<()>;
    fn columns_from_expr_list(
        &mut self,
        parse: &mut Parse<'_>,
        list: &ExprList,
    ) -> DbResult<Vec<Column>>;
    fn subquery_column_types(
        &mut self,
        parse: &mut Parse<'_>,
        table: &mut Table,
        select: &Select,
        affinity: Affinity,
    ) -> DbResult<()>;
    fn converted_order_by_coll(
        &mut self,
        parse: &mut Parse<'_>,
        select: &Select,
        order: &mut ExprList,
    ) -> DbResult<()>;
    fn result_set_of_select(
        &mut self,
        parse: &mut Parse<'_>,
        select: &mut Select,
        affinity: Affinity,
    ) -> DbResult<Table>;
    fn indexed_by_lookup(&mut self, parse: &mut Parse<'_>, item: &mut SrcItem) -> DbResult<()>;
    fn expand_subquery(&mut self, parse: &mut Parse<'_>, item: &mut SrcItem) -> DbResult<()>;
    fn multi_values(
        &mut self,
        parse: &mut Parse<'_>,
        left: Option<Select>,
        row: ExprList,
    ) -> DbResult<Select>;
    fn multi_values_end(&mut self, parse: &mut Parse<'_>, values: &mut Select) -> DbResult<()>;
}

#[derive(Debug)]
pub struct StartTableOptions {
    pub temp: bool,
    pub view: bool,
    pub virtual_table: bool,
    pub if_not_exists: bool,
}

#[derive(Debug)]
pub struct CreateViewSpec<'sql> {
    pub start: Token<'sql>,
    pub name: Token<'sql>,
    pub qualified: Option<Token<'sql>>,
    pub columns: ExprList,
    pub select: Select,
    pub temp: bool,
    pub if_not_exists: bool,
}

#[derive(Debug)]
pub struct CreateIndexSpec<'sql> {
    pub first: Option<Token<'sql>>,
    pub second: Option<Token<'sql>>,
    pub source: Option<SrcList>,
    pub columns: ExprList,
    pub conflict: ConflictAction,
    pub start: Option<Token<'sql>>,
    pub predicate: Option<Expr>,
    pub sort: SortFlags,
    pub if_not_exists: bool,
    pub kind: IndexKind,
}

pub trait SchemaBuilder {
    fn finish_coding(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    fn reset_all_schemas(&mut self);
    fn reset_one_schema(&mut self, db: DbId, excluding: Option<StatementId>);
    fn collapse_database_array(&mut self);
    fn commit_internal_changes(&mut self);
    fn column_set_expr(
        &mut self,
        parse: &mut Parse<'_>,
        table: &mut Table,
        column: usize,
        expr: Expr,
    ) -> DbResult<()>;
    fn column_expr<'a>(&self, table: &'a Table, column: &Column) -> Option<&'a Expr>;
    fn column_expr_auth<'a>(
        &mut self,
        table: &'a Table,
        column: &Column,
        parse: &mut Parse<'_>,
    ) -> DbResult<Option<&'a Expr>>;
    fn column_set_collation(&mut self, column: &mut Column, name: &[u8]) -> DbResult<()>;
    fn column_collation<'a>(&self, column: &'a Column) -> Option<&'a [u8]>;
    fn delete_column_names(&mut self, table: &mut Table);
    fn open_schema_table(&mut self, parse: &mut Parse<'_>, db: DbId) -> DbResult<()>;
    fn primary_key_index(&self, table: &Table) -> Option<IndexId>;
    fn table_column_to_index(&self, index: &Index, column: IndexedColumn) -> Option<usize>;
    fn table_column_to_storage(&self, table: &Table, column: i16) -> i16;
    fn storage_column_to_table(&self, table: &Table, column: i16) -> i16;
    fn start_table<'sql>(
        &mut self,
        parse: &mut Parse<'sql>,
        first: Token<'sql>,
        second: Option<Token<'sql>>,
        options: StartTableOptions,
    ) -> DbResult<()>;
    fn add_column<'sql>(
        &mut self,
        parse: &mut Parse<'sql>,
        name: Token<'sql>,
        declared_type: Option<Token<'sql>>,
    ) -> DbResult<()>;
    fn add_not_null(&mut self, parse: &mut Parse<'_>, on_conflict: ConflictAction) -> DbResult<()>;
    fn add_primary_key(
        &mut self,
        parse: &mut Parse<'_>,
        columns: Option<ExprList>,
        conflict: ConflictAction,
        autoincrement: bool,
        order: SortFlags,
    ) -> DbResult<()>;
    fn add_check_constraint(
        &mut self,
        parse: &mut Parse<'_>,
        expr: Expr,
        sql: &[u8],
    ) -> DbResult<()>;
    fn add_default_value(&mut self, parse: &mut Parse<'_>, expr: Expr, sql: &[u8]) -> DbResult<()>;
    fn add_collate_type(&mut self, parse: &mut Parse<'_>, collation: Token<'_>) -> DbResult<()>;
    fn add_generated(
        &mut self,
        parse: &mut Parse<'_>,
        expr: Expr,
        storage: Option<Token<'_>>,
    ) -> DbResult<()>;
    fn end_table<'sql>(
        &mut self,
        parse: &mut Parse<'sql>,
        constraint: Option<Token<'sql>>,
        end: Token<'sql>,
        flags: TableFlags,
        select: Option<Select>,
    ) -> DbResult<()>;
    fn add_returning(&mut self, parse: &mut Parse<'_>, expressions: ExprList) -> DbResult<()>;
    fn create_view<'sql>(
        &mut self,
        parse: &mut Parse<'sql>,
        spec: CreateViewSpec<'sql>,
    ) -> DbResult<()>;
    fn view_get_column_names(&mut self, parse: &mut Parse<'_>, table: &mut Table) -> DbResult<()>;
    fn drop_table(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        view: bool,
        if_exists: bool,
    ) -> DbResult<()>;
    fn code_drop_table(
        &mut self,
        parse: &mut Parse<'_>,
        table: TableId,
        db: DbId,
        view: bool,
    ) -> DbResult<()>;
    fn allocate_index_object(&mut self, columns: usize, extra_bytes: usize) -> DbResult<Index>;
    fn index_bloomable(&self, index: &Index, columns: usize) -> bool;
    fn fail_if_concurrent_writer(&mut self, parse: &mut Parse<'_>, table: TableId) -> DbResult<()>;
    fn create_index<'sql>(
        &mut self,
        parse: &mut Parse<'sql>,
        spec: CreateIndexSpec<'sql>,
    ) -> DbResult<()>;
    fn drop_index(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        if_exists: bool,
    ) -> DbResult<()>;
    fn find_table(&self, name: &[u8], database: Option<&[u8]>) -> Option<TableId>;
    fn find_index(&self, name: &[u8], database: Option<&[u8]>) -> Option<IndexId>;
    fn locate_table(
        &mut self,
        parse: &mut Parse<'_>,
        flags: LocateFlags,
        name: &[u8],
        database: Option<&[u8]>,
    ) -> DbResult<Option<TableId>>;
    fn locate_table_item(
        &mut self,
        parse: &mut Parse<'_>,
        flags: LocateFlags,
        item: &mut SrcItem,
    ) -> DbResult<Option<TableId>>;
    fn unlink_and_delete_table(&mut self, db: DbId, name: &[u8]);
    fn unlink_and_delete_index(&mut self, db: DbId, name: &[u8]);
    fn create_foreign_key(
        &mut self,
        parse: &mut Parse<'_>,
        child_columns: Option<ExprList>,
        parent: Token<'_>,
        parent_columns: Option<ExprList>,
        on_delete: ConflictAction,
        on_update: ConflictAction,
    ) -> DbResult<()>;
    fn defer_foreign_key(&mut self, parse: &mut Parse<'_>, deferred: bool);
}

#[derive(Debug)]
pub struct FromTermSpec<'sql> {
    pub name: Option<Token<'sql>>,
    pub database: Option<Token<'sql>>,
    pub alias: Option<Token<'sql>>,
    pub select: Option<Select>,
    pub constraint: OnOrUsing,
}

pub trait SourcesBuilder {
    fn id_list_append(
        &mut self,
        parse: &mut Parse<'_>,
        ids: &mut IdList,
        token: Token<'_>,
    ) -> DbResult<()>;
    fn id_list_index(&self, ids: &IdList, name: &[u8]) -> Option<usize>;
    fn id_list_dup(&mut self, ids: &IdList) -> DbResult<IdList>;
    fn src_list_enlarge(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut SrcList,
        count: usize,
        at: usize,
    ) -> DbResult<()>;
    fn src_list_append_list(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut SrcList,
        tail: SrcList,
    ) -> DbResult<()>;
    fn src_list_append(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut SrcList,
        name: Token<'_>,
        database: Option<Token<'_>>,
    ) -> DbResult<()>;
    fn subquery_detach(&mut self, item: &mut SrcItem) -> Option<Select>;
    fn src_item_attach_subquery(
        &mut self,
        parse: &mut Parse<'_>,
        item: &mut SrcItem,
        select: Select,
        from_ddl: bool,
    ) -> DbResult<()>;
    fn src_list_append_from_term(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut SrcList,
        term: FromTermSpec<'_>,
    ) -> DbResult<()>;
    fn src_list_indexed_by(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut SrcList,
        name: Option<Token<'_>>,
    ) -> DbResult<()>;
    fn src_list_func_args(
        &mut self,
        parse: &mut Parse<'_>,
        list: &mut SrcList,
        arguments: ExprList,
    ) -> DbResult<()>;
    fn src_list_shift_join_type(&mut self, parse: &mut Parse<'_>, source: &mut SrcList);
    fn src_list_assign_cursors(&mut self, parse: &mut Parse<'_>, source: &mut SrcList);
    fn src_list_dup(&mut self, source: &SrcList, reduce: bool) -> DbResult<SrcList>;
}

pub trait Allocator {
    type Allocation: AsRef<[u8]> + AsMut<[u8]>;

    fn malloc_init(&mut self) -> DbResult<()>;
    fn malloc_end(&mut self);
    fn malloc(&mut self, bytes: usize) -> DbResult<Self::Allocation>;
    fn malloc_zero(&mut self, bytes: usize) -> DbResult<Self::Allocation>;
    fn realloc(
        &mut self,
        allocation: Self::Allocation,
        bytes: usize,
    ) -> Result<Self::Allocation, (DbError, Self::Allocation)>;
    fn malloc_size(&self, allocation: &Self::Allocation) -> usize;
    fn mem_set_default(&mut self) -> DbResult<()>;
    fn heap_nearly_full(&self) -> bool;
    fn page_malloc(&mut self, bytes: usize) -> DbResult<Self::Allocation>;
    fn page_free(&mut self, allocation: Self::Allocation);
    fn db_malloc_zero(&mut self, bytes: usize) -> DbResult<Self::Allocation>;
    fn db_malloc_raw(&mut self, bytes: usize) -> DbResult<Self::Allocation>;
    fn db_malloc_raw_nn(&mut self, bytes: usize) -> DbResult<Self::Allocation>;
    fn db_realloc(
        &mut self,
        allocation: Self::Allocation,
        bytes: usize,
    ) -> Result<Self::Allocation, (DbError, Self::Allocation)>;
    fn db_realloc_or_free(
        &mut self,
        allocation: Self::Allocation,
        bytes: usize,
    ) -> DbResult<Self::Allocation>;
    fn db_malloc_size(&self, allocation: &Self::Allocation) -> usize;
    fn db_str_dup(&mut self, text: &[u8]) -> DbResult<Self::Allocation>;
    fn db_str_n_dup(&mut self, text: &[u8], bytes: usize) -> DbResult<Self::Allocation>;
    fn db_span_dup(&mut self, span: &[u8]) -> DbResult<Self::Allocation>;
    fn db_free(&mut self, allocation: Option<Self::Allocation>);
    fn db_free_nn(&mut self, allocation: Self::Allocation);
    fn db_nn_free_nn(&mut self, allocation: Self::Allocation);
    fn oom_fault(&mut self);
    fn oom_clear(&mut self);
    fn report_accumulator_too_big(&mut self);
    fn fault_sim(&mut self, id: i32) -> ResultCode;
    fn benign_malloc_hooks(
        &mut self,
        begin: Option<Arc<dyn Fn() + Send + Sync>>,
        end: Option<Arc<dyn Fn() + Send + Sync>>,
    );
    fn begin_benign_malloc(&mut self);
    fn end_benign_malloc(&mut self);
}

pub trait MutexOperations {
    type Mutex;
    type Methods;

    fn default_mutex(&self) -> &Self::Methods;
    fn noop_mutex(&self) -> &Self::Methods;
    fn mutex_alloc(&mut self, kind: i32) -> DbResult<Self::Mutex>;
    fn mutex_init(&mut self) -> DbResult<()>;
    fn mutex_end(&mut self) -> DbResult<()>;
    fn memory_barrier(&self);
    fn pcache_mutex(&self) -> &Self::Mutex;
    fn malloc_mutex(&self) -> &Self::Mutex;
}

pub trait StatusOperations {
    fn status_value(&self, category: i32) -> i64;
    fn status_up(&mut self, category: i32, amount: i64);
    fn status_down(&mut self, category: i32, amount: i64);
    fn status_highwater(&mut self, category: i32, value: i64);
    fn lookaside_used(&self) -> (u32, u32);
}

pub trait DiagnosticHost {
    fn report_error(&mut self, code: ResultCode, source_line: u32, kind: &str) -> ResultCode;
    fn corrupt_error(&mut self, source_line: u32) -> ResultCode;
    fn misuse_error(&mut self, source_line: u32) -> ResultCode;
    fn cantopen_error(&mut self, source_line: u32) -> ResultCode;
    fn progress_check(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    fn error_msg(&mut self, parse: &mut Parse<'_>, error: DbError);
    fn error_to_parser(&mut self, parse: &mut Parse<'_>, code: ResultCode) -> ResultCode;
    fn err_str(&self, code: ResultCode) -> &'static str;
    fn error(&mut self, code: ResultCode);
    fn error_clear(&mut self);
    fn error_with_msg(&mut self, error: DbError);
    fn system_error(&mut self, code: ResultCode);
    fn record_error_byte_offset(&mut self, offset: Option<usize>);
    fn record_error_offset_of_expr(&mut self, expr: &Expr);
    fn api_exit(&mut self, code: ResultCode) -> ResultCode;
}

#[track_caller]
pub fn corrupt_pgno(host: &mut impl DiagnosticHost, _page: u32) -> ResultCode {
    host.corrupt_error(std::panic::Location::caller().line())
}

pub trait TextOperations {
    fn str_i_cmp(&self, lhs: &[u8], rhs: &[u8]) -> Ordering;
    fn str_ni_cmp(&self, lhs: &[u8], rhs: &[u8], size: usize) -> Ordering;
    fn str_i_hash(&self, name: &[u8]) -> u8;
    fn strlen30(&self, text: Option<&[u8]>) -> usize;
    fn column_type<'a>(&self, column: &'a Column, fallback: &'a [u8]) -> &'a [u8];
    fn dequote(&self, text: &mut Vec<u8>);
    fn dequote_expr(&self, expr: &mut Expr);
    fn dequote_token(&self, text: &mut Vec<u8>);
    fn dequote_number(&self, parse: &mut Parse<'_>, expr: &mut Expr);
    fn token_init<'a>(&self, text: &'a [u8]) -> Token<'a>;
    fn name_from_token(&mut self, token: Token<'_>) -> DbResult<Box<[u8]>>;
    fn set_string(&mut self, dest: &mut Option<Box<[u8]>>, source: Option<&[u8]>) -> DbResult<()>;
    fn get_boolean(&self, text: &[u8], default: bool) -> bool;
    fn is_true_or_false(&self, name: &[u8]) -> Option<bool>;
    fn is_rowid(&self, name: &[u8]) -> bool;
    fn rowid_alias<'a>(&self, table: &'a Table) -> Option<&'a [u8]>;
    fn utf16_to_utf8(&mut self, text: &[u8], encoding: Encoding) -> DbResult<Vec<u8>>;
    fn utf16_byte_len(&self, text: &[u8], chars: usize) -> usize;
    fn utf8_char_len(&self, text: &[u8], maximum_bytes: Option<usize>) -> usize;
    fn utf8_read(&self, input: &mut &[u8]) -> u32;
    fn utf8_read_limited(&self, input: &[u8]) -> (u32, usize);
    fn append_one_utf8_character(&self, output: &mut [u8], codepoint: u32) -> DbResult<usize>;
    fn hex_to_blob(&mut self, sql: &[u8]) -> DbResult<DecodedBlob>;
    fn hex_to_int(&self, digit: u8) -> Option<u8>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntegerParse {
    Exact(i64),
    TrailingText(i64),
    NotInteger(i64),
    Overflow(i64),
    PositiveTwoTo63,
}

pub trait NumericOperations {
    fn is_nan(&self, value: f64) -> bool;
    fn is_overflow(&self, value: f64) -> bool;
    fn fp_decode(&self, value: f64, round: i32, max_digits: i32) -> FpDecode;
    fn real_same_as_int(&self, real: f64, integer: i64) -> bool;
    fn real_to_i64(&self, value: f64) -> i64;
    fn int64_to_text(&self, value: i64, output: &mut [u8]) -> DbResult<usize>;
    fn atof(&self, text: &[u8]) -> (f64, i32);
    fn atoi64(&self, text: &[u8], encoding: Encoding) -> IntegerParse;
    fn dec_or_hex_to_i64(&self, text: &[u8]) -> IntegerParse;
    fn atoi(&self, text: &[u8]) -> i32;
    fn get_int32(&self, text: &[u8]) -> Option<i32>;
    fn get_uint32(&self, text: &[u8]) -> Option<u32>;
    fn add_int64(&self, value: &mut i64, rhs: i64) -> bool;
    fn sub_int64(&self, value: &mut i64, rhs: i64) -> bool;
    fn mul_int64(&self, value: &mut i64, rhs: i64) -> bool;
    fn abs_int32(&self, value: i32) -> i32;
    fn log_est(&self, value: u64) -> LogEst;
    fn log_est_add(&self, lhs: LogEst, rhs: LogEst) -> LogEst;
    fn log_est_from_double(&self, value: f64) -> LogEst;
    fn log_est_to_int(&self, value: LogEst) -> u64;
}

pub trait ByteCodec: VarintCodec {
    fn read_varint(&self, input: &[u8]) -> DbResult<(u64, u8)>;
    fn varint_value(&self, input: &[u8]) -> DbResult<i64>;
    fn varint_len(&self, value: u64) -> u8;
    fn get_4byte(&self, input: &[u8]) -> DbResult<u32>;
    fn get_8byte(&self, input: &[u8]) -> DbResult<u64>;
    fn swap_64(&self, value: u64) -> u64;
    fn put_4byte(&self, output: &mut [u8], value: u32) -> DbResult<()>;
}

pub trait CollationHost {
    /// Lookup without calling the factory. `None` for `name` selects the connection default.
    fn find_coll_seq(
        &mut self,
        encoding: Encoding,
        name: Option<&[u8]>,
        mode: CollationLookupMode,
    ) -> DbResult<CollationLookup<'_>>;
    fn locate_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        name: &[u8],
        schema_load: SchemaLoadState,
    ) -> DbResult<CollationLookup<'_>>;
    fn expr_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<Option<ResolvedCollation<'_>>>;
    fn expr_nn_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<ResolvedCollation<'_>>;
    fn expr_coll_seq_match(
        &mut self,
        parse: &mut Parse<'_>,
        lhs: &Expr,
        rhs: &Expr,
    ) -> DbResult<bool>;
    fn expr_compare_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &Expr,
    ) -> DbResult<ResolvedCollation<'_>>;
    fn binary_compare_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        lhs: &Expr,
        rhs: &Expr,
    ) -> DbResult<ResolvedCollation<'_>>;
    fn binary_compare(&self, lhs: &[u8], rhs: &[u8]) -> Ordering;
    fn is_binary(&self, sequence: Option<ResolvedCollation<'_>>) -> bool;
    fn expr_add_collate_token(
        &mut self,
        parse: &mut Parse<'_>,
        expr: Expr,
        token: Token<'_>,
        dequote: bool,
    ) -> DbResult<Expr>;
    fn expr_add_collate_string(
        &mut self,
        parse: &mut Parse<'_>,
        expr: Expr,
        name: &[u8],
    ) -> DbResult<Expr>;
    fn expr_skip_collate<'a>(&self, expr: &'a Expr) -> &'a Expr;
    fn expr_skip_collate_and_likely<'a>(&self, expr: &'a Expr) -> &'a Expr;
}

pub trait ValueOperations {
    fn value_text<'a>(
        &self,
        value: &'a mut Value,
        encoding: Encoding,
    ) -> DbResult<Option<&'a [u8]>>;
    fn value_bytes(&self, value: &mut Value, encoding: Encoding) -> DbResult<usize>;
    fn value_set_str(
        &mut self,
        value: &mut Value,
        data: &[u8],
        encoding: Option<Encoding>,
    ) -> DbResult<()>;
    fn value_set_null(&self, value: &mut Value);
    fn value_new(&mut self) -> DbResult<Value>;
    fn value_from_expr(
        &mut self,
        expr: &Expr,
        encoding: Encoding,
        affinity: Affinity,
    ) -> DbResult<Option<Value>>;
    fn value_apply_affinity(
        &mut self,
        value: &mut Value,
        affinity: Affinity,
        encoding: Encoding,
    ) -> DbResult<()>;
    fn table_column_affinity(&self, table: &Table, column: i32) -> Affinity;
    fn table_affinity_str(&mut self, table: &Table) -> DbResult<Vec<Affinity>>;
    fn index_affinity_str(&mut self, index: &Index) -> DbResult<Vec<Affinity>>;
    fn table_affinity(&mut self, table: &Table, register: Register) -> DbResult<()>;
    fn affinity_type(&self, text: &[u8], column: Option<&mut Column>) -> Affinity;
}

pub trait ConnectionOperations: CheckpointHost {
    type VfsId;

    fn find_db(&self, token: Token<'_>) -> Option<DbId>;
    fn find_db_name(&self, name: &[u8]) -> Option<DbId>;
    fn db_is_named(&self, db: DbId, name: &[u8]) -> bool;
    fn db_name_to_btree(&self, name: &[u8]) -> Option<BtreeId>;
    fn schema_get(&mut self, btree: Option<BtreeId>) -> DbResult<SchemaId>;
    fn schema_to_index(&self, schema: SchemaId) -> Option<DbId>;
    fn schema_clear(&mut self, schema: SchemaId);
    fn open_temp_database(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    fn parse_uri(
        &mut self,
        default_vfs: Option<&[u8]>,
        filename: &[u8],
        open_flags: &mut u32,
    ) -> DbResult<(Self::VfsId, FileName)>;
    fn set_text_encoding(&mut self, encoding: Encoding) -> DbResult<()>;
    fn writable_schema(&self) -> bool;
    fn temp_in_memory(&self) -> bool;
    fn safety_check_ok(&self) -> bool;
    fn safety_check_sick_or_ok(&self) -> bool;
    fn vdbe_set_changes(&mut self, count: i64);
    fn expire_prepared_statements(&mut self, deferred: bool);
    fn expire_statements_using_schema(&mut self, db: DbId, excluding: Option<StatementId>);
    fn rollback_all(&mut self, reason: ResultCode);
    fn close_savepoints(&mut self);
    fn leave_mutex_and_close_zombie(&mut self);
    fn auto_load_extensions(&mut self) -> DbResult<()>;
    fn close_extensions(&mut self);
    fn wal_default_hook(&mut self, schema: &[u8], frames: i32, threshold: i32) -> DbResult<()>;
}

pub type UriParameter = (Box<[u8]>, Box<[u8]>);

#[derive(Debug)]
pub struct FileName {
    pub path: Box<[u8]>,
    pub parameters: Vec<UriParameter>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransactionMode {
    Deferred,
    Immediate,
    Exclusive,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransactionEnd {
    Commit,
    Rollback,
}

pub trait TransactionCompiler {
    fn code_verify_schema(&mut self, parse: &mut Parse<'_>, db: DbId) -> DbResult<()>;
    fn code_verify_named_schema(
        &mut self,
        parse: &mut Parse<'_>,
        schema: Option<&[u8]>,
    ) -> DbResult<()>;
    fn begin_transaction(&mut self, parse: &mut Parse<'_>, mode: TransactionMode) -> DbResult<()>;
    fn end_transaction(&mut self, parse: &mut Parse<'_>, op: TransactionEnd) -> DbResult<()>;
    fn savepoint(
        &mut self,
        parse: &mut Parse<'_>,
        op: SavepointOp,
        name: Token<'_>,
    ) -> DbResult<()>;
    fn begin_write_operation(
        &mut self,
        parse: &mut Parse<'_>,
        multi_write: bool,
        db: DbId,
    ) -> DbResult<()>;
    fn multi_write(&mut self, parse: &mut Parse<'_>);
    fn may_abort(&mut self, parse: &mut Parse<'_>);
    fn change_cookie(&mut self, parse: &mut Parse<'_>, db: DbId) -> DbResult<()>;
    fn table_lock(&mut self, parse: &mut Parse<'_>, lock: TableLock) -> DbResult<()>;
}

#[derive(Debug)]
pub struct UpdateSpec {
    pub source: SrcList,
    pub set: ExprList,
    pub predicate: Option<Expr>,
    pub conflict: ConflictAction,
    pub order: ExprList,
    pub limit: Option<Expr>,
}

pub trait StatementCompiler {
    fn pragma(
        &mut self,
        parse: &mut Parse<'_>,
        name: Token<'_>,
        database: Option<Token<'_>>,
        value: Option<Token<'_>>,
        negative: bool,
    ) -> DbResult<()>;
    fn pragma_vtab_register(&mut self, name: &[u8]) -> DbResult<Option<ModuleId>>;
    fn insert(
        &mut self,
        parse: &mut Parse<'_>,
        target: SrcList,
        values: Option<Select>,
        columns: Option<IdList>,
        action: ConflictAction,
        upsert: Vec<Upsert>,
    ) -> DbResult<()>;
    fn delete_from(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        predicate: Option<Expr>,
        order: ExprList,
        limit: Option<Expr>,
    ) -> DbResult<()>;
    fn update(
        &mut self,
        parse: &mut Parse<'_>,
        spec: UpdateSpec,
        upsert: Option<&mut Upsert>,
    ) -> DbResult<()>;
    fn compute_generated_columns(
        &mut self,
        parse: &mut Parse<'_>,
        first: Register,
        table: &Table,
    ) -> DbResult<()>;
    fn autoincrement_begin(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    fn autoincrement_end(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    fn src_list_lookup(&mut self, parse: &mut Parse<'_>, source: &mut SrcList)
        -> DbResult<TableId>;
    fn is_read_only(
        &mut self,
        parse: &mut Parse<'_>,
        table: TableId,
        trigger: Option<TriggerId>,
    ) -> DbResult<bool>;
    fn open_table(
        &mut self,
        parse: &mut Parse<'_>,
        cursor: CursorId,
        db: DbId,
        table: TableId,
        write: bool,
    ) -> DbResult<()>;
    fn code_change_count(&mut self, count: Register, name: &[u8]) -> DbResult<()>;
    fn analyze(
        &mut self,
        parse: &mut Parse<'_>,
        name: Option<Token<'_>>,
        db: Option<Token<'_>>,
    ) -> DbResult<()>;
    fn analysis_load(&mut self, db: DbId) -> DbResult<()>;
    fn default_row_est(&mut self, index: &mut Index);
    fn delete_index_samples(&mut self, index: &mut Index);
    fn vacuum(
        &mut self,
        parse: &mut Parse<'_>,
        db: Option<Token<'_>>,
        into: Option<Expr>,
    ) -> DbResult<()>;
    fn run_vacuum(&mut self, db: DbId, into: Option<&Value>) -> DbResult<()>;
    fn reindex(
        &mut self,
        parse: &mut Parse<'_>,
        name: Option<Token<'_>>,
        db: Option<Token<'_>>,
    ) -> DbResult<()>;
    fn attach(
        &mut self,
        parse: &mut Parse<'_>,
        filename: Expr,
        schema: Expr,
        key: Option<Expr>,
    ) -> DbResult<()>;
    fn detach(&mut self, parse: &mut Parse<'_>, schema: Expr) -> DbResult<()>;
}

pub trait AlterOperations {
    fn alter_functions(&mut self, builtins: &mut FuncDefHash) -> DbResult<()>;
    fn alter_rename_table(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        name: Token<'_>,
    ) -> DbResult<()>;
    fn alter_rename_column(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        old: Token<'_>,
        new: Token<'_>,
    ) -> DbResult<()>;
    fn alter_begin_add_column(&mut self, parse: &mut Parse<'_>, source: SrcList) -> DbResult<()>;
    fn alter_finish_add_column(
        &mut self,
        parse: &mut Parse<'_>,
        definition: Token<'_>,
    ) -> DbResult<()>;
    fn alter_drop_column(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        column: Token<'_>,
    ) -> DbResult<()>;
    fn alter_add_constraint(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        start: Token<'_>,
        name: Option<Token<'_>>,
        text: &[u8],
        expression: Expr,
    ) -> DbResult<()>;
    fn alter_drop_constraint(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        name: Token<'_>,
        end: Token<'_>,
    ) -> DbResult<()>;
    fn alter_set_not_null(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        column: Token<'_>,
        end: Token<'_>,
    ) -> DbResult<()>;
    fn check_object_name(
        &mut self,
        parse: &mut Parse<'_>,
        name: &[u8],
        kind: &[u8],
        database: Option<&[u8]>,
        table: Option<&[u8]>,
    ) -> DbResult<()>;
}

pub trait CteOperations {
    fn cte_new(
        &mut self,
        parse: &mut Parse<'_>,
        name: Token<'_>,
        columns: ExprList,
        select: Select,
        materialization: Materialization,
    ) -> DbResult<Cte>;
    fn with_add(&mut self, parse: &mut Parse<'_>, with: &mut With, cte: Cte) -> DbResult<()>;
    fn with_dup(&mut self, with: &With) -> DbResult<With>;
    fn with_push(
        &mut self,
        parse: &mut Parse<'_>,
        with: With,
        free_on_cleanup: bool,
    ) -> DbResult<()>;
    fn upsert_new(
        &mut self,
        target: Option<ExprList>,
        target_where: Option<Expr>,
        set: Option<ExprList>,
        predicate: Option<Expr>,
    ) -> DbResult<Upsert>;
    fn upsert_dup(&mut self, clauses: &[Upsert]) -> DbResult<Vec<Upsert>>;
    fn upsert_analyze_target(
        &mut self,
        parse: &mut Parse<'_>,
        source: &SrcList,
        clauses: &mut [Upsert],
    ) -> DbResult<()>;
    fn upsert_do_update(
        &mut self,
        parse: &mut Parse<'_>,
        upsert: &mut Upsert,
        table: TableId,
        index: Option<IndexId>,
        cursor: CursorId,
    ) -> DbResult<()>;
    fn upsert_of_index<'a>(
        &self,
        clauses: &'a [Upsert],
        index: Option<IndexId>,
    ) -> Option<&'a Upsert>;
    fn upsert_next_is_ipk(&self, remaining: &[Upsert]) -> bool;
}

pub trait ForeignKeyOperations: ForeignKeyHost {
    fn fk_check(
        &mut self,
        parse: &mut Parse<'_>,
        table: TableId,
        old: Option<Register>,
        new: Option<Register>,
        columns: Option<&[Option<usize>]>,
        changes_rowid: bool,
    ) -> DbResult<()>;
    fn fk_actions(
        &mut self,
        parse: &mut Parse<'_>,
        table: TableId,
        changes: Option<&ExprList>,
        old: Register,
        columns: Option<&[Option<usize>]>,
        changes_rowid: bool,
    ) -> DbResult<()>;
    fn fk_drop_table(
        &mut self,
        parse: &mut Parse<'_>,
        source: &SrcList,
        table: TableId,
    ) -> DbResult<()>;
    fn fk_oldmask(&mut self, parse: &mut Parse<'_>, table: TableId) -> u32;
    fn fk_references(&self, table: TableId) -> &[ForeignKeyId];
    fn fk_clear_trigger_cache(&mut self, db: DbId);
    fn fk_delete(&mut self, table: TableId);
    fn fk_locate_index(
        &mut self,
        parse: &mut Parse<'_>,
        table: TableId,
        key: ForeignKeyId,
    ) -> DbResult<(Option<IndexId>, Vec<u16>)>;
}

#[derive(Debug)]
pub struct CreateTriggerSpec<'sql> {
    pub name: Token<'sql>,
    pub database: Option<Token<'sql>>,
    pub timing: TriggerTiming,
    pub operation: TriggerOp,
    pub columns: Option<IdList>,
    pub table: SrcList,
    pub when: Option<Expr>,
    pub temp: bool,
    pub if_not_exists: bool,
}

#[derive(Debug)]
pub struct RowTriggerContext<'a> {
    pub triggers: &'a [TriggerId],
    pub changes: Option<&'a ExprList>,
    pub timing: TriggerTiming,
    pub table: TableId,
    pub conflict: ConflictAction,
}

#[derive(Debug)]
pub struct TriggerStepMetadata<'sql> {
    pub conflict: ConflictAction,
    pub span: &'sql [u8],
}

pub trait TriggerOperations {
    fn begin_trigger(&mut self, parse: &mut Parse<'_>, spec: CreateTriggerSpec<'_>)
        -> DbResult<()>;
    fn finish_trigger(
        &mut self,
        parse: &mut Parse<'_>,
        steps: Vec<TriggerStep>,
        sql: Token<'_>,
    ) -> DbResult<()>;
    fn drop_trigger(
        &mut self,
        parse: &mut Parse<'_>,
        name: SrcList,
        if_exists: bool,
    ) -> DbResult<()>;
    fn drop_trigger_ptr(&mut self, parse: &mut Parse<'_>, trigger: TriggerId) -> DbResult<()>;
    fn trigger_list(&mut self, parse: &mut Parse<'_>, table: TableId) -> DbResult<Vec<TriggerId>>;
    fn triggers_exist(
        &mut self,
        parse: &mut Parse<'_>,
        table: TableId,
        op: TriggerOp,
        changes: Option<&ExprList>,
    ) -> DbResult<(Vec<TriggerId>, TriggerTiming)>;
    fn code_row_trigger(
        &mut self,
        parse: &mut Parse<'_>,
        context: RowTriggerContext<'_>,
        op: TriggerOp,
        register: Register,
        ignore: Pc,
    ) -> DbResult<()>;
    fn code_row_trigger_direct(
        &mut self,
        parse: &mut Parse<'_>,
        trigger: TriggerId,
        table: TableId,
        register: Register,
        action: ConflictAction,
        ignore: Pc,
    ) -> DbResult<()>;
    fn trigger_colmask(
        &mut self,
        parse: &mut Parse<'_>,
        context: RowTriggerContext<'_>,
        new: bool,
    ) -> DbResult<u32>;
    fn trigger_select_step(&mut self, select: Select, span: &[u8]) -> DbResult<TriggerStep>;
    fn trigger_insert_step(
        &mut self,
        parse: &mut Parse<'_>,
        source: SrcList,
        columns: Option<IdList>,
        select: Select,
        upsert: Vec<Upsert>,
        metadata: TriggerStepMetadata<'_>,
    ) -> DbResult<TriggerStep>;
    /// Store the parsed action on the step for use when the outer DML has no explicit action.
    fn trigger_update_step(
        &mut self,
        parse: &mut Parse<'_>,
        target: SrcList,
        from: SrcList,
        set: ExprList,
        predicate: Option<Expr>,
        metadata: TriggerStepMetadata<'_>,
    ) -> DbResult<TriggerStep>;
    fn trigger_delete_step(
        &mut self,
        parse: &mut Parse<'_>,
        target: SrcList,
        predicate: Option<Expr>,
        span: &[u8],
    ) -> DbResult<TriggerStep>;
    fn unlink_and_delete_trigger(&mut self, db: DbId, name: &[u8]);
    fn materialize_view(
        &mut self,
        parse: &mut Parse<'_>,
        table: TableId,
        predicate: Option<&Expr>,
        order: &ExprList,
        limit: Option<&Expr>,
        cursor: CursorId,
    ) -> DbResult<()>;
}

pub trait AuthorizationHost {
    fn auth_check(
        &mut self,
        parse: &mut Parse<'_>,
        request: AuthorizerRequest<'_>,
    ) -> DbResult<AuthorizerDecision>;
    fn auth_read(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &mut Expr,
        schema: SchemaId,
        source: &SrcList,
    ) -> DbResult<()>;
    fn auth_read_col(
        &mut self,
        parse: &mut Parse<'_>,
        table: &[u8],
        column: &[u8],
        db: DbId,
    ) -> DbResult<AuthorizerDecision>;
    fn auth_context_push(&mut self, parse: &mut Parse<'_>, name: Arc<[u8]>) -> AuthContext;
    fn auth_context_pop(&mut self, parse: &mut Parse<'_>, saved: AuthContext);
}

pub trait SchemaFixer {
    fn fix_init<'sql>(
        &self,
        parse: &mut Parse<'sql>,
        db: DbId,
        kind: &'static str,
        name: Token<'sql>,
    ) -> DbResult<DbFixer<'sql>>;
    fn fix_src_list(&mut self, fixer: &mut DbFixer<'_>, source: &mut SrcList) -> DbResult<()>;
    fn fix_select(&mut self, fixer: &mut DbFixer<'_>, select: &mut Select) -> DbResult<()>;
    fn fix_expr(&mut self, fixer: &mut DbFixer<'_>, expr: &mut Expr) -> DbResult<()>;
    fn fix_trigger_step(&mut self, fixer: &mut DbFixer<'_>, step: &mut TriggerStep)
        -> DbResult<()>;
}

pub trait VirtualTableHost {
    type ModuleCallbacks;

    fn get_vtable(&self, table: TableId) -> Option<VirtualTableId>;
    fn vtab_create_module(
        &mut self,
        name: Box<[u8]>,
        callbacks: Option<Self::ModuleCallbacks>,
        destructor: Option<FuncDestructor>,
    ) -> DbResult<Option<ModuleId>>;
    fn vtab_clear(&mut self, table: TableId);
    fn vtab_disconnect(&mut self, table: TableId);
    fn vtab_sync(&mut self, statement: StatementId) -> DbResult<()>;
    fn vtab_rollback(&mut self) -> DbResult<()>;
    fn vtab_commit(&mut self) -> DbResult<()>;
    fn vtab_in_sync(&self) -> bool;
    fn vtab_lock(&mut self, table: VirtualTableId);
    fn vtab_unlock(&mut self, table: VirtualTableId);
    fn vtab_module_unref(&mut self, module: ModuleId);
    fn vtab_unlock_list(&mut self);
    fn vtab_savepoint(&mut self, op: SavepointOp, index: i32) -> DbResult<()>;
    fn vtab_import_errmsg(&mut self, statement: StatementId, table: VirtualTableId);
    fn vtab_eponymous_table_init(
        &mut self,
        parse: &mut Parse<'_>,
        module: ModuleId,
    ) -> DbResult<()>;
    fn vtab_eponymous_table_clear(&mut self, module: ModuleId);
    fn vtab_eponymous_table_clear_all(&mut self);
    fn vtab_make_writable(&mut self, parse: &mut Parse<'_>, table: TableId) -> DbResult<()>;
    fn vtab_begin_parse(
        &mut self,
        parse: &mut Parse<'_>,
        name: Token<'_>,
        db: Option<Token<'_>>,
        module: Token<'_>,
        if_not_exists: bool,
    ) -> DbResult<()>;
    fn vtab_finish_parse(&mut self, parse: &mut Parse<'_>, end: Option<Token<'_>>) -> DbResult<()>;
    fn vtab_arg_init(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    fn vtab_arg_extend(&mut self, parse: &mut Parse<'_>, token: Token<'_>);
    fn vtab_call_create(&mut self, db: DbId, table: &[u8]) -> DbResult<()>;
    fn vtab_call_connect(&mut self, parse: &mut Parse<'_>, table: TableId) -> DbResult<()>;
    fn vtab_call_destroy(&mut self, db: DbId, table: &[u8]) -> DbResult<()>;
    fn vtab_begin(&mut self, table: Option<VirtualTableId>) -> DbResult<()>;
    fn vtab_overload_function(
        &mut self,
        original: &FuncDef,
        arity: i16,
        expr: &Expr,
    ) -> DbResult<Option<FuncDef>>;
    fn vtab_uses_all_schemas(&mut self, parse: &mut Parse<'_>) -> DbResult<()>;
    fn read_only_shadow_tables(&self) -> bool;
    fn shadow_table_name(&self, name: &[u8], database: Option<&[u8]>) -> bool;
    fn is_shadow_table_of(&self, table: TableId, name: &[u8]) -> bool;
    fn mark_all_shadow_tables_of(&mut self, table: TableId);
    fn json_vtab_register(&mut self, name: &[u8]) -> DbResult<Option<ModuleId>>;
}

flags!(PrepareFlags: u32 {
    PERSISTENT = 0x01, NO_VTAB = 0x04, FROM_DDL = 0x20,
});

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StepOutcome {
    Row,
    Done,
}

/// A borrowed read-only virtual-table cursor for a nested statement.
///
/// The host passed to source operations runs on the same connection. It allows
/// the source to read shadow or content tables without reusing this override
/// for those statements.
pub trait ScopedVtabSource {
    /// Open the cursor at VM cursor open (`xOpen`), before any `rewind`.
    ///
    /// The default is for sources that need no setup. On error the source
    /// must clean up partial setup itself; the host will not call `close`.
    fn open(&mut self, _host: &mut dyn SqlHost) -> DbResult<()> {
        Ok(())
    }

    /// Release the cursor at VM cursor close (`xClose`).
    ///
    /// The host calls this exactly once for each successful `open`, even if
    /// the cursor was never rewound. The default is for sources that need no
    /// cleanup.
    fn close(&mut self, _host: &mut dyn SqlHost) {}

    /// Position at the first row of the scan, or return [`StepOutcome::Done`].
    fn rewind(&mut self, host: &mut dyn SqlHost) -> DbResult<StepOutcome>;
    /// Advance from the current row, or return [`StepOutcome::Done`] at EOF.
    fn next(&mut self, host: &mut dyn SqlHost) -> DbResult<StepOutcome>;
    /// Read the rowid after a positioning method returned [`StepOutcome::Row`].
    fn rowid(&self) -> DbResult<i64>;

    /// Publish the current row's zero-based column in the live result context.
    fn column(
        &mut self,
        host: &mut dyn SqlHost,
        column: usize,
        ctx: &mut dyn FunctionContext,
    ) -> DbResult<()>;

    /// Dispatch a function already resolved as an overload for this cursor.
    /// `args` excludes the implicit cursor argument. Ordinary SQL functions
    /// continue to use the host's normal dispatch.
    fn call_auxiliary(
        &mut self,
        host: &mut dyn SqlHost,
        name: &[u8],
        ctx: &mut dyn FunctionContext,
        args: &[FunctionValue<'_>],
    ) -> DbResult<()>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlobMode {
    ReadOnly,
    ReadWrite,
}

/// Executes SQL and incremental BLOB I/O on the calling connection, in its
/// current transaction. Statement and BLOB IDs belong to the connection that
/// issued them. Errors retain their extended SQLite codes and diagnostics.
///
/// This port complements [`VirtualTableHost`], which still owns virtual-table
/// registration and lifecycle hooks.
pub trait SqlHost {
    /// Prepares the first statement in `sql`, or returns `None` if there is no
    /// statement. [`PrepareFlags::PERSISTENT`] hints at reuse,
    /// [`PrepareFlags::FROM_DDL`] applies schema-origin security checks, and
    /// [`PrepareFlags::NO_VTAB`] forbids virtual-table access.
    fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>>;
    /// Binds a value at a one-based SQLite parameter index.
    fn bind(
        &mut self,
        statement: StatementId,
        parameter: VariableNumber,
        value: &Value,
    ) -> DbResult<()>;
    fn step(&mut self, statement: StatementId) -> DbResult<StepOutcome>;

    /// Step a nested read-only statement with the borrowed source for `table`.
    ///
    /// Substitute the source only for the scan of that exact virtual-table
    /// instance in `statement`, not for other instances or reentrant SQL. If
    /// the statement does not target this instance, return an error.
    /// Preserve normal authorization (including on reprepare), tracing and
    /// row access. Column and auxiliary callbacks use the engine's live
    /// [`FunctionContext`], including its result limits.
    ///
    /// Call [`ScopedVtabSource::open`] when the VM opens the cursor, not on
    /// each rewind, and propagate an open error. Call [`ScopedVtabSource::close`]
    /// when that cursor is closed, including during halt or terminal error
    /// cleanup before emitting the statement's PROFILE trace event. Yielding
    /// a row or suspending for a retry is not a cursor close.
    ///
    /// The host must not retain the source after this call, even on a row or
    /// error. The caller lends the same source again when resuming the
    /// statement or finalizing it with [`Self::finalize_with_vtab_source`].
    /// Hosts without this capability return [`ResultCode::MISUSE`] rather
    /// than stepping the statement against a different source.
    fn step_with_vtab_source(
        &mut self,
        _statement: StatementId,
        _table: VirtualTableId,
        _source: &mut dyn ScopedVtabSource,
    ) -> DbResult<StepOutcome> {
        Err(DbError::new(
            ResultCode::MISUSE,
            "SQL host does not support scoped virtual-table sources",
        ))
    }

    /// Borrows a zero-based column of the current [`StepOutcome::Row`].
    ///
    /// ```
    /// use core::sqliteint::{DbResult, SqlHost, StatementId, StepOutcome};
    ///
    /// fn first_column_is_null(host: &mut dyn SqlHost, stmt: StatementId) -> DbResult<Option<bool>> {
    ///     let is_null = match host.step(stmt)? {
    ///         StepOutcome::Row => Some(host.column(stmt, 0)?.is_null()),
    ///         StepOutcome::Done => None,
    ///     };
    ///     host.reset(stmt)?;
    ///     Ok(is_null)
    /// }
    /// ```
    ///
    /// ```compile_fail,E0502
    /// use core::sqliteint::{DbResult, SqlHost, StatementId};
    ///
    /// fn stale_column(host: &mut dyn SqlHost, stmt: StatementId) -> DbResult<bool> {
    ///     let value = host.column(stmt, 0)?;
    ///     host.reset(stmt)?;
    ///     Ok(value.is_null())
    /// }
    /// ```
    fn column(&self, statement: StatementId, column: usize) -> DbResult<&Value>;

    /// Borrows the live cell of a zero-based column in the current row.
    ///
    /// Hosts with live cells should return [`crate::vdbemem::Mem::callback_value`]
    /// from the original cell without converting it, and propagate column access
    /// errors. Use [`FunctionValue::copy_cell`] to convert a copy without changing
    /// the row. The returned value cannot remain in use across a host mutation.
    ///
    /// The compatibility default returns [`ResultCode::MISUSE`]: [`Self::column`]
    /// does not preserve metadata such as cached numeric text or BLOB encoding.
    ///
    /// ```compile_fail,E0502
    /// use core::sqliteint::{DbResult, SqlHost, StatementId};
    ///
    /// fn stale_value(host: &mut dyn SqlHost, stmt: StatementId) -> DbResult<bool> {
    ///     let value = host.column_value(stmt, 0)?;
    ///     host.reset(stmt)?;
    ///     Ok(value.is_null())
    /// }
    /// ```
    fn column_value(&self, _statement: StatementId, _column: usize) -> DbResult<FunctionValue<'_>> {
        Err(DbError::new(
            ResultCode::MISUSE,
            "SQL host does not support borrowing live column values",
        ))
    }

    /// Borrows the BLOB representation of a zero-based column in the current row.
    ///
    /// Convert the live result cell in place, as in [`crate::vdbemem::Mem::value_blob`],
    /// without executing additional SQL. Preserve existing TEXT/BLOB bytes, expand
    /// implicit zero bytes, and render numbers without a byte representation as
    /// UTF-8 using the connection's current precision. Return `None` for SQL NULL
    /// (not for empty bytes) and propagate column access and conversion errors.
    ///
    /// ```compile_fail,E0499
    /// use core::sqliteint::{DbResult, SqlHost, StatementId};
    ///
    /// fn stale_blob(host: &mut dyn SqlHost, stmt: StatementId) -> DbResult<Option<&[u8]>> {
    ///     let bytes = host.column_blob(stmt, 0)?;
    ///     host.reset(stmt)?;
    ///     Ok(bytes)
    /// }
    /// ```
    fn column_blob(&mut self, statement: StatementId, column: usize) -> DbResult<Option<&[u8]>>;

    /// Borrows the UTF-8 text representation of a zero-based column in the current row.
    ///
    /// Connection hosts must override this to convert the live result cell in place
    /// with [`crate::vdbemem::Mem::value_text`] and [`Encoding::Utf8`]. This uses the
    /// cell's own encoding (including for BLOBs) and current connection settings
    /// without executing additional SQL. Return `None` for SQL NULL, not for empty
    /// text, and propagate column access and conversion errors.
    ///
    /// The compatibility default borrows only already-UTF-8 TEXT and handles NULL.
    /// It returns [`ResultCode::MISUSE`] when the column requires live conversion.
    ///
    /// ```compile_fail,E0499
    /// use core::sqliteint::{DbResult, SqlHost, StatementId};
    ///
    /// fn stale_text(host: &mut dyn SqlHost, stmt: StatementId) -> DbResult<Option<&[u8]>> {
    ///     let text = host.column_text(stmt, 0)?;
    ///     host.reset(stmt)?;
    ///     Ok(text)
    /// }
    /// ```
    fn column_text(&mut self, statement: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
        match self.column(statement, column)? {
            Value::Null | Value::NoChange => Ok(None),
            Value::Text {
                bytes,
                encoding: Encoding::Utf8,
            } => Ok(Some(bytes)),
            _ => Err(DbError::new(
                ResultCode::MISUSE,
                "SQL host does not support live column text conversion",
            )),
        }
    }

    /// Resets execution without clearing bindings and reports any execution error.
    fn reset(&mut self, statement: StatementId) -> DbResult<()>;
    /// Sets all bound parameters to SQL NULL.
    fn clear_bindings(&mut self, statement: StatementId) -> DbResult<()>;
    /// Releases the statement even when returning an error.
    fn finalize(&mut self, statement: StatementId) -> DbResult<()>;

    /// Finalizes a scoped statement with the same table and source used to step it.
    ///
    /// Hosts supporting scoped sources must implement this alongside
    /// [`Self::step_with_vtab_source`]. Reject a mismatched statement or table
    /// without invoking source callbacks. For a matching statement, close any
    /// still-open scoped cursor with [`ScopedVtabSource::close`] and release
    /// the statement even when returning an execution error. Do not close a
    /// cursor again if stepping already closed it. Do not retain the borrow.
    /// If finalizing a statement paused at a row, profile it before closing
    /// the cursor, unlike a terminal step which closes the cursor first.
    ///
    /// The compatibility default returns [`ResultCode::MISUSE`] without
    /// calling [`Self::finalize`] or modifying the statement or source.
    fn finalize_with_vtab_source(
        &mut self,
        _statement: StatementId,
        _table: VirtualTableId,
        _source: &mut dyn ScopedVtabSource,
    ) -> DbResult<()> {
        Err(DbError::new(
            ResultCode::MISUSE,
            "SQL host does not support finalizing statements with scoped virtual-table sources",
        ))
    }

    /// Returns the SQLite change count for the most recent completed DML.
    fn changes(&self) -> i64;
    fn last_insert_rowid(&self) -> i64;
    /// Allows a virtual-table sync to restore the caller's rowid after shadow-table writes.
    fn set_last_insert_rowid(&mut self, rowid: i64);

    fn blob_open(
        &mut self,
        database: &[u8],
        table: &[u8],
        column: &[u8],
        rowid: i64,
        mode: BlobMode,
    ) -> DbResult<BlobId>;
    /// Moves to another row in the same column. On failure the BLOB is
    /// aborted, but its handle must still be closed.
    fn blob_reopen(&mut self, blob: BlobId, rowid: i64) -> DbResult<()>;
    /// Returns the size in bytes, or zero for an aborted handle.
    fn blob_size(&self, blob: BlobId) -> DbResult<usize>;
    /// Reads exactly `output.len()` bytes at a byte offset; short reads are errors.
    fn blob_read(&mut self, blob: BlobId, offset: usize, output: &mut [u8]) -> DbResult<()>;
    /// Writes within the existing byte range; incremental writes cannot resize a BLOB.
    fn blob_write(&mut self, blob: BlobId, offset: usize, input: &[u8]) -> DbResult<()>;
    /// Releases the BLOB handle even when returning an error.
    fn blob_close(&mut self, blob: BlobId) -> DbResult<()>;
}

pub trait PrintfHost {
    type Argument<'a>;

    fn mprintf(&mut self, format: &[u8], args: &[Self::Argument<'_>]) -> DbResult<Vec<u8>>;
    fn vmprintf(&mut self, format: &[u8], args: &[Self::Argument<'_>]) -> DbResult<Vec<u8>>;
    fn quote_value(&mut self, acc: &mut StrAccum, value: &Value, flags: i32) -> DbResult<()>;
    fn rcstr_new(&mut self, size: usize) -> DbResult<RCStr>;
    fn rcstr_resize(&mut self, string: RCStr, size: usize) -> DbResult<RCStr>;
}

pub trait BindingNames {
    fn vlist_add(&mut self, names: &mut VList, name: &[u8], number: VariableNumber)
        -> DbResult<()>;
    fn vlist_num_to_name<'a>(&self, names: &'a VList, number: VariableNumber) -> Option<&'a [u8]>;
    fn vlist_name_to_num(&self, names: &VList, name: &[u8]) -> Option<VariableNumber>;
    fn vdbe_parameter_index(&self, statement: StatementId, name: &[u8]) -> Option<VariableNumber>;
}

pub trait FunctionProviders {
    fn register_builtin_functions(&mut self, builtins: &mut FuncDefHash) -> DbResult<()>;
    fn register_datetime_functions(&mut self, builtins: &mut FuncDefHash) -> DbResult<()>;
    fn register_json_functions(&mut self, builtins: &mut FuncDefHash) -> DbResult<()>;
    fn register_per_connection_builtin_functions(&mut self) -> DbResult<()>;
    fn register_like_functions(&mut self, case_sensitive: bool) -> DbResult<()>;
    fn is_like_function(&self, expression: &Expr) -> Option<LikeFunction>;
    fn stmt_current_time(&mut self) -> DbResult<i64>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LikeFunction {
    pub any: u8,
    pub one: u8,
    pub set: Option<u8>,
    pub escape: Option<u8>,
    pub case_insensitive: bool,
}

pub trait JournalHost {
    type Journal;
    type VfsId;

    fn journal_open(
        &mut self,
        vfs: Self::VfsId,
        filename: Option<&[u8]>,
        flags: u32,
        spill: i32,
    ) -> DbResult<Self::Journal>;
    fn journal_size(&self, vfs: Self::VfsId) -> usize;
    fn is_journal_in_memory(&self, journal: &Self::Journal) -> bool;
    fn mem_journal_open(&mut self) -> Self::Journal;
    fn journal_mode_name(&self, mode: i32) -> Option<&'static [u8]>;
    fn memdb_init(&mut self) -> DbResult<()>;
    fn is_memdb(&self, vfs: Self::VfsId) -> bool;
}

pub trait BackupObserver {
    fn restart(&mut self);
    fn update(&mut self, page: u32, data: &[u8]) -> DbResult<()>;
}

pub trait ConstraintCompiler {
    type ConstraintInput;
    type IndexKeyInput;
    type IndexOpenInput;
    type RowDeleteInput;
    type InsertionInput;

    fn generate_row_delete(
        &mut self,
        parse: &mut Parse<'_>,
        row: Self::RowDeleteInput,
    ) -> DbResult<()>;
    fn generate_row_index_delete(
        &mut self,
        parse: &mut Parse<'_>,
        table: TableId,
        data: CursorId,
        index: CursorId,
        registers: Option<&mut [Register]>,
        excluded_index: Option<CursorId>,
    ) -> DbResult<()>;
    fn generate_index_key(
        &mut self,
        parse: &mut Parse<'_>,
        input: Self::IndexKeyInput,
    ) -> DbResult<Register>;
    fn resolve_part_idx_label(&mut self, parse: &mut Parse<'_>, pc: Pc);
    fn expr_references_updated_column(&self, expr: &Expr, columns: &[bool], rowid: bool) -> bool;
    fn generate_constraint_checks(
        &mut self,
        parse: &mut Parse<'_>,
        input: Self::ConstraintInput,
    ) -> DbResult<()>;
    fn complete_insertion(
        &mut self,
        parse: &mut Parse<'_>,
        input: Self::InsertionInput,
    ) -> DbResult<()>;
    fn open_table_and_indices(
        &mut self,
        parse: &mut Parse<'_>,
        input: Self::IndexOpenInput,
    ) -> DbResult<(CursorId, Option<CursorId>)>;
    fn halt_constraint(
        &mut self,
        parse: &mut Parse<'_>,
        code: ResultCode,
        on_error: ConflictAction,
        message: &[u8],
        flags: i8,
        kind: u8,
    ) -> DbResult<()>;
    fn unique_constraint(
        &mut self,
        parse: &mut Parse<'_>,
        on_error: ConflictAction,
        index: &Index,
    ) -> DbResult<()>;
    fn rowid_constraint(
        &mut self,
        parse: &mut Parse<'_>,
        on_error: ConflictAction,
        table: &Table,
    ) -> DbResult<()>;
    fn column_default(&mut self, table: &Table, column: i32, register: Register) -> DbResult<()>;
}

pub trait KeyOperations {
    fn key_info_alloc(&mut self, key_fields: u16, extra_fields: u16) -> DbResult<KeyInfo>;
    fn key_info_of_index(
        &mut self,
        parse: &mut Parse<'_>,
        index: &mut Index,
        installed: bool,
    ) -> DbResult<KeyInfo>;
    fn key_info_from_expr_list(
        &mut self,
        parse: &mut Parse<'_>,
        list: &ExprList,
        skip: usize,
        extra: u16,
    ) -> DbResult<KeyInfo>;
    fn has_explicit_nulls(&mut self, parse: &mut Parse<'_>, list: &ExprList) -> DbResult<bool>;
    fn root_page_moved(&mut self, db: DbId, from: u32, to: u32);
    fn find_in_index(
        &mut self,
        parse: &mut Parse<'_>,
        expr: &mut Expr,
        flags: InIndexFlags,
        null_register: Option<&mut Option<Register>>,
        map: Option<&mut [usize]>,
        cursor: Option<&mut Option<CursorId>>,
    ) -> DbResult<InIndex>;
}

/// Permit unlinking schema-indexed objects before their Rust storage is dropped.
pub trait SchemaObjectLifecycle {
    fn delete_table(&mut self, table: TableId);
    fn free_index(&mut self, index: IndexId);
    fn delete_trigger(&mut self, trigger: TriggerId);
    fn preferred_table_name<'a>(&self, name: &'a [u8]) -> &'a [u8];
    fn two_part_name<'sql>(
        &mut self,
        parse: &mut Parse<'sql>,
        first: Token<'sql>,
        second: Option<Token<'sql>>,
    ) -> DbResult<(DbId, Token<'sql>)>;
    fn column_index(&self, table: &Table, name: &[u8]) -> Option<u16>;
}

pub trait ParserLifecycle {
    fn parse_object_init<'sql>(&mut self) -> Parse<'sql>;
    fn parse_object_reset(&mut self, parse: &mut Parse<'_>);
    fn parser_add_cleanup(&mut self, parse: &mut Parse<'_>, cleanup: ParseCleanup) -> DbResult<()>;
    fn nested_parse(&mut self, parse: &mut Parse<'_>, sql: &[u8]) -> DbResult<()>;
    fn parse_is_toplevel(&self, parse: &Parse<'_>) -> bool;
    fn get_vdbe(&mut self, parse: &mut Parse<'_>) -> DbResult<StatementId>;
    fn expr_list_check_length(
        &mut self,
        parse: &mut Parse<'_>,
        list: &ExprList,
        kind: &[u8],
    ) -> DbResult<()>;
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::sync::atomic::AtomicUsize;

    #[test]
    fn legacy_sql_host_does_not_emulate_scoped_sources_or_live_columns() {
        struct LegacyHost(DbResult<Value>);

        impl SqlHost for LegacyHost {
            fn prepare(&mut self, _: &[u8], _: PrepareFlags) -> DbResult<Option<StatementId>> {
                unreachable!()
            }
            fn bind(&mut self, _: StatementId, _: VariableNumber, _: &Value) -> DbResult<()> {
                unreachable!()
            }
            fn step(&mut self, _: StatementId) -> DbResult<StepOutcome> {
                unreachable!()
            }
            fn column(&self, statement: StatementId, column: usize) -> DbResult<&Value> {
                assert_eq!((statement, column), (StatementId(1), 2));
                self.0.as_ref().map_err(Clone::clone)
            }
            fn column_blob(&mut self, _: StatementId, _: usize) -> DbResult<Option<&[u8]>> {
                unreachable!()
            }
            fn reset(&mut self, _: StatementId) -> DbResult<()> {
                unreachable!()
            }
            fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
                unreachable!()
            }
            fn finalize(&mut self, _: StatementId) -> DbResult<()> {
                unreachable!()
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
                _: i64,
                _: BlobMode,
            ) -> DbResult<BlobId> {
                unreachable!()
            }
            fn blob_reopen(&mut self, _: BlobId, _: i64) -> DbResult<()> {
                unreachable!()
            }
            fn blob_size(&self, _: BlobId) -> DbResult<usize> {
                unreachable!()
            }
            fn blob_read(&mut self, _: BlobId, _: usize, _: &mut [u8]) -> DbResult<()> {
                unreachable!()
            }
            fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
                unreachable!()
            }
            fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
                unreachable!()
            }
        }

        struct UnusedSource;

        impl ScopedVtabSource for UnusedSource {
            fn rewind(&mut self, _: &mut dyn SqlHost) -> DbResult<StepOutcome> {
                unreachable!()
            }
            fn next(&mut self, _: &mut dyn SqlHost) -> DbResult<StepOutcome> {
                unreachable!()
            }
            fn rowid(&self) -> DbResult<i64> {
                unreachable!()
            }
            fn column(
                &mut self,
                _: &mut dyn SqlHost,
                _: usize,
                _: &mut dyn FunctionContext,
            ) -> DbResult<()> {
                unreachable!()
            }
            fn call_auxiliary(
                &mut self,
                _: &mut dyn SqlHost,
                _: &[u8],
                _: &mut dyn FunctionContext,
                _: &[FunctionValue<'_>],
            ) -> DbResult<()> {
                unreachable!()
            }
        }

        let statement = StatementId(1);
        let table = VirtualTableId(2);
        let mut host = LegacyHost(Ok(Value::Null));
        let host: &mut dyn SqlHost = &mut host;
        let source: &mut dyn ScopedVtabSource = &mut UnusedSource;
        source.open(host).unwrap();
        source.close(host);
        assert_eq!(
            host.step_with_vtab_source(statement, table, source)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
        assert_eq!(
            host.finalize_with_vtab_source(statement, table, source)
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );

        for (value, expected) in [
            (Value::Null, None),
            (
                Value::Text {
                    bytes: Vec::new(),
                    encoding: Encoding::Utf8,
                },
                Some(b"".as_slice()),
            ),
            (
                Value::Text {
                    bytes: b"a\0\xff".to_vec(),
                    encoding: Encoding::Utf8,
                },
                Some(b"a\0\xff".as_slice()),
            ),
        ] {
            let mut host = LegacyHost(Ok(value));
            let host: &mut dyn SqlHost = &mut host;
            assert_eq!(host.column_text(statement, 2).unwrap(), expected);
        }

        let mut host = LegacyHost(Ok(Value::Blob(vec![b'A', 0])));
        assert_eq!(
            host.column_text(statement, 2).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            host.column_value(statement, 2).err().unwrap().code,
            ResultCode::MISUSE
        );
        let error = DbError::new(ResultCode::RANGE, "column index out of bounds");
        host.0 = Err(error.clone());
        assert_eq!(host.column_text(statement, 2), Err(error));
    }

    fn scalar(name: &[u8], arity: i16, destructor: Option<Arc<FuncDestructor>>) -> FuncDef {
        FuncDef {
            name: Arc::from(name),
            arity,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Scalar(Arc::new(|ctx, _| {
                ctx.set_result(Value::Integer(1));
            })),
            destructor,
        }
    }

    #[test]
    fn statement_aux_data_releases_owned_values_on_replacement_and_cleanup() {
        let released = Arc::new(Mutex::new(Vec::new()));
        let tracked = |id| {
            let released = Arc::clone(&released);
            Box::new(FuncDestructor::new(move || {
                released.lock().unwrap().push(id);
            }))
        };
        let mut store = StatementAuxDataStore::default();
        store.insert(-1, tracked(1)).unwrap();
        store.insert(-2, tracked(2)).unwrap();
        assert_eq!(
            store.insert(0, tracked(0)).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(released.lock().unwrap().as_slice(), &[0]);
        store.insert(-1, tracked(3)).unwrap();
        assert_eq!(released.lock().unwrap().as_slice(), &[0, 1]);

        store.clear();
        assert_eq!(released.lock().unwrap().as_slice(), &[0, 1, 2, 3]);
        store.insert(-1, tracked(4)).unwrap();
        drop(store);
        assert_eq!(released.lock().unwrap().as_slice(), &[0, 1, 2, 3, 4]);
    }

    #[test]
    fn argument_aux_data_retains_only_masked_indices_and_releases_in_order() {
        let released = Arc::new(Mutex::new(Vec::new()));
        let tracked = |id| {
            let released = Arc::clone(&released);
            Box::new(FuncDestructor::new(move || {
                released.lock().unwrap().push(id);
            }))
        };
        let mut store = ArgumentAuxDataStore::default();
        for index in [0, 32, 31, 1] {
            store.insert(index, tracked(index)).unwrap();
        }
        store.insert(0, tracked(100)).unwrap();
        assert_eq!(*released.lock().unwrap(), [0]);

        store.retain_mask((1 << 31) | 1);
        for index in [0, 31] {
            assert!(store.get_mut(index).is_some());
        }
        for index in [1, 32] {
            assert!(store.get_mut(index).is_none());
        }
        assert_eq!(*released.lock().unwrap(), [0, 1, 32]);
        drop(store);
        assert_eq!(*released.lock().unwrap(), [0, 1, 32, 31, 100]);
    }

    #[test]
    fn function_delete_blocks_only_the_exact_overload_and_preserves_a_tombstone() {
        let builtins = FuncDefHash::default();
        let mut registry = FunctionRegistry::default();
        let drops = Arc::new(AtomicUsize::new(0));
        let seen = Arc::clone(&drops);
        let destructor = Arc::new(FuncDestructor::new(move || {
            seen.fetch_add(1, AtomicOrdering::Relaxed);
        }));
        let utf8 = FunctionEncoding::One(Encoding::Utf8);
        let register = |registry: &mut FunctionRegistry, def, encodings| {
            registry.create_func(&builtins, def, encodings, false, false, || {
                panic!("new overload must not expire statements")
            })
        };
        register(&mut registry, scalar(b"fn", -1, None), utf8).unwrap();
        register(
            &mut registry,
            scalar(b"fn", 1, Some(destructor)),
            FunctionEncoding::Any,
        )
        .unwrap();

        let disabled = |arity| FuncDef::disabled(Arc::from(&b"FN"[..]), arity, Encoding::Utf8);
        let expirations = Cell::new(0);
        let expire = || expirations.set(expirations.get() + 1);
        let busy = registry
            .create_func(&builtins, disabled(1), utf8, true, false, expire)
            .unwrap_err();
        assert_eq!(busy.code, ResultCode::BUSY);
        assert_eq!(expirations.get(), 0);
        assert_eq!(drops.load(AtomicOrdering::Relaxed), 0);

        registry
            .create_func(&builtins, disabled(2), utf8, true, false, expire)
            .unwrap();
        assert_eq!(expirations.get(), 0);
        assert_eq!(
            registry
                .find_function(&builtins, b"fn", 2, Encoding::Utf8, false)
                .callable()
                .unwrap()
                .arity,
            -1
        );

        registry
            .create_func(&builtins, disabled(1), utf8, false, false, expire)
            .unwrap();
        assert_eq!(expirations.get(), 1);
        assert!(matches!(
            registry.find_function(&builtins, b"fn", 1, Encoding::Utf8, false),
            FunctionResolution::Disabled(_)
        ));
        assert!(matches!(
            registry.find_function(&builtins, b"unknown", 1, Encoding::Utf8, false),
            FunctionResolution::Missing
        ));
        assert!(registry
            .find_function(&builtins, b"fn", 1, Encoding::Utf16Le, false)
            .callable()
            .is_some());
        assert_eq!(drops.load(AtomicOrdering::Relaxed), 0);

        registry
            .create_func(
                &builtins,
                disabled(1),
                FunctionEncoding::Any,
                false,
                false,
                expire,
            )
            .unwrap();
        assert_eq!(expirations.get(), 3);
        assert_eq!(drops.load(AtomicOrdering::Relaxed), 1);
    }

    #[test]
    fn function_introspection_keeps_one_folded_name_across_replacement_and_encodings() {
        let builtins = FuncDefHash::default();
        let mut registry = FunctionRegistry::default();
        registry
            .create_func(
                &builtins,
                scalar(b"MiXeD\xff", 1, None),
                FunctionEncoding::Any,
                false,
                false,
                || panic!("a new function cannot expire statements"),
            )
            .unwrap();
        let name = Arc::clone(&registry.application_functions().next().unwrap().name);
        assert_eq!(&*name, b"mixed\xff");

        let expired = Cell::new(false);
        registry
            .create_func(
                &builtins,
                scalar(b"MIXED\xff", 1, None),
                FunctionEncoding::One(Encoding::Utf8),
                false,
                false,
                || expired.set(true),
            )
            .unwrap();
        assert!(expired.get());
        assert_eq!(registry.application_functions().count(), 3);
        assert!(registry
            .application_functions()
            .all(|def| Arc::ptr_eq(&name, &def.name)));
    }

    #[test]
    fn exact_application_overload_reuses_disabled_entry_without_touching_builtin() {
        let mut builtins = FuncDefHash::default();
        let mut builtin = scalar(b"mixed\xff", 1, None);
        let encoding = builtin.encoding;
        builtin.flags = encoding as u32 | SQLITE_FUNC_BUILTIN;
        builtins.insert(builtin).unwrap();

        let mut registry = FunctionRegistry::default();
        let entry = registry
            .find_or_create_exact(b"MiXeD\xff", 1, encoding)
            .unwrap();
        assert_eq!(&*entry.name, b"mixed\xff");
        assert_eq!((entry.arity, entry.encoding), (1, encoding));
        assert_eq!(entry.flags, encoding as u32);
        assert!(!entry.is_callable());
        assert!(entry.destructor.is_none());
        entry.flags |= SQLITE_FUNC_CONSTANT;

        assert!(matches!(
            registry.find_function(&builtins, b"MIXED\xff", 1, encoding, false),
            FunctionResolution::Disabled(_)
        ));
        let entry = registry
            .find_or_create_exact(b"MIXED\xff", 1, encoding)
            .unwrap();
        assert!(!entry.is_callable());
        assert_eq!(entry.flags, encoding as u32 | SQLITE_FUNC_CONSTANT);
        entry.implementation = scalar(b"", 0, None).implementation;

        let definition = |prefer_builtin| {
            registry
                .find_function(&builtins, b"mixed\xff", 1, encoding, prefer_builtin)
                .callable()
                .unwrap()
        };
        assert_eq!(
            definition(false).flags,
            encoding as u32 | SQLITE_FUNC_CONSTANT
        );
        assert_eq!(
            definition(true).flags,
            encoding as u32 | SQLITE_FUNC_BUILTIN
        );
    }

    #[test]
    fn exact_application_overload_is_inserted_ahead_of_arity_and_encoding_fallbacks() {
        let builtins = FuncDefHash::default();
        let mut registry = FunctionRegistry::default();
        let name = b"fn";
        for (arity, encoding) in [(-1, Encoding::Utf16Be), (1, Encoding::Utf16Le)] {
            registry
                .create_func(
                    &builtins,
                    scalar(name, arity, None),
                    FunctionEncoding::One(encoding),
                    false,
                    false,
                    || panic!("a new overload cannot expire statements"),
                )
                .unwrap();
        }

        let entry = registry
            .find_or_create_exact(name, 1, Encoding::Utf16Be)
            .unwrap();
        assert!(!entry.is_callable());
        entry.implementation = scalar(name, 1, None).implementation;
        let name_only = registry
            .find_function(&builtins, name, -2, Encoding::Utf8, false)
            .callable()
            .unwrap();
        assert_eq!(
            (name_only.arity, name_only.encoding),
            (1, Encoding::Utf16Be)
        );
        assert_eq!(registry.application_functions().count(), 3);
    }

    #[test]
    fn exact_application_overload_rejects_invalid_signatures() {
        let mut registry = FunctionRegistry::default();
        let long_name = [b'a'; 256];
        for (name, arity) in [
            (&b"fn"[..], -2),
            (&b"fn"[..], SQLITE_MAX_FUNCTION_ARG + 1),
            (&b"fn\0"[..], 1),
            (long_name.as_slice(), 1),
        ] {
            assert!(matches!(
                registry.find_or_create_exact(name, arity, Encoding::Utf8),
                Err(error) if error.code == ResultCode::MISUSE
            ));
        }
        assert!(registry.definitions.is_empty());
    }

    #[test]
    fn builtin_override_preserves_like_flags_without_bypassing_statement_invalidation() {
        let mut builtins = FuncDefHash::default();
        let mut builtin = scalar(b"like", 2, None);
        let utf8_flag = u32::from(Encoding::Utf8 as u8);
        let builtin_flags =
            utf8_flag | SQLITE_FUNC_BUILTIN | SQLITE_FUNC_LIKE | SQLITE_FUNC_CONSTANT;
        builtin.flags = builtin_flags;
        builtins.insert(builtin).unwrap();
        let override_def = |flags| {
            let mut def = scalar(b"LIKE", 2, None);
            def.flags = flags | u32::from(Encoding::Utf16Be as u8);
            def
        };
        let flags = |registry: &FunctionRegistry| {
            registry
                .find_function(&builtins, b"like", 2, Encoding::Utf8, false)
                .callable()
                .unwrap()
                .flags
        };
        let mut registry = FunctionRegistry::default();
        let utf8 = FunctionEncoding::One(Encoding::Utf8);
        let case_sensitive = SQLITE_FUNC_LIKE | SQLITE_FUNC_CASE;
        let expirations = Cell::new(0);
        let expire = || expirations.set(expirations.get() + 1);

        assert_eq!(
            registry
                .create_builtin_override(
                    &builtins,
                    override_def(case_sensitive),
                    utf8,
                    true,
                    false,
                    expire
                )
                .unwrap_err()
                .code,
            ResultCode::BUSY
        );
        assert_eq!(expirations.get(), 0);
        assert_eq!(flags(&registry), builtin_flags);

        for (index, internal_flags) in [case_sensitive, SQLITE_FUNC_LIKE].into_iter().enumerate() {
            registry
                .create_builtin_override(
                    &builtins,
                    override_def(internal_flags),
                    utf8,
                    false,
                    false,
                    expire,
                )
                .unwrap();
            assert_eq!(expirations.get(), index + 1);
            assert_eq!(flags(&registry), utf8_flag | internal_flags);
        }

        registry
            .create_func(
                &builtins,
                override_def(case_sensitive),
                utf8,
                false,
                false,
                expire,
            )
            .unwrap();
        assert_eq!(expirations.get(), 3);
        assert_eq!(flags(&registry), utf8_flag | SQLITE_FUNC_UNSAFE);
    }

    fn reverse_collation(name: &[u8], encoding: Encoding) -> CollSeq {
        CollSeq {
            name: name.into(),
            encoding,
            compare: Some(Box::new(|left, right| right.cmp(left))),
            aligned: false,
            destructor: None,
        }
    }

    #[test]
    fn collation_check_reloads_and_returns_a_callable_comparator() {
        let mut registry = CollationRegistry::default();
        let mut undefined = reverse_collation(b"reverse", Encoding::Utf8);
        undefined.compare = None;
        registry.register(undefined).unwrap();
        let result = registry
            .check_coll_seq(Some((b"reverse", Encoding::Utf8)), |registry, enc, name| {
                assert_eq!((enc, name), (Encoding::Utf8, &b"reverse"[..]));
                registry.register(reverse_collation(name, enc))
            })
            .unwrap()
            .unwrap();
        assert_eq!((result.compare)(b"a", b"b"), Ordering::Greater);
        let result = registry
            .check_coll_seq(Some((b"REVERSE", Encoding::Utf8)), |_, _, _| {
                panic!("registered comparator must not call the factory")
            })
            .unwrap();
        assert!(result.is_some());
    }

    #[test]
    fn collation_check_returns_alternate_encoding_or_missing_collseq() {
        let mut registry = CollationRegistry::default();
        registry
            .register(reverse_collation(b"reverse", Encoding::Utf16Le))
            .unwrap();
        registry
            .register(reverse_collation(b"reverse", Encoding::Utf16Be))
            .unwrap();
        let needed = Cell::new(0);
        let result = registry
            .get_coll_seq(b"reverse", Encoding::Utf8, |_, enc, _| {
                assert_eq!(enc, Encoding::Utf8);
                needed.set(needed.get() + 1);
                Ok(())
            })
            .unwrap();
        assert_eq!(result.encoding, Encoding::Utf16Be);
        assert_eq!((result.compare)(b"\0a", b"\0b"), Ordering::Greater);
        assert_eq!(needed.get(), 1);
        assert_eq!(
            registry
                .get_coll_seq(b"reverse", Encoding::Utf8, |_, _, _| panic!(
                    "synthesized comparator must not call the factory"
                ))
                .unwrap()
                .encoding,
            Encoding::Utf16Be
        );
        let error = registry
            .get_coll_seq(b"unknown", Encoding::Utf8, |_, _, _| Ok(()))
            .err()
            .unwrap();
        assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
        assert_eq!(
            error.message_bytes(),
            b"no such collation sequence: unknown"
        );
    }

    #[test]
    fn schema_loading_creates_unresolved_collation_without_calling_factory() {
        let mut registry = CollationRegistry::default();
        let encoding = Encoding::Utf8;
        let name = b"Custom";
        let lookup = CollationLookupMode::Existing;
        assert!(matches!(
            registry.find_coll_seq(encoding, name, lookup).unwrap(),
            CollationLookup::Absent
        ));
        let slot = registry
            .locate_coll_seq(encoding, name, SchemaLoadState::Loading, |_, _, _| {
                panic!("schema loading must not call the factory")
            })
            .unwrap();
        assert!(matches!(
            slot,
            CollationLookup::Unresolved {
                name: b"Custom",
                encoding: Encoding::Utf8
            }
        ));
        assert!(matches!(
            registry
                .find_coll_seq(Encoding::Utf16Le, b"CUSTOM", lookup)
                .unwrap(),
            CollationLookup::Unresolved {
                name: b"Custom",
                encoding: Encoding::Utf16Le
            }
        ));

        let first_use = registry
            .locate_coll_seq(
                encoding,
                b"custom",
                SchemaLoadState::Idle,
                |registry, enc, requested| {
                    assert_eq!((enc, requested), (encoding, &b"custom"[..]));
                    registry.register(reverse_collation(requested, enc))
                },
            )
            .unwrap();
        let CollationLookup::Callable(first_use) = first_use else {
            panic!("factory should have resolved the schema slot");
        };
        assert_eq!(first_use.name, name);
        assert_eq!((first_use.compare)(b"a", b"b"), Ordering::Greater);
    }

    #[test]
    fn missing_collation_reports_original_identifier_bytes() {
        let mut registry = CollationRegistry::default();
        let name = b"unknown\xffcollation";
        assert!(matches!(
            registry
                .locate_coll_seq(
                    Encoding::Utf8,
                    name,
                    SchemaLoadState::StrictAlterReload,
                    |_, _, _| { panic!("ALTER schema reload must not call the factory") }
                )
                .unwrap(),
            CollationLookup::Unresolved { .. }
        ));
        let error = registry
            .get_coll_seq(name, Encoding::Utf8, |_, _, requested| {
                assert_eq!(requested, name);
                Ok(())
            })
            .err()
            .unwrap();
        assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
        assert_eq!(
            error.message_bytes(),
            b"no such collation sequence: unknown\xffcollation"
        );
    }

    #[test]
    fn unresolved_collation_destructor_is_close_only_until_replaced_or_synthesized() {
        let calls = Arc::new(Mutex::new(Vec::new()));
        let mut registry = CollationRegistry::default();
        for name in [b"overwrite".as_slice(), b"synthesize", b"close"] {
            let calls = calls.clone();
            let mut slot = reverse_collation(name, Encoding::Utf8);
            slot.compare = None;
            slot.destructor = Some(Box::new(move || calls.lock().unwrap().push(name)));
            registry.register(slot).unwrap();
        }
        registry
            .register(reverse_collation(b"overwrite", Encoding::Utf8))
            .unwrap();
        registry
            .register(reverse_collation(b"synthesize", Encoding::Utf16Le))
            .unwrap();
        assert_eq!(
            registry
                .get_coll_seq(b"synthesize", Encoding::Utf8, |_, _, _| Ok(()))
                .unwrap()
                .encoding,
            Encoding::Utf16Le
        );
        assert!(calls.lock().unwrap().is_empty());
        drop(registry);
        assert_eq!(*calls.lock().unwrap(), [b"close".as_slice()]);
    }

    fn index_with_collations(collations: Vec<KeyCollation>) -> Index {
        let count = collations.len();
        Index {
            name: b"index".as_slice().into(),
            columns: (0..count as u16).map(IndexedColumn::Column).collect(),
            row_estimates: Vec::new(),
            table: TableId(0),
            affinities: vec![Affinity::Text; count],
            schema: SchemaId(0),
            sort_orders: vec![SortFlags::default(); count],
            collations,
            predicate: None,
            expressions: ExprList::default(),
            root: SchemaRoot::Unassigned,
            row_size_estimate: 0,
            key_columns: count as u16,
            on_error: ConflictAction::None,
            kind: IndexKind::Application,
            unordered: false,
            unique_not_null: false,
            resized: false,
            covering: false,
            no_skip_scan: false,
            has_stat1: false,
            no_query: false,
            ascending_key_bug: false,
            has_virtual_column: false,
            has_expression: false,
            not_indexed_columns: 0,
        }
    }

    #[test]
    fn only_explicit_binary_index_collation_uses_a_registered_binary_comparator() {
        let enc = Encoding::Utf8;
        let mut registry = CollationRegistry::default();
        registry
            .register(reverse_collation(b"BINARY", enc))
            .unwrap();
        let mut index = index_with_collations(vec![
            KeyCollation::IntrinsicBinary,
            KeyCollation::Named(b"BINARY".as_slice().into()),
        ]);
        let KeyInfo::Index { fields, .. } = index
            .build_key_info(true, enc, &mut registry, |_, _, _| unreachable!())
            .unwrap()
        else {
            panic!("expected index key")
        };
        let compare = |field: &KeyField, registry: &mut CollationRegistry| {
            field
                .collation
                .resolve(registry, enc, |_, _, _| unreachable!())
                .unwrap()
                .map_or_else(|| b"a".cmp(b"b"), |sequence| (sequence.compare)(b"a", b"b"))
        };
        assert_eq!(compare(&fields[0], &mut registry), Ordering::Less);
        assert_eq!(compare(&fields[1], &mut registry), Ordering::Greater);
    }

    #[test]
    fn missing_index_collation_deactivates_only_an_installed_index_until_reload() {
        let enc = Encoding::Utf8;
        let mut registry = CollationRegistry::default();
        let create = || index_with_collations(vec![KeyCollation::Named(b"new".as_slice().into())]);
        let mut transient = create();
        let mut installed = create();
        for (index, in_schema, expected) in [
            (&mut transient, false, ResultCode::ERROR_MISSING_COLLSEQ),
            (&mut installed, true, ResultCode::ERROR_RETRY),
        ] {
            assert_eq!(
                index
                    .build_key_info(in_schema, enc, &mut registry, |_, _, _| Ok(()))
                    .unwrap_err()
                    .code,
                expected
            );
            assert_eq!(index.no_query, in_schema);
        }
        assert_eq!(
            installed
                .build_key_info(true, enc, &mut registry, |_, _, _| Ok(()))
                .unwrap_err()
                .code,
            ResultCode::ERROR_MISSING_COLLSEQ
        );
        registry.register(reverse_collation(b"new", enc)).unwrap();
        installed
            .build_key_info(true, enc, &mut registry, |_, _, _| unreachable!())
            .unwrap();
        assert!(installed.no_query);
        let mut reloaded = create();
        reloaded
            .build_key_info(true, enc, &mut registry, |_, _, _| unreachable!())
            .unwrap();
        assert!(!reloaded.no_query);
    }

    #[test]
    fn missing_index_collation_does_not_skip_later_collation_requests() {
        let enc = Encoding::Utf8;
        let mut registry = CollationRegistry::default();
        let names = [b"first".as_slice(), b"supplied", b"last"];
        let mut index =
            index_with_collations(names.map(|name| KeyCollation::Named(name.into())).into());
        let mut requested = Vec::new();
        let error = index
            .build_key_info(true, enc, &mut registry, |registry, enc, name| {
                requested.push(name.to_vec());
                if name == b"supplied" {
                    registry.register(reverse_collation(name, enc))?;
                }
                Ok(())
            })
            .unwrap_err();
        assert_eq!(requested, names);
        assert_eq!(error.code, ResultCode::ERROR_RETRY);
        assert_eq!(error.message_bytes(), b"no such collation sequence: last");
        assert!(index.no_query);
        let supplied = registry
            .get_coll_seq(b"supplied", enc, |_, _, _| unreachable!())
            .unwrap();
        assert_eq!((supplied.compare)(b"a", b"b"), Ordering::Greater);
    }

    #[test]
    fn invalid_authorizer_result_is_a_parser_error_for_select_and_column_read() {
        let hooks = ConnectionHooks {
            authorizer: Some(Arc::new(|request| {
                let raw_callback_result = if request.detail1 == Some(b"denied") {
                    1
                } else {
                    42
                };
                AuthorizerDecision::try_from(raw_callback_result)
            })),
            ..ConnectionHooks::default()
        };
        let mut parse = Parse::default();
        for (action, detail) in [(21, None), (20, Some(&b"table"[..]))] {
            let request = AuthorizerRequest {
                action,
                detail1: detail,
                detail2: None,
                database: None,
                context: None,
            };
            let error = hooks.authorize(&mut parse, request).unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert_eq!(error.message_bytes(), b"authorizer malfunction");
            assert_eq!(parse.error.as_ref(), Some(&error));
        }
        assert_eq!(parse.errors, 2);
    }

    #[test]
    fn preupdate_callback_can_retain_values_across_old_and_new_row_reads() {
        struct Rows {
            old: [Value; 2],
            new: [Value; 2],
        }
        impl PreUpdateValues for Rows {
            fn old(&self, column: u16) -> DbResult<&Value> {
                Ok(&self.old[usize::from(column)])
            }
            fn new_value(&self, column: u16) -> DbResult<&Value> {
                self.new
                    .get(usize::from(column))
                    .ok_or_else(|| DbError::new(ResultCode::RANGE, "column out of range"))
            }
        }
        let text = Value::Text {
            bytes: b"a\0\0\0b\0".to_vec(),
            encoding: Encoding::Utf16Le,
        };
        let rows = Rows {
            old: [Value::Integer(1), text.clone()],
            new: [Value::Integer(2), text.clone()],
        };
        let callback = |event: PreUpdate<'_>| {
            let old = event.values.old(0)?;
            let new = event.values.new_value(0)?;
            let other_old = event.values.old(1)?;
            let other_new = event.values.new_value(1)?;
            let mut new_cell = event.values.new_cell(1)?;
            assert_eq!(new_cell.value_text(Encoding::Utf8)?, Some(&b"a\0b"[..]));
            assert_eq!((old, new), (&Value::Integer(1), &Value::Integer(2)));
            assert_eq!(other_old, other_new);
            assert_eq!(other_new, &text);
            assert_eq!(
                event.values.new_cell(event.column_count).err(),
                event.values.new_value(event.column_count).err()
            );
            Ok::<_, DbError>(())
        };
        callback(PreUpdate {
            op: ChangeOp::Update,
            database: b"main",
            table: b"table",
            old_rowid: Some(1),
            new_rowid: Some(1),
            column_count: 2,
            trigger_depth: 0,
            blob_write_column: None,
            values: &rows,
        })
        .unwrap();
    }

    #[test]
    fn preupdate_new_cell_dispatch_preserves_binding_metadata() {
        struct BoundRow(Value, Mem<'static>);

        impl PreUpdateValues for BoundRow {
            fn old(&self, _column: u16) -> DbResult<&Value> {
                Err(DbError::new(ResultCode::MISUSE, "INSERT has no old row"))
            }

            fn new_value(&self, column: u16) -> DbResult<&Value> {
                if column == 0 {
                    Ok(&self.0)
                } else {
                    Err(DbError::new(ResultCode::RANGE, "column out of range"))
                }
            }

            fn new_cell(&self, column: u16) -> DbResult<Mem<'_>> {
                self.new_value(column)?;
                self.1.callback_value().copy_cell()
            }
        }

        let value = Value::Integer(42);
        let row = BoundRow(
            value.clone(),
            Mem::from_bound_value(value, ValueSettings::default()),
        );
        let provider: &dyn PreUpdateValues = &row;
        let cell = provider.new_cell(0).unwrap();
        assert!(cell.is_from_bind());
        assert_eq!(&cell.into_value().unwrap(), provider.new_value(0).unwrap());
    }

    #[test]
    fn collation_destructor_only_runs_for_installed_registrations() {
        let drops = Arc::new(Mutex::new(Vec::new()));
        let registration = |tag| {
            let mut sequence = reverse_collation(b"custom", Encoding::Utf8);
            let drops = Arc::clone(&drops);
            sequence.destructor = Some(Box::new(move || drops.lock().unwrap().push(tag)));
            sequence
        };
        let mut registry = CollationRegistry::default();
        let error = registry.register_with(registration("rejected"), |registry, name| {
            registry.families.slots.try_reserve(usize::MAX)?;
            registry.ensure_family(name)
        });
        assert_eq!(error.unwrap_err().code, ResultCode::NOMEM);
        assert!(drops.lock().unwrap().is_empty());
        assert!(matches!(
            registry
                .find_coll_seq(Encoding::Utf8, b"custom", CollationLookupMode::Existing)
                .unwrap(),
            CollationLookup::Absent
        ));

        registry.register(registration("original")).unwrap();
        assert!(drops.lock().unwrap().is_empty());
        registry.register(registration("replacement")).unwrap();
        assert_eq!(*drops.lock().unwrap(), ["original"]);
        drop(registry);
        assert_eq!(*drops.lock().unwrap(), ["original", "replacement"]);
    }

    #[test]
    fn fk_child_self_reference_and_parent_cascade_require_old_row_removal() {
        assert_eq!(
            FkRequirement::for_child_update(true),
            FkRequirement::CheckAfterRemovingOldRow
        );
        assert_eq!(FkRequirement::for_child_update(false), FkRequirement::Check);
        assert_eq!(
            FkRequirement::for_parent_update(false, ConflictAction::Cascade, false),
            FkRequirement::CheckAfterRemovingOldRow
        );
        assert_eq!(
            FkRequirement::for_parent_update(false, ConflictAction::Cascade, true),
            FkRequirement::Check
        );
        assert_eq!(
            FkRequirement::for_parent_update(true, ConflictAction::None, true),
            FkRequirement::CheckAfterRemovingOldRow
        );
    }

    #[test]
    fn full_checkpoint_fallback_keeps_counts_after_busy_handler_declines() {
        let attempts = Arc::new(Mutex::new(Vec::new()));
        let calls = Arc::clone(&attempts);
        let mut handler = BusyHandler::new(Some(Box::new(move |count| {
            calls.lock().unwrap().push(count);
            false
        })));
        let requested = CheckpointMode::Full;
        let effective = if handler.invoke() {
            requested
        } else {
            CheckpointMode::Passive
        };
        let frame_counts = CheckpointFrames {
            log: 9,
            backfilled: 4,
        };
        let outcome = CheckpointOutcome::after_backfill(requested, effective, false, frame_counts);
        assert_eq!(outcome.status(), ResultCode::BUSY);
        assert_eq!(outcome.frames(), Some(frame_counts));
        assert_eq!(CheckpointOutcome::Busy(None).frames(), None);
        assert!(!handler.invoke());
        assert_eq!(*attempts.lock().unwrap(), [0]);
    }

    #[test]
    fn correlated_lookup_marks_the_original_outer_source_and_all_intervening_scopes() {
        let nested = Select {
            flags: SelectFlags::NESTED_FROM,
            result: ExprList(
                (0..66)
                    .map(|_| ExprListItem {
                        expr: Expr::new(ExprOp::Column, ExprOrigin::Offset(0)),
                        name: None,
                        name_kind: ExprNameKind::Table,
                        sort_flags: SortFlags::default(),
                        done: false,
                        reusable: false,
                        sorter_ref: false,
                        explicit_nulls_order: false,
                        used: false,
                        using_term: false,
                        star_name: false,
                        no_expand: false,
                        reference: ExprListRef::OrderBy {
                            result_column: 0,
                            alias: 0,
                        },
                    })
                    .collect(),
            ),
            ..Select::default()
        };
        let mut outer_sources = SrcList(vec![SrcItem {
            binding: SourceBinding::Subquery(Subquery {
                select: Box::new(nested),
                materialize_entry: None,
                return_register: None,
                result_register: None,
            }),
            ..SrcItem::default()
        }]);
        let mut local_sources = SrcList(vec![SrcItem::default()]);
        {
            let mut scopes = ResolverScopes::default();
            let outer_list = scopes.add_sources(&mut outer_sources).unwrap();
            let inner_list = scopes.add_sources(&mut local_sources).unwrap();
            let root = scopes.push(NameContext::new(None, None)).unwrap();
            let outer = scopes
                .push(NameContext::new(Some(outer_list), Some(root)))
                .unwrap();
            let middle = scopes.push(NameContext::new(None, Some(outer))).unwrap();
            let inner = scopes
                .push(NameContext::new(Some(inner_list), Some(middle)))
                .unwrap();

            assert_eq!(
                scopes
                    .record_reference(inner, outer, Some((0, SourceUse::column(66))))
                    .unwrap_err()
                    .code,
                ResultCode::INTERNAL
            );
            scopes
                .record_reference(inner, outer, Some((0, SourceUse::column(64))))
                .unwrap();
            scopes
                .record_reference(inner, outer, Some((0, SourceUse::Rowid)))
                .unwrap();
            for scope in [inner, middle, outer] {
                assert_eq!(scopes.context(scope).references, 2);
            }
            assert_eq!(scopes.context(root).references, 0);
        }
        assert_eq!(outer_sources.0[0].col_used, TOPBIT);
        assert!(outer_sources.0[0].rowid_used);
        let SourceBinding::Subquery(nested) = &outer_sources.0[0].binding else {
            panic!("expected a nested FROM");
        };
        assert!(nested
            .select
            .result
            .0
            .iter()
            .enumerate()
            .all(|(index, item)| item.used == (index == 64)));
        assert_eq!(local_sources.0[0].col_used, 0);
        assert!(!local_sources.0[0].rowid_used);
    }

    #[test]
    fn rename_bookkeeping_rewrites_quoted_foreign_key_name_slots_by_identity() {
        let mut tokens = RenameTokens::default();
        let column = RenameTarget::ColumnName {
            table: TableId(1),
            column: 0,
        };
        let fk = RenameTarget::ForeignKeyColumn {
            key: ForeignKeyId(1),
            column: 0,
        };
        let list = RenameTarget::Identifier {
            list: IdListId(1),
            item: 0,
        };
        let decl = Token {
            bytes: b"\"old column\"",
            offset: 19,
        };
        let reference = Token {
            bytes: b"[old column]",
            offset: 59,
        };
        let parsed_identifier = tokens.map(list, reference).unwrap();
        tokens.map(column, decl).unwrap();
        tokens.remap(parsed_identifier, fk);
        assert_eq!(tokens.lookup(list), None);
        assert_eq!(tokens.lookup(column), Some(decl));
        assert_eq!(tokens.unmap(fk), Some(reference));
        assert_eq!(tokens.lookup(fk), None);
        assert_eq!(tokens.unmap(column), Some(decl));
    }

    #[test]
    fn worker_fault_completes_inline_exactly_once_before_join() {
        let invocations = Arc::new(AtomicUsize::new(0));
        let observed = Arc::clone(&invocations);
        let fault: FaultHook = Arc::new(|id| {
            assert_eq!(id, 200);
            ResultCode::ERROR
        });
        let caller = thread::current().id();
        let worker = SQLiteThread::start(
            move || {
                observed.fetch_add(1, AtomicOrdering::Relaxed);
                (thread::current().id(), 42)
            },
            Some(&fault),
        );
        assert!(matches!(worker, SQLiteThread::Completed(_)));
        assert_eq!(invocations.load(AtomicOrdering::Relaxed), 1);
        assert_eq!(worker.join().unwrap(), (caller, 42));
        assert_eq!(invocations.load(AtomicOrdering::Relaxed), 1);
    }

    #[test]
    fn trigger_raise_expression_keeps_the_action_and_halt_effect() {
        for (action, effect, result) in [
            (
                RaiseAction::Rollback,
                RaiseEffect::RollbackTransaction,
                ResultCode::CONSTRAINT_TRIGGER,
            ),
            (
                RaiseAction::Abort,
                RaiseEffect::RollbackStatement,
                ResultCode::CONSTRAINT_TRIGGER,
            ),
            (
                RaiseAction::Fail,
                RaiseEffect::KeepPriorChanges,
                ResultCode::CONSTRAINT_TRIGGER,
            ),
            (RaiseAction::Ignore, RaiseEffect::Ignore, ResultCode::OK),
        ] {
            let mut expression = Expr::new(ExprOp::Raise(action), ExprOrigin::Offset(10));
            if action != RaiseAction::Ignore {
                let mut message = Expr::new(ExprOp::Token(1), ExprOrigin::Offset(20));
                message.literal = ExprLiteral::Token(Box::from(&b"trigger message"[..]));
                expression.left = Some(Box::new(message));
            }
            let codegen_action = expression.raise_action().unwrap();
            assert_eq!(codegen_action.effect(), effect);
            assert_eq!(codegen_action.result_code(), result);
            assert_eq!(expression.left.is_none(), action == RaiseAction::Ignore);
        }
    }

    #[test]
    fn trigger_update_uses_step_policy_unless_outer_dml_overrides_it() {
        let mut step = TriggerStep {
            kind: TriggerStepKind::Update {
                set: ExprList::default(),
                predicate: None,
            },
            target: Some(Box::from(&b"target"[..])),
            source: SrcList::default(),
            conflict: ConflictAction::Ignore,
            span: Box::from(&b"UPDATE OR IGNORE target SET x = 1"[..]),
        };
        assert_eq!(
            step.effective_conflict(ConflictAction::Default),
            ConflictAction::Ignore
        );
        assert_eq!(
            step.effective_conflict(ConflictAction::Abort),
            ConflictAction::Abort
        );
        step.conflict = ConflictAction::Default;
        assert_eq!(
            step.effective_conflict(ConflictAction::Default),
            ConflictAction::Default
        );
    }

    #[test]
    fn fresh_connection_keeps_triggers_enabled_but_requires_opt_in_to_recursion() {
        let fresh = ConnectionFlags::ENABLE_TRIGGER.with_default_recursive_triggers();
        assert!(fresh.contains(ConnectionFlags::ENABLE_TRIGGER));
        assert!(!fresh.contains(ConnectionFlags::RECURSIVE_TRIGGERS));
        let opted_in = fresh.with_recursive_triggers(true);
        assert!(opted_in
            .contains(ConnectionFlags::ENABLE_TRIGGER.union(ConnectionFlags::RECURSIVE_TRIGGERS)));
        assert_eq!(opted_in.with_recursive_triggers(false), fresh);
    }

    #[test]
    fn read_only_imposter_does_not_collapse_into_writable_imposter() {
        assert_eq!(
            SchemaInitInfo::default().imposter_table.table_flags(),
            TableFlags::default()
        );
        assert_eq!(ImposterMode::Writable.table_flags(), TableFlags::IMPOSTER);
        assert_eq!(
            ImposterMode::ReadOnly.table_flags(),
            TableFlags::IMPOSTER.union(TableFlags::READONLY)
        );
    }

    #[test]
    fn left_only_outer_on_term_keeps_dependency_on_right_cursor() {
        let left = CursorId(1);
        let right = CursorId(2);
        let mut predicate = Expr::new(ExprOp::Column, ExprOrigin::Offset(17));
        predicate.table_or_register = left.0.try_into().unwrap();
        predicate.flags.insert(ExprFlags::IS_FALSE);
        assert!(predicate.always_false());
        predicate.mark_on_origin(right, OnClauseKind::Outer);
        assert_eq!(predicate.origin, ExprOrigin::Join(right));
        assert_eq!(predicate.table_or_register, 1);
        assert!(!predicate.always_false());
    }

    #[test]
    fn assigning_an_aggregate_slot_does_not_mark_a_fresh_expression_as_retained() {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.aggregate = Some(AggInfoId(1));
        expr.aggregate_index = 2;
        assert_eq!(expr.aggregate_column_source, None);
    }

    #[derive(Default)]
    struct AggregateAnalysisProbe {
        visited: Vec<(ExprOrigin, AggregateAnalysisMode)>,
        fail_on: Option<ExprOrigin>,
    }

    impl AggregateAnalysis for AggregateAnalysisProbe {
        type PersistenceContext<'a> = ();

        fn expr_analyze_aggregates(
            &mut self,
            _parse: &mut Parse<'_>,
            _sources: &SrcList,
            _aggregate: AggInfoId,
            _info: &mut AggInfo,
            mode: AggregateAnalysisMode,
            expression: &mut Expr,
        ) -> DbResult<()> {
            self.visited.push((expression.origin, mode));
            if self.fail_on == Some(expression.origin) {
                return Err(DbError::new(ResultCode::NOMEM, "aggregate analysis"));
            }
            Ok(())
        }

        fn agg_info_persist_walker_init<'a, 'sql>(
            &self,
            parse: &'a mut Parse<'sql>,
            context: (),
        ) -> Walker<'a, 'sql, ()> {
            Walker {
                parse,
                expr_callback: None,
                select_callback: None,
                select_exit: None,
                depth: 0,
                code: 0,
                flags: 0,
                context,
            }
        }
    }

    fn aggregate_expressions(offsets: &[usize]) -> ExprList {
        ExprList(
            offsets
                .iter()
                .map(|&offset| ExprListItem {
                    expr: Expr::new(ExprOp::Column, ExprOrigin::Offset(offset)),
                    name: None,
                    name_kind: ExprNameKind::Name,
                    sort_flags: SortFlags::default(),
                    done: false,
                    reusable: false,
                    sorter_ref: false,
                    explicit_nulls_order: false,
                    used: false,
                    using_term: false,
                    star_name: false,
                    no_expand: false,
                    reference: ExprListRef::OrderBy {
                        result_column: 0,
                        alias: 0,
                    },
                })
                .collect(),
        )
    }

    #[test]
    fn aggregate_discovery_visits_result_columns_and_having_without_index_substitution() {
        let mut analysis = AggregateAnalysisProbe::default();
        let mut parse = Parse::default();
        let sources = SrcList::default();
        let aggregate = AggInfoId(0);
        let mut info = AggInfo::default();
        let mode = AggregateAnalysisMode::Discover;
        let mut result = aggregate_expressions(&[10, 20]);
        let mut having = Expr::new(ExprOp::Column, ExprOrigin::Offset(40));

        analysis
            .expr_analyze_agg_list(
                &mut parse,
                &sources,
                aggregate,
                &mut info,
                mode,
                &mut result,
            )
            .unwrap();
        analysis
            .expr_analyze_aggregates(
                &mut parse,
                &sources,
                aggregate,
                &mut info,
                mode,
                &mut having,
            )
            .unwrap();

        assert_eq!(
            analysis.visited,
            [10, 20, 40]
                .map(|offset| (ExprOrigin::Offset(offset), AggregateAnalysisMode::Discover))
        );
        assert!(mode.discovers_aggregate_functions());
        assert!(!mode.allows_indexed_expr_substitution());
    }

    #[test]
    fn aggregate_argument_pass_visits_arguments_order_by_and_filter_without_discovery() {
        let mut analysis = AggregateAnalysisProbe::default();
        let mut parse = Parse::default();
        let sources = SrcList::default();
        let aggregate = AggInfoId(0);
        let mut info = AggInfo::default();
        let mode = AggregateAnalysisMode::Arguments;
        let mut args = aggregate_expressions(&[12, 16]);
        let mut order_by = aggregate_expressions(&[25]);
        let mut filter = Expr::new(ExprOp::Column, ExprOrigin::Offset(35));

        for list in [&mut args, &mut order_by] {
            analysis
                .expr_analyze_agg_list(&mut parse, &sources, aggregate, &mut info, mode, list)
                .unwrap();
        }
        analysis
            .expr_analyze_aggregates(
                &mut parse,
                &sources,
                aggregate,
                &mut info,
                mode,
                &mut filter,
            )
            .unwrap();

        assert_eq!(
            analysis.visited,
            [12, 16, 25, 35]
                .map(|offset| (ExprOrigin::Offset(offset), AggregateAnalysisMode::Arguments))
        );
        assert!(!mode.discovers_aggregate_functions());
        assert!(mode.allows_indexed_expr_substitution());
    }

    #[test]
    fn aggregate_list_propagates_analysis_failure_without_visiting_later_items() {
        let mut analysis = AggregateAnalysisProbe {
            fail_on: Some(ExprOrigin::Offset(20)),
            ..AggregateAnalysisProbe::default()
        };
        let mut expressions = aggregate_expressions(&[10, 20, 30]);
        let mode = AggregateAnalysisMode::Arguments;

        let error = analysis
            .expr_analyze_agg_list(
                &mut Parse::default(),
                &SrcList::default(),
                AggInfoId(0),
                &mut AggInfo::default(),
                mode,
                &mut expressions,
            )
            .unwrap_err();

        assert_eq!(error, DbError::new(ResultCode::NOMEM, "aggregate analysis"));
        assert_eq!(
            analysis.visited,
            [10, 20].map(|offset| (ExprOrigin::Offset(offset), mode))
        );
    }

    #[test]
    fn materialized_in_rhs_retains_reuse_state_without_requiring_a_bloom_register() {
        let mut rhs = Expr::new(ExprOp::Token(1), ExprOrigin::Offset(12));
        let cursor = CursorId(5);
        rhs.set_in_rhs_materialization(cursor, Some((Pc(20), Register(4))))
            .unwrap();
        assert_eq!(rhs.in_rhs_subroutine(), Some((cursor, Pc(20), Register(4))));

        assert!(InRhsBloom::Allow.allows_select_filter(true, 0, true));
        assert!(!InRhsBloom::Allow.allows_select_filter(true, 0, false));
        assert!(!InRhsBloom::Allow.allows_select_filter(
            true,
            Optimization::BloomFilter.mask(),
            true
        ));
        assert!(!InRhsBloom::Allow.allows_select_filter(false, 0, true));
        assert!(!InRhsBloom::Disallow.allows_select_filter(true, 0, true));

        rhs.set_in_rhs_materialization(CursorId(6), None).unwrap();
        assert_eq!(rhs.in_rhs_subroutine(), None);
        assert_eq!(rhs.table_or_register, 6);
    }

    #[test]
    fn in_rhs_occurrence_key_survives_moves_and_borrowed_views() {
        let rhs = ExprOccurrence::new(Expr::new(ExprOp::Token(1), ExprOrigin::Offset(12)));
        let materialized = std::collections::HashMap::from([(rhs.occurrence_id(), CursorId(5))]);

        let moved = Box::new(rhs);
        let borrowed = moved.as_borrowed();
        assert_eq!(
            materialized.get(&borrowed.as_borrowed().occurrence_id()),
            Some(&CursorId(5))
        );
    }

    #[test]
    fn in_rhs_occurrence_key_does_not_reuse_an_independent_copy() {
        let node = Expr::new(ExprOp::Token(1), ExprOrigin::Offset(12));
        let copy = Expr::new(node.op, node.origin);
        let original = ExprOccurrence::new(&node);
        let independent = ExprOccurrence::new(&copy);
        let materialized =
            std::collections::HashMap::from([(original.occurrence_id(), CursorId(5))]);

        assert!(!materialized.contains_key(&independent.occurrence_id()));
    }

    #[test]
    fn where_auxiliary_matches_limit_and_index_cursor_call_sites() {
        let select = Select {
            flags: SelectFlags::FIXED_LIMIT,
            row_estimate: 0,
            ..Select::default()
        };
        let limit_one = WhereAuxiliary::LimitEstimate(select.row_estimate);
        assert!(limit_one.validate_for(WhereFlags::USE_LIMIT).is_ok());
        assert!(WhereAuxiliary::LimitEstimate(-1)
            .validate_for(WhereFlags::USE_LIMIT)
            .is_ok());
        assert!(WhereAuxiliary::None
            .validate_for(WhereFlags::ORDER_BY_NORMAL)
            .is_ok());
        for flags in [WhereFlags::ONEPASS_DESIRED, WhereFlags::OR_SUBCLAUSE] {
            let cursor = WhereAuxiliary::IndexCursor(CursorId(0));
            assert!(cursor.validate_for(flags).is_ok());
            assert_eq!(
                limit_one.validate_for(flags).unwrap_err().code,
                ResultCode::INTERNAL
            );
            assert_eq!(
                cursor.validate_for(WhereFlags::USE_LIMIT).unwrap_err().code,
                ResultCode::INTERNAL
            );
        }
        assert_eq!(
            WhereAuxiliary::None
                .validate_for(WhereFlags::OR_SUBCLAUSE)
                .unwrap_err()
                .code,
            ResultCode::INTERNAL
        );
        for incompatible in [WhereFlags::USE_LIMIT, WhereFlags::ONEPASS_MULTIROW] {
            assert_eq!(
                WhereAuxiliary::IndexCursor(CursorId(0))
                    .validate_for(WhereFlags::OR_SUBCLAUSE.union(incompatible))
                    .unwrap_err()
                    .code,
                ResultCode::INTERNAL
            );
        }
    }

    #[test]
    fn strict_alter_reload_reports_internal_functions_ignored_during_open() {
        let mut init = SchemaInitInfo::default();
        init.begin_reload(0);
        assert!(!init
            .busy
            .reports_unresolved(UnresolvedFunction::InternalOnly));
        init.end_reload();
        init.begin_reload(INITFLAG_ALTER_ADD);
        assert!(init
            .busy
            .reports_unresolved(UnresolvedFunction::InternalOnly));
        assert!(!init.busy.reports_unresolved(UnresolvedFunction::Unknown));
        init.end_reload();
        assert!(init.busy.reports_unresolved(UnresolvedFunction::Unknown));
    }

    #[test]
    fn accumulator_preserves_fixed_buffer_prefix_but_discards_dynamic_overflow() {
        let _heap = crate::malloc::GLOBAL_HEAP_TEST.lock().unwrap();
        let mut fixed = StrAccum::from_buffer(vec![0; 4], 0, 0);
        fixed.append(b"a").unwrap();
        assert_eq!(fixed.append(b"bcde").unwrap_err().code, ResultCode::TOOBIG);
        assert_eq!(fixed.text(), b"abc");
        assert!(!fixed.is_malloced());
        assert_eq!(fixed.append(b"x").unwrap_err().code, ResultCode::TOOBIG);
        let finished = fixed.finish().unwrap();
        assert_eq!(&*finished.bytes, b"abc");
        assert!(finished.truncated);

        let mut exact = StrAccum::from_buffer(vec![0; 4], 0, 0);
        exact.append(b"abc").unwrap();
        assert!(!exact.finish().unwrap().truncated);
        let mut dynamic = StrAccum::new(4, 0);
        dynamic.append(b"abc").unwrap();
        assert!(dynamic.is_malloced());
        dynamic.append(b"d").unwrap();
        assert_eq!(
            dynamic.append(b"efgh").unwrap_err().code,
            ResultCode::TOOBIG
        );
        assert!(dynamic.text().is_empty());
        assert!(!dynamic.is_malloced());
        assert_eq!(dynamic.finish().unwrap_err().code, ResultCode::TOOBIG);
        assert_eq!(
            StrAccum::failed(ResultCode::NOMEM)
                .finish()
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
    }

    #[test]
    fn varint32_boundary_empty_slices_and_codec_error() {
        #[derive(Default)]
        struct Codec {
            reads: Cell<usize>,
            writes: Cell<usize>,
        }
        impl VarintCodec for Codec {
            fn read_varint32(&self, input: &[u8]) -> DbResult<(u32, u8)> {
                self.reads.set(self.reads.get() + 1);
                match input {
                    [0x81, 0x00] => Ok((0x80, 2)),
                    [0x81] => Err(DbError::new(ResultCode::CORRUPT, "truncated varint")),
                    _ => panic!("unexpected codec input {input:?}"),
                }
            }

            fn write_varint(&self, output: &mut [u8], value: u64) -> DbResult<u8> {
                self.writes.set(self.writes.get() + 1);
                assert_eq!(value, 0x80);
                output.copy_from_slice(&[0x81, 0x00]);
                Ok(2)
            }
        }
        let codec = Codec::default();
        assert_eq!(get_varint32(&codec, &[0x7f]).unwrap(), (0x7f, 1));
        assert_eq!(get_varint32_nr(&codec, &[0x7f]).unwrap(), 0x7f);
        assert_eq!(
            get_varint32(&codec, &[]).unwrap_err().code,
            ResultCode::CORRUPT
        );
        let mut bytes = [0xaa; 2];
        assert_eq!(put_varint32(&codec, &mut bytes, 0x7f).unwrap(), 1);
        assert_eq!(bytes, [0x7f, 0xaa]);
        assert_eq!(
            put_varint32(&codec, &mut [], 0x7f).unwrap_err().code,
            ResultCode::TOOBIG
        );
        assert_eq!((codec.reads.get(), codec.writes.get()), (0, 0));

        assert_eq!(put_varint32(&codec, &mut bytes, 0x80).unwrap(), 2);
        assert_eq!(bytes, [0x81, 0]);
        assert_eq!(get_varint32(&codec, &bytes).unwrap(), (0x80, 2));
        assert_eq!(get_varint32_nr(&codec, &bytes).unwrap(), 0x80);
        assert_eq!(
            get_varint32(&codec, &[0x81]).unwrap_err(),
            DbError::new(ResultCode::CORRUPT, "truncated varint")
        );
        assert_eq!((codec.reads.get(), codec.writes.get()), (3, 1));
    }
}
