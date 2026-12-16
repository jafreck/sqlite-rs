//! VDBE memory cells and the value operations shared with the engine.

use std::any::{Any, TypeId};
use std::borrow::Cow;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicI32, AtomicUsize, Ordering};
use std::sync::{Arc, Weak};

use crate::malloc::{global_heap, Allocation, ConnectionMemory};
use crate::printf::{
    format_callback_values, sqlite3_snprintf, FormattedString, PrintfArg, PrintfContext,
    StringStorage, SQLITE_PRINT_BUF_SIZE,
};
use crate::rowset::RowSet;
use crate::sqliteint::{
    aggregate_step_required, function_host_unavailable, mutable_function_arguments_required,
    sql_extension_loading_denied, Affinity, ArgumentAuxData, DbError, DbResult, Encoding, Expr,
    ExprArguments, ExprLiteral, ExprOp, FuncDef, FuncDestructor, FunctionContext, FunctionFinal,
    FunctionImplementation, FunctionStep, IntegerParse, KeyInfo, MutableFunctionStep,
    ResolvedCollation, ResultCode, StatementAuxData, Value, VariableNumber, SQLITE_FUNC_CONSTANT,
    SQLITE_FUNC_NEEDCOLL, SQLITE_FUNC_RUNONLY, SQLITE_FUNC_SLOCHNG,
};
use crate::sqlitelimit::{
    SQLITE_MAX_ALLOCATION_SIZE, SQLITE_MAX_LENGTH, SQLITE_MAX_LIKE_PATTERN_LENGTH,
};
use crate::{utf, util};

#[derive(Clone, Copy, Debug)]
pub struct ValueSettings {
    pub length_limit: usize,
    pub float_digits: i32,
}

impl Default for ValueSettings {
    fn default() -> Self {
        Self {
            length_limit: SQLITE_MAX_LENGTH as usize,
            float_digits: 17,
        }
    }
}

/// A connection's effective SQLITE_LIMIT_LENGTH shared by its VM cells.
#[derive(Clone, Debug)]
pub struct ValueLengthLimit(Arc<AtomicUsize>);

impl ValueLengthLimit {
    pub fn new(limit: usize) -> Self {
        Self(Arc::new(AtomicUsize::new(limit)))
    }

    pub fn get(&self) -> usize {
        self.0.load(Ordering::Relaxed)
    }

    pub fn set(&self, limit: usize) {
        self.0.store(limit, Ordering::Relaxed);
    }
}

/// The connection's live floating-point formatting precision.
#[derive(Clone, Debug)]
pub struct ValueFloatDigits(Arc<AtomicI32>);

impl ValueFloatDigits {
    pub fn new(digits: i32) -> Self {
        Self(Arc::new(AtomicI32::new(digits)))
    }

    pub fn get(&self) -> i32 {
        self.0.load(Ordering::Relaxed)
    }

    pub fn set(&self, digits: i32) {
        self.0.store(digits, Ordering::Relaxed);
    }
}

pub trait ValueEnvironment {
    fn value_settings(&self) -> ValueSettings;

    /// Read at each callback result size check, not just at callback entry.
    fn length_limit(&self) -> usize {
        self.value_settings().length_limit
    }

    fn connection_encoding(&self) -> Encoding {
        Encoding::Utf8
    }

    /// The current LIKE/GLOB pattern length limit for compile-time callback evaluation.
    fn like_pattern_length_limit(&self) -> usize {
        SQLITE_MAX_LIKE_PATTERN_LENGTH as usize
    }

    fn value_memory(&self) -> Option<ConnectionMemory> {
        None
    }

    fn live_float_digits(&self) -> Option<ValueFloatDigits> {
        None
    }

    fn cast_affinity(&self, declared_type: &[u8]) -> Affinity {
        cast_affinity(declared_type)
    }
}

impl ValueEnvironment for ValueSettings {
    fn value_settings(&self) -> ValueSettings {
        *self
    }
}

#[derive(Clone)]
struct ValueConnection {
    settings: ValueSettings,
    encoding: Encoding,
    length_limit: Option<ValueLengthLimit>,
    float_digits: Option<ValueFloatDigits>,
    memory: Option<ConnectionMemory>,
}

impl ValueConnection {
    fn allocate(&self, size: usize) -> DbResult<Allocation> {
        match &self.memory {
            Some(memory) => memory.allocate(size),
            None => global_heap().allocate(size),
        }
    }

    fn record_oom(&self) {
        if let Some(memory) = &self.memory {
            memory.oom_fault();
        }
    }

    fn float_digits(&self) -> i32 {
        self.float_digits
            .as_ref()
            .map_or(self.settings.float_digits, ValueFloatDigits::get)
    }
}

impl ValueEnvironment for ValueConnection {
    fn value_settings(&self) -> ValueSettings {
        ValueSettings {
            length_limit: self.length_limit(),
            ..self.settings
        }
    }

    fn length_limit(&self) -> usize {
        self.length_limit
            .as_ref()
            .map_or(self.settings.length_limit, ValueLengthLimit::get)
    }

    fn connection_encoding(&self) -> Encoding {
        self.encoding
    }

    fn value_memory(&self) -> Option<ConnectionMemory> {
        self.memory.clone()
    }
}

/// A storage cursor lends its local bytes or fills a caller-owned buffer.
pub trait PayloadReader {
    fn max_record_size(&self) -> u64;
    fn local_payload(&self) -> &[u8];
    fn read_payload(&self, offset: u32, output: &mut [u8]) -> DbResult<()>;
}

pub enum ByteSource<'a> {
    Transient(&'a [u8]),
    /// Adapter-owned staging bytes that still require a transient cell allocation.
    TransientOwned(Vec<u8>),
    Static(&'static [u8]),
    Owned(Vec<u8>),
    External {
        bytes: &'a [u8],
        class: TypeId,
        destructor: FuncDestructor,
    },
}

enum ByteInput<'a> {
    Standard(ByteSource<'a>),
    OwnedExternal {
        destructor: FuncDestructor,
        bytes: Vec<u8>,
    },
}

impl ByteInput<'_> {
    fn bytes(&self) -> &[u8] {
        match self {
            Self::Standard(ByteSource::Transient(bytes) | ByteSource::External { bytes, .. }) => {
                bytes
            }
            Self::Standard(ByteSource::Static(bytes)) => bytes,
            Self::Standard(ByteSource::Owned(bytes) | ByteSource::TransientOwned(bytes))
            | Self::OwnedExternal { bytes, .. } => bytes,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum ByteLength {
    Exact(usize),
    NulTerminated,
}

enum Storage<'a> {
    Owned,
    Shared(Arc<CellBuffer>),
    Borrowed(&'a [u8]),
    Static(&'static [u8]),
    External {
        _destructor: FuncDestructor,
        bytes: ExternalBytes<'a>,
    },
}

enum ExternalBytes<'a> {
    Borrowed { bytes: &'a [u8], class: TypeId },
    Owned(Vec<u8>),
    Shared(Arc<CellBuffer>),
}

impl<'a> ExternalBytes<'a> {
    fn as_slice(&self) -> &[u8] {
        match self {
            Self::Borrowed { bytes, .. } => bytes,
            Self::Owned(bytes) => bytes,
            Self::Shared(buffer) => buffer,
        }
    }

    // Share only the payload, not the owning cell's destructor.
    fn share(&mut self) -> Storage<'a> {
        match self {
            Self::Borrowed { bytes, .. } => Storage::Borrowed(bytes),
            Self::Owned(bytes) => {
                let buffer = Arc::new(CellBuffer::Adopted(std::mem::take(bytes)));
                *self = Self::Shared(Arc::clone(&buffer));
                Storage::Shared(buffer)
            }
            Self::Shared(buffer) => Storage::Shared(Arc::clone(buffer)),
        }
    }
}

enum CellBuffer {
    Adopted(Vec<u8>),
    Allocated(Allocation, usize),
}

impl CellBuffer {
    const fn new() -> Self {
        Self::Adopted(Vec::new())
    }

    fn capacity(&self) -> usize {
        match self {
            Self::Adopted(bytes) => bytes.capacity(),
            Self::Allocated(allocation, _) => allocation.size(),
        }
    }

    fn reserve(
        &mut self,
        size: usize,
        preserve: bool,
        connection: &ValueConnection,
    ) -> DbResult<()> {
        if size > self.capacity() {
            if preserve {
                if let Self::Allocated(allocation, _) = self {
                    if let Some(memory) = &connection.memory {
                        return memory.grow(allocation, size);
                    }
                    if !allocation.is_lookaside() {
                        return global_heap().reallocate(allocation, size);
                    }
                }
            } else {
                *self = Self::new();
            }
            let mut allocation = connection.allocate(size)?;
            let len = self.len();
            allocation.as_mut()[..len].copy_from_slice(self);
            *self = Self::Allocated(allocation, len);
        }
        Ok(())
    }

    fn clear(&mut self) {
        self.truncate(0);
    }

    fn truncate(&mut self, length: usize) {
        match self {
            Self::Adopted(bytes) => bytes.truncate(length),
            Self::Allocated(_, len) => *len = (*len).min(length),
        }
    }

    fn resize(&mut self, length: usize, fill: u8) {
        assert!(length <= self.capacity());
        match self {
            Self::Adopted(bytes) => bytes.resize(length, fill),
            Self::Allocated(allocation, len) => {
                if length > *len {
                    allocation.as_mut()[*len..length].fill(fill);
                }
                *len = length;
            }
        }
    }

    fn extend_from_slice(&mut self, data: &[u8]) {
        let start = self.len();
        self.resize(start + data.len(), 0);
        self[start..].copy_from_slice(data);
    }

    fn into_vec(self, length: usize) -> DbResult<Vec<u8>> {
        match self {
            Self::Adopted(mut bytes) => {
                bytes.truncate(length);
                Ok(bytes)
            }
            Self::Allocated(allocation, _) => copy_bytes(&allocation.as_ref()[..length]),
        }
    }
}

impl Deref for CellBuffer {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            Self::Adopted(bytes) => bytes,
            Self::Allocated(allocation, len) => &allocation.as_ref()[..*len],
        }
    }
}

impl DerefMut for CellBuffer {
    fn deref_mut(&mut self) -> &mut [u8] {
        match self {
            Self::Adopted(bytes) => bytes,
            Self::Allocated(allocation, len) => &mut allocation.as_mut()[..*len],
        }
    }
}

#[derive(Clone, Copy)]
enum Number {
    Int(i64),
    IntReal(i64),
    Real(f64),
}

struct PointerValue {
    _destructor: Option<FuncDestructor>,
    object: Box<dyn Any + Send + Sync>,
    tag: Vec<u8>,
}

const POINTER_SUBTYPE: u8 = b'p';

enum Pointer {
    Owned(Arc<PointerValue>),
    Borrowed(Weak<PointerValue>),
}

impl Pointer {
    fn borrow(&self) -> Self {
        Self::Borrowed(match self {
            Self::Owned(value) => Arc::downgrade(value),
            Self::Borrowed(value) => value.clone(),
        })
    }

    fn with<T: Any, R>(&self, expected_tag: &[u8], access: impl FnOnce(&T) -> R) -> Option<R> {
        let read = |value: &PointerValue| {
            if value.tag == expected_tag {
                value.object.downcast_ref().map(access)
            } else {
                None
            }
        };
        match self {
            Self::Owned(value) => read(value),
            Self::Borrowed(value) => read(value.upgrade()?.as_ref()),
        }
    }
}

enum Cell {
    Null,
    ClearedNull,
    NoChange,
    Sql,
    Resource(CellResource),
    RetainedResource { _resource: CellResource },
}

enum CellResource {
    Pointer(Pointer),
    RowSet(Box<RowSet>),
    Aggregate(Aggregate),
}

/// Identity of a tracked text result, independent of its contents or SQL subtype.
/// Cloning the token does not borrow or retain the text bytes.
#[derive(Clone, Debug)]
pub struct TextOrigin(Arc<()>);

impl PartialEq for TextOrigin {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for TextOrigin {}

/// The stored SQL value without coercion or materialization of an implicit zero tail.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ValueRef<'a> {
    Null,
    NoChange,
    Integer(i64),
    IntReal(i64),
    Real(f64),
    Text(&'a [u8], Encoding),
    Blob {
        prefix: &'a [u8],
        zero_tail: u64,
        encoding: Encoding,
    },
}

/// Unlike `Value`, a VM cell can cache a second representation and retain an
/// allocation for its next value. Borrowed payloads cannot outlive their backing data.
pub struct Mem<'a> {
    cell: Cell,
    number: Option<Number>,
    text: bool,
    blob: bool,
    zero_tail: Option<u64>,
    storage: Storage<'a>,
    buffer: CellBuffer,
    len: usize,
    encoding: Encoding,
    terminated: bool,
    subtype: Option<u8>,
    text_origin: Option<TextOrigin>,
    from_bind: bool,
    connection: ValueConnection,
}

/// A SQL function or virtual-table callback may inspect the original cell, but
/// cannot retain its borrowed data or pointer payload beyond the invocation.
#[derive(Clone, Copy)]
pub struct FunctionValue<'a>(&'a Mem<'a>);

impl<'a> FunctionValue<'a> {
    pub fn is_null(self) -> bool {
        self.0.is_null()
    }

    /// Reports whether the cell's SQL storage class is TEXT, without conversion or allocation.
    pub fn is_text(self) -> bool {
        let mem = self.0;
        matches!(mem.cell, Cell::Sql) && mem.number.is_none() && mem.text
    }

    /// Origin retained by this text cell and its aliases until the payload changes.
    pub fn text_origin(self) -> Option<&'a TextOrigin> {
        self.0.text_origin.as_ref()
    }

    /// Borrows a materialized SQL BLOB without conversion or allocation.
    /// Returns `None` for other storage classes or a BLOB with an implicit zero tail.
    pub fn borrowed_blob(self) -> Option<&'a [u8]> {
        self.0.has_materialized_blob().then(|| self.0.bytes())
    }

    pub fn is_no_change(self) -> bool {
        self.0.is_no_change()
    }

    pub fn is_from_bind(self) -> bool {
        self.0.is_from_bind()
    }

    pub fn subtype(self) -> Option<u8> {
        self.0.subtype()
    }

    pub fn int_value(self) -> i64 {
        self.0.int_value()
    }

    pub fn with_pointer<T: Any, R>(self, tag: &[u8], access: impl FnOnce(&T) -> R) -> Option<R> {
        self.0.with_pointer(tag, access)
    }

    /// Obtain a mutable SQL value cell for conversions without altering the input.
    pub fn copy_cell(self) -> DbResult<Mem<'a>> {
        let mut copy = Mem::for_connection(self.0.connection.clone());
        copy.shallow_copy_from(self.0)?;
        Ok(copy)
    }

    pub(crate) fn printf_text(self) -> DbResult<Option<Cow<'a, [u8]>>> {
        if self.0.text && self.0.terminated && self.0.encoding == Encoding::Utf8 {
            return Ok(Some(Cow::Borrowed(self.0.bytes())));
        }
        match self.copy_cell()?.value_text(Encoding::Utf8)? {
            Some(bytes) => Ok(Some(Cow::Owned(copy_bytes(bytes)?))),
            None => Ok(None),
        }
    }

    pub(crate) fn to_sql_result(self) -> DbResult<Value> {
        if matches!(self.0.cell, Cell::Resource(CellResource::Pointer(_))) {
            return Err(error(
                ResultCode::MISUSE,
                "function context cannot forward a pointer value",
            ));
        }
        self.copy_cell()?.into_value()
    }
}

/// Callback services plus exclusive access to the executing VM's argument cells.
/// Argument borrows cannot outlive the invocation.
pub trait MutableFunctionContext<'value>: FunctionContext {
    fn arguments(&self) -> &[Mem<'value>];
    fn arguments_mut(&mut self) -> &mut [Mem<'value>];
}

const TOO_BIG_MESSAGE: &[u8] = b"string or blob too big\0";

fn error(code: ResultCode, message: &'static str) -> DbError {
    DbError::new(code, message)
}

fn oom() -> DbError {
    error(ResultCode::NOMEM, "value allocation failed")
}

fn too_big() -> DbError {
    DbError::from_bytes(
        ResultCode::TOOBIG,
        &TOO_BIG_MESSAGE[..TOO_BIG_MESSAGE.len() - 1],
    )
}

fn reserve(buffer: &mut Vec<u8>, size: usize) -> DbResult<()> {
    if size > SQLITE_MAX_ALLOCATION_SIZE {
        return Err(oom());
    }
    buffer
        .try_reserve_exact(size.saturating_sub(buffer.len()))
        .map_err(|_| oom())
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut buffer = Vec::new();
    reserve(&mut buffer, bytes.len())?;
    buffer.extend_from_slice(bytes);
    Ok(buffer)
}

fn terminator_len(encoding: Encoding, len: usize) -> usize {
    if encoding == Encoding::Utf8 {
        1
    } else {
        2 + (len & 1)
    }
}

impl Default for Mem<'_> {
    fn default() -> Self {
        Self::new(ValueSettings::default())
    }
}

impl<'a> Mem<'a> {
    pub const fn new(settings: ValueSettings) -> Self {
        Self::with_connection_encoding(settings, Encoding::Utf8)
    }

    /// Sets the connection encoding for callbacks, independently of the cell's current encoding.
    pub const fn with_connection_encoding(
        settings: ValueSettings,
        connection_encoding: Encoding,
    ) -> Self {
        Self::for_connection(ValueConnection {
            settings,
            encoding: connection_encoding,
            length_limit: None,
            float_digits: None,
            memory: None,
        })
    }

    /// Uses the connection's live length limit instead of the fixed limit in `settings`.
    pub fn with_connection_length_limit(
        settings: ValueSettings,
        connection_encoding: Encoding,
        length_limit: ValueLengthLimit,
    ) -> Self {
        Self::for_connection(ValueConnection {
            settings,
            encoding: connection_encoding,
            length_limit: Some(length_limit),
            float_digits: None,
            memory: None,
        })
    }

    pub fn with_memory(mut self, memory: ConnectionMemory) -> Self {
        self.connection.memory = Some(memory);
        self
    }

    pub fn with_live_float_digits(mut self, digits: ValueFloatDigits) -> Self {
        self.connection.float_digits = Some(digits);
        self
    }

    fn from_environment(env: &dyn ValueEnvironment) -> Self {
        Self::for_connection(ValueConnection {
            settings: ValueSettings {
                length_limit: env.length_limit(),
                ..env.value_settings()
            },
            encoding: env.connection_encoding(),
            length_limit: None,
            float_digits: env.live_float_digits(),
            memory: env.value_memory(),
        })
    }

    const fn for_connection(connection: ValueConnection) -> Self {
        Self {
            cell: Cell::Null,
            number: None,
            text: false,
            blob: false,
            zero_tail: None,
            storage: Storage::Owned,
            buffer: CellBuffer::new(),
            len: 0,
            encoding: Encoding::Utf8,
            terminated: false,
            subtype: None,
            text_origin: None,
            from_bind: false,
            connection,
        }
    }

    pub fn from_value(value: Value, settings: ValueSettings) -> Self {
        let mut mem = Self::new(settings);
        mem.set_value(value);
        mem
    }

    pub fn try_from_value(value: &Value, settings: ValueSettings) -> DbResult<Self> {
        let value = match value {
            Value::Null => Value::Null,
            Value::NoChange => Value::NoChange,
            Value::Integer(value) => Value::Integer(*value),
            Value::IntReal(value) => Value::IntReal(*value),
            Value::Real(value) => Value::Real(*value),
            Value::Text { bytes, encoding } => Value::Text {
                bytes: copy_bytes(bytes)?,
                encoding: *encoding,
            },
            Value::Blob(bytes) => Value::Blob(copy_bytes(bytes)?),
            Value::ZeroBlob(tail) => Value::ZeroBlob(*tail),
            Value::BlobWithZeros { prefix, tail } => Value::BlobWithZeros {
                prefix: copy_bytes(prefix)?,
                tail: *tail,
            },
        };
        Ok(Self::from_value(value, settings))
    }

    pub fn from_bound_value(value: Value, settings: ValueSettings) -> Self {
        let mut mem = Self::from_value(value, settings);
        mem.mark_from_bind();
        mem
    }

    /// Replace the cell value without changing its connection settings.
    pub fn set_value(&mut self, value: Value) {
        self.reset();
        match value {
            Value::Null => {}
            Value::NoChange => self.set_no_change(),
            Value::Integer(value) => self.set_int64(value),
            Value::IntReal(value) => self.set_int_real(value),
            Value::Real(value) => self.set_double(value),
            Value::Text { bytes, encoding } => {
                self.install_owned(bytes, true, encoding, None);
            }
            Value::Blob(bytes) => self.install_owned(bytes, false, Encoding::Utf8, None),
            Value::ZeroBlob(tail) => self.set_zero_blob_len(tail),
            Value::BlobWithZeros { prefix, tail } => {
                self.install_owned(prefix, false, Encoding::Utf8, Some(tail));
            }
        }
    }

    fn install_owned(&mut self, bytes: Vec<u8>, text: bool, encoding: Encoding, tail: Option<u64>) {
        self.len = bytes.len();
        self.buffer = CellBuffer::Adopted(bytes);
        self.cell = Cell::Sql;
        self.text = text;
        self.blob = !text;
        self.encoding = encoding;
        self.zero_tail = tail;
    }

    /// Borrow the stored SQL value without allocating or coercing it. Numeric
    /// values take precedence over cached text; BLOB zero tails stay implicit.
    /// Pointer values appear as SQL NULL.
    pub fn value_ref(&self) -> DbResult<ValueRef<'_>> {
        Ok(match self.cell {
            Cell::Null
            | Cell::ClearedNull
            | Cell::RetainedResource { .. }
            | Cell::Resource(CellResource::Pointer(_)) => ValueRef::Null,
            Cell::NoChange => ValueRef::NoChange,
            Cell::Sql => match self.number {
                Some(Number::Int(value)) => ValueRef::Integer(value),
                Some(Number::IntReal(value)) => ValueRef::IntReal(value),
                Some(Number::Real(value)) => ValueRef::Real(value),
                None if self.text => ValueRef::Text(self.bytes(), self.encoding),
                None => ValueRef::Blob {
                    prefix: self.bytes(),
                    zero_tail: self.zero_tail.unwrap_or(0),
                    encoding: self.encoding,
                },
            },
            Cell::Resource(_) => {
                return Err(error(ResultCode::MISUSE, "VM resource is not a SQL value"));
            }
        })
    }

    /// Borrow existing text bytes and their encoding without conversion or allocation.
    /// This includes text cached alongside a numeric representation.
    pub fn cached_text(&self) -> Option<(&[u8], Encoding)> {
        (matches!(self.cell, Cell::Sql) && self.text).then(|| (self.bytes(), self.encoding))
    }

    /// Materialize the SQL value without cell metadata such as subtype or text origin.
    pub fn into_value(self) -> DbResult<Value> {
        Ok(match self.cell {
            Cell::Sql => {
                if let Some(number) = self.number {
                    return Ok(match number {
                        Number::Int(value) => Value::Integer(value),
                        Number::IntReal(value) => Value::IntReal(value),
                        Number::Real(value) => Value::Real(value),
                    });
                }
                let bytes = match self.storage {
                    Storage::Owned => self.buffer.into_vec(self.len),
                    Storage::Shared(buffer)
                    | Storage::External {
                        bytes: ExternalBytes::Shared(buffer),
                        ..
                    } => match Arc::try_unwrap(buffer) {
                        Ok(buffer) => buffer.into_vec(self.len),
                        Err(buffer) => copy_bytes(&buffer[..self.len]),
                    },
                    Storage::External {
                        _destructor: destructor,
                        bytes: ExternalBytes::Owned(mut bytes),
                    } => {
                        drop(destructor);
                        bytes.truncate(self.len);
                        Ok(bytes)
                    }
                    _ => copy_bytes(self.bytes()),
                }
                .inspect_err(|_| self.connection.record_oom())?;
                if self.text {
                    Value::Text {
                        bytes,
                        encoding: self.encoding,
                    }
                } else if let Some(tail) = self.zero_tail {
                    if bytes.is_empty() {
                        Value::ZeroBlob(tail)
                    } else {
                        Value::BlobWithZeros {
                            prefix: bytes,
                            tail,
                        }
                    }
                } else {
                    Value::Blob(bytes)
                }
            }
            Cell::Null
            | Cell::ClearedNull
            | Cell::RetainedResource { .. }
            | Cell::Resource(CellResource::Pointer(_)) => Value::Null,
            Cell::NoChange => Value::NoChange,
            Cell::Resource(_) => {
                return Err(error(ResultCode::MISUSE, "VM resource is not a SQL value"));
            }
        })
    }

    pub fn encoding(&self) -> Encoding {
        self.encoding
    }

    pub fn length_limit(&self) -> usize {
        self.connection.length_limit()
    }

    pub fn subtype(&self) -> Option<u8> {
        self.subtype
    }

    pub fn set_subtype(&mut self, subtype: Option<u8>) {
        self.subtype = subtype;
    }

    pub fn is_null(&self) -> bool {
        matches!(
            self.cell,
            Cell::Null
                | Cell::ClearedNull
                | Cell::NoChange
                | Cell::RetainedResource { .. }
                | Cell::Resource(CellResource::Pointer(_))
        )
    }

    pub fn is_cleared_null(&self) -> bool {
        matches!(self.cell, Cell::ClearedNull)
    }

    /// Set a NULL that does not compare equal to other NULLs under SQLITE_NULLEQ.
    pub fn set_cleared_null(&mut self) {
        self.set_null();
        self.cell = Cell::ClearedNull;
    }

    pub fn is_no_change(&self) -> bool {
        matches!(self.cell, Cell::NoChange)
    }

    pub fn set_no_change(&mut self) {
        self.set_null();
        self.cell = Cell::NoChange;
    }

    pub fn mark_from_bind(&mut self) {
        self.from_bind = true;
    }

    pub fn is_from_bind(&self) -> bool {
        self.from_bind
    }

    pub fn callback_value(&self) -> FunctionValue<'_> {
        FunctionValue(self)
    }

    fn data(&self) -> &[u8] {
        match &self.storage {
            Storage::Owned => &self.buffer,
            Storage::Shared(buffer) => buffer,
            Storage::Borrowed(bytes) | Storage::Static(bytes) => bytes,
            Storage::External { bytes, .. } => bytes.as_slice(),
        }
    }

    fn bytes(&self) -> &[u8] {
        &self.data()[..self.len]
    }

    fn has_materialized_blob(&self) -> bool {
        matches!(self.cell, Cell::Sql)
            && self.number.is_none()
            && !self.text
            && self.blob
            && self.zero_tail.is_none()
    }

    /// Mutate the existing BLOB payload without allocating or expanding it.
    /// Returns MISUSE unless the value is a materialized BLOB with uniquely
    /// writable bytes. Use [`Self::make_writeable`] for explicit detachment
    /// or expansion before calling this method.
    pub fn materialized_blob_mut(&mut self) -> DbResult<&mut [u8]> {
        if !self.has_materialized_blob() {
            return Err(error(ResultCode::MISUSE, "materialized BLOB required"));
        }
        let buffer = match &mut self.storage {
            Storage::Owned => Some(&mut self.buffer),
            Storage::Shared(buffer) => Arc::get_mut(buffer),
            _ => None,
        }
        .ok_or_else(|| error(ResultCode::MISUSE, "BLOB storage is not uniquely writable"))?;
        Ok(&mut buffer[..self.len])
    }

    pub fn set_null(&mut self) {
        self.cell = Cell::Null;
        self.soft_null();
        self.storage = Storage::Owned;
        self.buffer.clear();
        self.subtype = None;
        self.from_bind = false;
    }

    /// Make the SQL value NULL without releasing its backing storage.
    pub fn soft_null(&mut self) {
        if !self.is_null() {
            self.cell = Cell::Null;
        }
        self.len = 0;
        self.number = None;
        self.text = false;
        self.blob = false;
        self.zero_tail = None;
        self.terminated = false;
        self.text_origin = None;
    }

    // MemSetTypeFlag(MEM_Null) hides the previous type without releasing its payload.
    fn set_vdbe_result_null(&mut self) {
        self.cell = match std::mem::replace(&mut self.cell, Cell::Null) {
            Cell::Resource(resource) => Cell::RetainedResource {
                _resource: resource,
            },
            retained @ Cell::RetainedResource { .. } => retained,
            _ => Cell::Null,
        };
        self.soft_null();
        self.subtype = None;
    }

    fn reset(&mut self) {
        self.set_null();
        self.buffer = CellBuffer::new();
    }

    pub fn release(&mut self) {
        if matches!(
            self.cell,
            Cell::Resource(
                CellResource::Aggregate(_)
                    | CellResource::Pointer(Pointer::Owned(_))
                    | CellResource::RowSet(_)
            ) | Cell::RetainedResource { .. }
        ) || matches!(self.storage, Storage::External { .. })
        {
            self.reset();
        } else if self.buffer.capacity() != 0 || matches!(self.storage, Storage::Shared(_)) {
            let number = self.number;
            let subtype = self.subtype;
            let from_bind = self.from_bind;
            self.reset();
            if let Some(number) = number {
                self.cell = Cell::Sql;
                self.number = Some(number);
                self.subtype = subtype;
                self.from_bind = from_bind;
            }
        }
    }

    pub fn release_malloc(&mut self) {
        if matches!(self.storage, Storage::Shared(_))
            || (matches!(self.storage, Storage::Owned) && self.buffer.capacity() != 0)
        {
            self.release();
        }
    }

    pub fn grow(&mut self, size: usize, preserve: bool) -> DbResult<()> {
        let keep = if preserve {
            self.len
                + if self.terminated {
                    terminator_len(self.encoding, self.len)
                } else {
                    0
                }
        } else {
            0
        };
        let preserve_buffer = preserve && matches!(self.storage, Storage::Owned);
        if let Err(err) = self
            .buffer
            .reserve(size.max(keep), preserve_buffer, &self.connection)
        {
            self.reset();
            return Err(err);
        }
        if !matches!(self.storage, Storage::Owned) {
            let storage = std::mem::replace(&mut self.storage, Storage::Owned);
            self.buffer.clear();
            let bytes: &[u8] = match &storage {
                Storage::Shared(buffer) => buffer,
                Storage::Borrowed(bytes) | Storage::Static(bytes) => bytes,
                Storage::External { bytes, .. } => bytes.as_slice(),
                Storage::Owned => unreachable!(),
            };
            self.buffer.extend_from_slice(&bytes[..keep]);
        }
        if !preserve {
            self.buffer.clear();
            self.len = 0;
            self.terminated = false;
            self.text_origin = None;
        }
        Ok(())
    }

    pub fn clear_and_resize(&mut self, size: usize) -> DbResult<()> {
        if self.buffer.capacity() < size {
            return self.grow(size, false);
        }
        self.grow(size, false)?;
        self.text = false;
        self.blob = false;
        self.zero_tail = None;
        self.subtype = None;
        self.from_bind = false;
        if matches!(self.cell, Cell::Sql) && self.number.is_none() {
            self.cell = Cell::Null;
        }
        Ok(())
    }

    pub fn zero_terminate_if_able(&mut self) -> bool {
        if !self.text
            || self.terminated
            || self.encoding != Encoding::Utf8
            || !matches!(self.storage, Storage::Owned)
            || self.buffer.capacity() <= self.len
        {
            return false;
        }
        self.buffer.resize(self.len + 1, 0);
        self.buffer[self.len] = 0;
        self.terminated = true;
        true
    }

    fn add_terminator(&mut self) -> DbResult<()> {
        let size = self.len.checked_add(3).ok_or_else(oom)?;
        self.grow(size, true)?;
        self.buffer.truncate(self.len);
        self.buffer.resize(size, 0);
        self.terminated = true;
        Ok(())
    }

    pub fn nul_terminate(&mut self) -> DbResult<()> {
        if self.text && !self.terminated {
            self.add_terminator()?;
        }
        Ok(())
    }

    pub fn make_writeable(&mut self) -> DbResult<()> {
        if self.text || self.blob {
            self.expand_blob()?;
            if !matches!(self.storage, Storage::Owned) {
                self.add_terminator()?;
            }
        }
        Ok(())
    }

    pub fn expand_blob(&mut self) -> DbResult<()> {
        if let Some(tail) = self.zero_tail {
            let size = usize::try_from(tail)
                .ok()
                .and_then(|tail| self.len.checked_add(tail));
            let Some(size) = size else {
                self.connection.record_oom();
                self.reset();
                return Err(oom());
            };
            self.grow(size.max(1), true)?;
            self.buffer.truncate(self.len);
            self.buffer.resize(size, 0);
            self.len = size;
            self.zero_tail = None;
            self.terminated = false;
        }
        Ok(())
    }

    pub fn set_zero_blob(&mut self, len: i64) {
        self.set_zero_blob_len(len.max(0) as u64);
    }

    fn set_zero_blob_len(&mut self, len: u64) {
        self.reset();
        self.cell = Cell::Sql;
        self.blob = true;
        self.zero_tail = Some(len);
        self.encoding = Encoding::Utf8;
    }

    pub fn too_big(&self) -> bool {
        self.too_big_for_limit(self.connection.length_limit())
    }

    fn too_big_for_limit(&self, limit: usize) -> bool {
        (self.text || self.blob)
            && (self.len as u64).saturating_add(self.zero_tail.unwrap_or(0)) > limit as u64
    }

    pub fn set_str(
        &mut self,
        source: Option<ByteSource<'a>>,
        length: ByteLength,
        encoding: Option<Encoding>,
        keep_bom: bool,
    ) -> DbResult<()> {
        self.set_bytes(
            source.map(ByteInput::Standard),
            length,
            encoding,
            keep_bom,
            false,
            self.connection.length_limit(),
        )
    }

    pub fn set_text(&mut self, source: Option<ByteSource<'a>>, length: ByteLength) -> DbResult<()> {
        self.set_bytes(
            source.map(ByteInput::Standard),
            length,
            Some(Encoding::Utf8),
            false,
            true,
            self.connection.length_limit(),
        )
    }

    /// Move a formatted result into the cell as UTF-8 TEXT without copying
    /// its bytes or transferring them to the cell's allocator.
    pub fn adopt_formatted_text(&mut self, text: FormattedString) -> DbResult<()> {
        let len = text.len();
        if len > self.connection.length_limit() {
            drop(text);
            self.set_null();
            return Err(too_big());
        }
        self.reset();
        self.buffer = match text.into_storage() {
            StringStorage::Base(bytes) if bytes.is_empty() => {
                self.storage = Storage::Static(b"\0");
                CellBuffer::new()
            }
            StringStorage::Base(bytes) => CellBuffer::Adopted(bytes),
            StringStorage::Allocated(allocation) => CellBuffer::Allocated(allocation, len + 1),
        };
        self.finish_byte_set(len, Some(Encoding::Utf8), true, false)
    }

    /// Install owned text or BLOB bytes with the same length and BOM rules as
    /// [`Self::set_str`]. The destructor follows the owning cell on moves and
    /// runs when the input is rejected or the cell releases or detaches it.
    pub fn set_owned_bytes_with_destructor(
        &mut self,
        bytes: Vec<u8>,
        length: ByteLength,
        encoding: Option<Encoding>,
        keep_bom: bool,
        destructor: FuncDestructor,
    ) -> DbResult<()> {
        self.set_bytes(
            Some(ByteInput::OwnedExternal { destructor, bytes }),
            length,
            encoding,
            keep_bom,
            false,
            self.connection.length_limit(),
        )
    }

    fn set_bytes(
        &mut self,
        source: Option<ByteInput<'a>>,
        length: ByteLength,
        encoding: Option<Encoding>,
        keep_bom: bool,
        text_fast_path: bool,
        length_limit: usize,
    ) -> DbResult<()> {
        let Some(source) = source else {
            self.set_null();
            return Ok(());
        };
        let bytes = source.bytes();
        let enc = encoding.unwrap_or(Encoding::Utf8);
        let (len, terminated) = match length {
            ByteLength::Exact(len) => (len, false),
            ByteLength::NulTerminated if encoding.is_some() => {
                let len = if enc == Encoding::Utf8 {
                    bytes.iter().position(|&b| b == 0)
                } else {
                    bytes
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .position(|&word| word == [0, 0])
                        .map(|n| n * 2)
                };
                len.map(|len| (len, true))
                    .ok_or_else(|| error(ResultCode::MISUSE, "missing text terminator"))?
            }
            ByteLength::NulTerminated => {
                return Err(error(
                    ResultCode::MISUSE,
                    "blob requires an explicit length",
                ));
            }
        };
        if len > length_limit {
            drop(source);
            self.set_null();
            return Err(too_big());
        }
        if len > bytes.len() {
            return Err(error(
                ResultCode::MISUSE,
                "value length exceeds input buffer",
            ));
        }
        match source {
            ByteInput::Standard(ByteSource::Transient(_) | ByteSource::TransientOwned(_)) => {
                let padding = if terminated || text_fast_path {
                    terminator_len(enc, len)
                } else {
                    0
                };
                self.copy_transient_bytes(&bytes[..len], padding)?;
            }
            ByteInput::Standard(ByteSource::Owned(bytes)) => {
                self.reset();
                self.buffer = CellBuffer::Adopted(bytes);
            }
            ByteInput::Standard(ByteSource::Static(bytes)) => {
                self.reset();
                self.storage = Storage::Static(bytes);
            }
            ByteInput::Standard(ByteSource::External {
                bytes,
                class,
                destructor,
            }) => {
                self.reset();
                self.storage = Storage::External {
                    _destructor: destructor,
                    bytes: ExternalBytes::Borrowed { bytes, class },
                };
            }
            ByteInput::OwnedExternal { destructor, bytes } => {
                self.reset();
                self.storage = Storage::External {
                    _destructor: destructor,
                    bytes: ExternalBytes::Owned(bytes),
                };
            }
        }
        self.finish_byte_set(len, encoding, terminated, keep_bom)
    }

    fn copy_transient_bytes(&mut self, bytes: &[u8], padding: usize) -> DbResult<()> {
        let size = bytes.len().checked_add(padding).ok_or_else(oom)?;
        self.set_null();
        // Only an allocator-backed buffer can satisfy a transient allocation.
        if matches!(self.buffer, CellBuffer::Adopted(_)) {
            self.buffer = CellBuffer::new();
        }
        self.clear_and_resize(size.max(32))?;
        self.buffer.extend_from_slice(bytes);
        self.buffer.resize(size, 0);
        Ok(())
    }

    fn finish_byte_set(
        &mut self,
        len: usize,
        encoding: Option<Encoding>,
        terminated: bool,
        keep_bom: bool,
    ) -> DbResult<()> {
        self.cell = Cell::Sql;
        self.len = len;
        self.text = encoding.is_some();
        self.blob = encoding.is_none();
        self.encoding = encoding.unwrap_or(Encoding::Utf8);
        self.terminated = terminated;
        if self.encoding != Encoding::Utf8 && !keep_bom {
            self.handle_bom()?;
        }
        Ok(())
    }

    pub fn is_of_class(&self, expected: TypeId) -> bool {
        (self.text || self.blob)
            && matches!(
                self.storage,
                Storage::External {
                    bytes: ExternalBytes::Borrowed { class, .. },
                    ..
                } if class == expected
            )
    }

    pub fn handle_bom(&mut self) -> DbResult<()> {
        if (self.text || self.blob) && self.len >= 2 {
            if let Some(encoding) = utf::utf16_bom(self.bytes()) {
                self.make_writeable()?;
                let len = self.len - 2;
                let physical = len + terminator_len(encoding, len);
                self.grow(physical, true)?;
                self.buffer.copy_within(2..self.len, 0);
                self.len = len;
                self.buffer.truncate(self.len);
                self.buffer.resize(physical, 0);
                self.terminated = true;
                self.encoding = encoding;
                self.text_origin = None;
            }
        }
        Ok(())
    }

    pub fn change_encoding(&mut self, encoding: Encoding) -> DbResult<()> {
        if !self.text {
            if self.terminated && self.encoding != encoding && !self.has_terminator(encoding) {
                self.terminated = false;
            }
            self.encoding = encoding;
            return Ok(());
        }
        if self.encoding != encoding {
            self.translate(encoding)?;
        }
        Ok(())
    }

    pub fn translate(&mut self, encoding: Encoding) -> DbResult<()> {
        if !self.text || self.encoding == encoding {
            return Err(error(
                ResultCode::MISUSE,
                "translation requires text in a different encoding",
            ));
        }
        if self.encoding != Encoding::Utf8 && encoding != Encoding::Utf8 {
            self.make_writeable()?;
            for pair in self.buffer[..self.len].as_chunks_mut::<2>().0 {
                pair.swap(0, 1);
            }
        } else {
            if encoding == Encoding::Utf8 && self.len & 1 != 0 {
                self.len &= !1;
                self.terminated = false;
                self.text_origin = None;
            }
            let (bytes, len) = utf::translate(self.bytes(), self.encoding, encoding, |size| {
                self.connection.allocate(size)
            })
            .inspect_err(|error| {
                if error.code == ResultCode::NOMEM {
                    self.connection.record_oom();
                }
            })?;
            self.len = len - terminator_len(encoding, 0);
            self.storage = Storage::Owned;
            self.buffer = CellBuffer::Allocated(bytes, len);
            self.zero_tail = None;
            self.terminated = true;
            self.from_bind = false;
        }
        self.encoding = encoding;
        self.text_origin = None;
        Ok(())
    }

    fn set_number(&mut self, number: Number) {
        self.set_null();
        self.cell = Cell::Sql;
        self.number = Some(number);
    }

    pub fn set_int64(&mut self, value: i64) {
        self.set_number(Number::Int(value));
    }

    pub fn set_int_real(&mut self, value: i64) {
        self.set_number(Number::IntReal(value));
    }

    /// Retag an integer as `IntReal` without discarding its cached text or metadata.
    /// Returns `false` without changing non-integer cells.
    pub fn retag_int_as_int_real(&mut self) -> bool {
        let Some(Number::Int(value)) = self.number else {
            return false;
        };
        self.number = Some(Number::IntReal(value));
        true
    }

    pub fn set_double(&mut self, value: f64) {
        if value.is_nan() {
            self.set_null();
        } else {
            self.set_number(Number::Real(value));
        }
    }

    pub fn set_pointer<T: Any + Send + Sync>(
        &mut self,
        value: T,
        tag: &[u8],
        destructor: Option<FuncDestructor>,
    ) -> DbResult<()> {
        self.set_boxed_pointer(Box::new(value), tag, destructor)
    }

    fn set_boxed_pointer(
        &mut self,
        object: Box<dyn Any + Send + Sync>,
        tag: &[u8],
        destructor: Option<FuncDestructor>,
    ) -> DbResult<()> {
        let tag = copy_bytes(tag)?;
        self.reset();
        let value = PointerValue {
            object,
            tag,
            _destructor: destructor,
        };
        self.cell = Cell::Resource(CellResource::Pointer(Pointer::Owned(Arc::new(value))));
        self.subtype = Some(POINTER_SUBTYPE);
        Ok(())
    }

    pub fn with_pointer<T: Any, R>(
        &self,
        expected_tag: &[u8],
        access: impl FnOnce(&T) -> R,
    ) -> Option<R> {
        match &self.cell {
            Cell::Resource(CellResource::Pointer(pointer))
                if self.subtype == Some(POINTER_SUBTYPE) =>
            {
                pointer.with(expected_tag, access)
            }
            _ => None,
        }
    }

    pub fn set_rowset(&mut self) -> DbResult<&mut RowSet> {
        self.reset();
        let rowset = match self.connection.memory.clone() {
            Some(memory) => RowSet::with_memory(memory)?,
            None => RowSet::new(),
        };
        self.cell = Cell::Resource(CellResource::RowSet(Box::new(rowset)));
        Ok(self.rowset_mut().expect("new rowset"))
    }

    pub fn rowset_mut(&mut self) -> Option<&mut RowSet> {
        match &mut self.cell {
            Cell::Resource(CellResource::RowSet(rowset)) => Some(rowset),
            _ => None,
        }
    }

    pub fn shallow_copy_from(&mut self, from: &'a Mem<'_>) -> DbResult<()> {
        self.copy_metadata(from)?;
        self.storage = match from.storage {
            Storage::Static(bytes) => Storage::Static(bytes),
            _ if from.text || from.blob => Storage::Borrowed(from.data()),
            _ => Storage::Owned,
        };
        Ok(())
    }

    /// Copy a register without borrowing it or duplicating its byte payload.
    /// Owned bytes are shared until a register needs to modify them.
    pub fn copy_shared_from(&mut self, from: &mut Self) -> DbResult<()> {
        self.copy_metadata(from)?;
        if self.text || self.blob {
            if matches!(from.storage, Storage::Owned) && !from.buffer.is_empty() {
                let buffer = std::mem::replace(&mut from.buffer, CellBuffer::new());
                from.storage = Storage::Shared(Arc::new(buffer));
            }
            self.storage = match &mut from.storage {
                Storage::Owned => Storage::Owned,
                Storage::Shared(buffer) => Storage::Shared(Arc::clone(buffer)),
                Storage::Static(bytes) => Storage::Static(bytes),
                Storage::Borrowed(bytes) => Storage::Borrowed(bytes),
                Storage::External { bytes, .. } => bytes.share(),
            };
        }
        Ok(())
    }

    fn copy_metadata(&mut self, from: &Mem<'_>) -> DbResult<()> {
        self.set_null();
        self.cell = match &from.cell {
            Cell::Null | Cell::RetainedResource { .. } => Cell::Null,
            Cell::ClearedNull => Cell::ClearedNull,
            Cell::NoChange => Cell::NoChange,
            Cell::Sql => Cell::Sql,
            Cell::Resource(CellResource::Pointer(pointer)) => {
                Cell::Resource(CellResource::Pointer(pointer.borrow()))
            }
            Cell::Resource(_) => {
                return Err(error(ResultCode::MISUSE, "cannot copy a VM resource"));
            }
        };
        self.number = from.number;
        self.text = from.text;
        self.blob = from.blob;
        self.zero_tail = from.zero_tail;
        self.len = if from.text || from.blob { from.len } else { 0 };
        self.encoding = from.encoding;
        self.terminated = from.terminated;
        self.subtype = from.subtype;
        self.text_origin = from.text_origin.clone();
        self.from_bind = from.from_bind;
        Ok(())
    }

    pub fn copy_from(&mut self, from: &Mem<'_>) -> DbResult<()> {
        self.copy_metadata(from)?;
        if self.text || self.blob {
            if let Storage::Static(bytes) = from.storage {
                self.storage = Storage::Static(bytes);
            } else {
                let size = self.len + if self.zero_tail.is_none() { 3 } else { 0 };
                if let Err(err) = self.buffer.reserve(size, false, &self.connection) {
                    self.reset();
                    return Err(err);
                }
                self.buffer.extend_from_slice(from.bytes());
                if self.zero_tail.is_some() {
                    self.terminated = false;
                    self.expand_blob()?;
                } else {
                    self.buffer.resize(size, 0);
                    self.terminated = true;
                }
            }
        }
        Ok(())
    }

    pub fn move_from(&mut self, from: &mut Self) {
        self.reset();
        *self = std::mem::replace(from, Self::for_connection(from.connection.clone()));
    }

    pub fn from_btree(
        &mut self,
        reader: &dyn PayloadReader,
        offset: u32,
        amount: u32,
    ) -> DbResult<()> {
        self.set_null();
        if amount as usize >= SQLITE_MAX_ALLOCATION_SIZE {
            return Err(oom());
        }
        if u64::from(offset) + u64::from(amount) > reader.max_record_size() {
            return Err(error(
                ResultCode::CORRUPT,
                "record payload exceeds maximum size",
            ));
        }
        let amount = amount as usize;
        self.clear_and_resize(amount + 8)?;
        self.buffer.resize(amount + 8, 0);
        if let Err(err) = reader.read_payload(offset, &mut self.buffer[..amount]) {
            self.reset();
            return Err(err);
        }
        self.cell = Cell::Sql;
        self.blob = true;
        self.len = amount;
        Ok(())
    }

    pub fn from_btree_zero_offset(
        &mut self,
        reader: &'a dyn PayloadReader,
        amount: u32,
    ) -> DbResult<()> {
        if let Some(bytes) = reader.local_payload().get(..amount as usize) {
            self.set_null();
            self.storage = Storage::Borrowed(bytes);
            self.cell = Cell::Sql;
            self.blob = true;
            self.len = bytes.len();
            Ok(())
        } else {
            self.from_btree(reader, 0, amount)
        }
    }

    /// Returns the stored `MEM_Int` value without coercion or allocation.
    /// Reals and `MEM_IntReal` values are not integers for this check.
    pub fn as_integer(&self) -> Option<i64> {
        match self.number {
            Some(Number::Int(value)) => Some(value),
            _ => None,
        }
    }

    pub fn int_value(&self) -> i64 {
        match self.number {
            Some(Number::Int(value) | Number::IntReal(value)) => value,
            Some(Number::Real(value)) => real_to_i64(value),
            None if self.text || self.blob => integer_parse_value(self.parse_int()),
            None => 0,
        }
    }

    fn parse_int(&self) -> IntegerParse {
        util::atoi64(self.bytes(), self.encoding)
    }

    pub fn real_value_rc(&mut self) -> DbResult<(f64, i32)> {
        if self.encoding == Encoding::Utf8 {
            self.zero_terminate_if_able();
            return Ok(util::atof(self.bytes()));
        }
        if self.len == 0 {
            return Ok((0.0, 0));
        }
        let mut ascii = Vec::new();
        reserve(&mut ascii, self.len / 2 + 2)?;
        let low = usize::from(self.encoding == Encoding::Utf16Be);
        let mut non_ascii = false;
        for unit in self.bytes().as_chunks::<2>().0 {
            if unit[1 - low] != 0 {
                non_ascii = true;
                break;
            }
            ascii.push(unit[low]);
        }
        let (value, mut rc) = util::atof(&ascii);
        if non_ascii && rc > 0 {
            rc |= -16;
        }
        Ok((value, rc))
    }

    pub fn real_value(&mut self) -> DbResult<f64> {
        match self.number {
            Some(Number::Real(value)) => Ok(value),
            Some(Number::Int(value) | Number::IntReal(value)) => Ok(value as f64),
            None if self.text || self.blob => self.real_value_rc().map(|(value, _)| value),
            None => Ok(0.0),
        }
    }

    pub fn boolean_value<T: From<bool>>(&mut self, if_null: T) -> DbResult<T> {
        if self.is_null() {
            Ok(if_null)
        } else {
            self.real_value().map(|value| T::from(value != 0.0))
        }
    }

    fn replace_number(&mut self, number: Number) {
        self.cell = Cell::Sql;
        self.number = Some(number);
        self.text = false;
        self.blob = false;
        self.zero_tail = None;
        self.terminated = false;
        self.subtype = None;
        self.text_origin = None;
        self.len = 0;
    }

    pub fn integer_affinity(&mut self, from_text: bool) {
        let candidate = match self.number {
            Some(Number::IntReal(value)) => Some(value),
            Some(Number::Real(value)) => {
                let integer = real_to_i64(value);
                (value == integer as f64
                    && integer < i64::MAX
                    && (!from_text || integer > i64::MIN)
                    && (integer != 0 || !value.is_sign_negative()))
                .then_some(integer)
            }
            _ => None,
        };
        if let Some(integer) = candidate {
            self.replace_number(Number::Int(integer));
        }
    }

    pub fn integerify(&mut self) {
        self.replace_number(Number::Int(self.int_value()));
    }

    pub fn realify(&mut self) -> DbResult<()> {
        let value = self.real_value()?;
        self.replace_number(Number::Real(value));
        Ok(())
    }

    pub fn numerify(&mut self) -> DbResult<()> {
        if self.number.is_none() && (self.blob || self.text) {
            let (real, rc) = self.real_value_rc()?;
            let int = if rc & 2 == 0 {
                match self.parse_int() {
                    IntegerParse::Exact(int)
                    | IntegerParse::TrailingText(int)
                    | IntegerParse::NotInteger(int) => Some(int),
                    _ => None,
                }
            } else {
                None
            };
            let closest = real_to_i64(real);
            let int = int.or_else(|| real_same_as_int(real, closest).then_some(closest));
            self.replace_number(int.map_or(Number::Real(real), Number::Int));
        }
        self.text = false;
        self.text_origin = None;
        self.blob = false;
        self.zero_tail = None;
        Ok(())
    }

    /// Coerces numeric TEXT, leaving unparseable text and other storage classes unchanged.
    /// Decimal and exponent forms stay REAL unless `try_for_int` permits integer
    /// affinity. A cached BLOB survives unless that extra integer conversion succeeds.
    pub fn apply_numeric_affinity(&mut self, try_for_int: bool) -> DbResult<()> {
        if !self.text || self.number.is_some() {
            return Ok(());
        }
        let (real, rc) = self.real_value_rc()?;
        if rc <= 0 || rc & 0x10 != 0 {
            return Ok(());
        }
        let closest = real_to_i64(real);
        let integer = if rc & 2 != 0 {
            None
        } else if real_same_as_int(real, closest) {
            Some(closest)
        } else if let IntegerParse::Exact(int) = self.parse_int() {
            Some(int)
        } else {
            None
        };
        self.number = Some(integer.map_or(Number::Real(real), Number::Int));
        if integer.is_none() && try_for_int {
            self.integer_affinity(true);
        }
        // The input text need not be the canonical rendering of the number.
        self.text = false;
        Ok(())
    }

    pub fn apply_affinity(&mut self, affinity: Affinity, encoding: Encoding) -> DbResult<()> {
        match affinity {
            Affinity::Numeric | Affinity::Integer | Affinity::Real | Affinity::FlexNum => {
                match self.number {
                    Some(Number::Int(_)) => {}
                    Some(_) if affinity != Affinity::FlexNum => self.integer_affinity(false),
                    None => self.apply_numeric_affinity(true)?,
                    _ => {}
                }
            }
            Affinity::Text if self.number.is_some() => {
                if !self.text {
                    self.stringify(encoding, true)?;
                }
                self.number = None;
            }
            _ => {}
        }
        Ok(())
    }

    pub fn cast(&mut self, affinity: Affinity, encoding: Encoding) -> DbResult<()> {
        if self.is_null() {
            return Ok(());
        }
        self.expand_blob()?;
        match affinity {
            Affinity::Blob => {
                if !self.blob {
                    self.apply_affinity(Affinity::Text, encoding)?;
                }
                self.subtype = None;
                self.text_origin = None;
                self.blob = true;
                self.text = false;
                self.number = None;
            }
            Affinity::Numeric => self.numerify()?,
            Affinity::Integer => self.integerify(),
            Affinity::Real => self.realify()?,
            Affinity::Text => {
                self.text |= self.blob;
                self.apply_affinity(Affinity::Text, encoding)?;
                self.blob = false;
                self.zero_tail = None;
                if encoding != Encoding::Utf8 && self.len & 1 != 0 {
                    self.len &= !1;
                    self.terminated = false;
                    self.text_origin = None;
                }
                self.change_encoding(encoding)?;
                self.zero_terminate_if_able();
            }
            _ => return Err(error(ResultCode::MISUSE, "invalid cast affinity")),
        }
        Ok(())
    }

    pub fn stringify(&mut self, encoding: Encoding, force: bool) -> DbResult<()> {
        let Some(number) = self.number else {
            return Err(error(
                ResultCode::MISUSE,
                "stringify requires a numeric value",
            ));
        };
        let mut bytes = [0; 32];
        let len = render_number(number, self.connection.float_digits(), &mut bytes)?;
        self.clear_and_resize(bytes.len())?;
        self.buffer.extend_from_slice(&bytes[..=len]);
        self.len = len;
        self.encoding = Encoding::Utf8;
        self.text = true;
        self.terminated = true;
        if force {
            self.number = None;
        }
        self.change_encoding(encoding)
    }

    /// Borrows the cell's BLOB representation without transcoding existing bytes.
    /// Implicit zero bytes are expanded and fresh numeric values are rendered as UTF-8.
    pub fn value_blob(&mut self) -> DbResult<Option<&[u8]>> {
        if self.text || self.blob {
            self.expand_blob()?;
            self.blob = true;
            Ok(Some(self.bytes()))
        } else {
            self.value_text(Encoding::Utf8)
        }
    }

    pub fn value_text(&mut self, encoding: Encoding) -> DbResult<Option<&[u8]>> {
        if self.is_null() {
            return Ok(None);
        }
        if !(self.text && self.terminated && self.encoding == encoding) {
            if self.text || self.blob {
                self.expand_blob()?;
                self.text = true;
                self.change_encoding(encoding)?;
                self.nul_terminate()?;
            } else {
                self.stringify(encoding, false)?;
            }
        }
        Ok(Some(self.bytes()))
    }

    pub fn terminated_text(&mut self, encoding: Encoding) -> DbResult<Option<&[u8]>> {
        if self.value_text(encoding)?.is_none() {
            return Ok(None);
        }
        let end = self.len + terminator_len(encoding, self.len);
        if !self.has_terminator(encoding) {
            self.terminated = false;
            self.add_terminator()?;
        }
        Ok(Some(&self.data()[..end]))
    }

    fn has_terminator(&self, encoding: Encoding) -> bool {
        self.data()
            .get(self.len..self.len + terminator_len(encoding, self.len))
            .is_some_and(|tail| tail.iter().all(|&b| b == 0))
    }

    pub fn value_bytes(&mut self, encoding: Encoding) -> DbResult<usize> {
        if self.text
            && (encoding == self.encoding
                || (encoding != Encoding::Utf8 && self.encoding != Encoding::Utf8))
        {
            return Ok(self.len);
        }
        if self.blob {
            return usize::try_from(self.zero_tail.unwrap_or(0))
                .ok()
                .and_then(|tail| self.len.checked_add(tail))
                .ok_or_else(too_big);
        }
        Ok(self.value_text(encoding)?.map_or(0, <[u8]>::len))
    }
}

fn render_number(number: Number, digits: i32, out: &mut [u8; 32]) -> DbResult<usize> {
    match number {
        Number::Int(value) => util::int64_to_text(value, out),
        Number::IntReal(value) => {
            let len = util::int64_to_text(value, out)?;
            out[len..len + 2].copy_from_slice(b".0");
            Ok(len + 2)
        }
        Number::Real(value) => sqlite3_snprintf(
            out,
            b"%!.*g",
            &[
                PrintfArg::Integer(i64::from(digits)),
                PrintfArg::Real(value),
            ],
            &mut PrintfContext::default(),
        ),
    }
}

pub fn real_same_as_int(real: f64, integer: i64) -> bool {
    real == 0.0
        || (real.to_bits() == (integer as f64).to_bits()
            && (-2_251_799_813_685_248..2_251_799_813_685_248).contains(&integer))
}

pub fn real_to_i64(real: f64) -> i64 {
    real as i64
}

fn integer_parse_value(value: IntegerParse) -> i64 {
    match value {
        IntegerParse::Exact(value)
        | IntegerParse::TrailingText(value)
        | IntegerParse::NotInteger(value)
        | IntegerParse::Overflow(value) => value,
        IntegerParse::PositiveTwoTo63 => i64::MAX,
    }
}

pub fn set_array_int64(values: &mut [Mem<'_>], index: usize, value: i64) {
    values[index].set_int64(value);
}

/// The SQL context of a scalar invocation that requires deterministic behavior.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeterminismRequirement {
    CheckConstraint,
    GeneratedColumn,
    Index,
}

/// Services borrowed from the executing statement for one scalar callback.
#[derive(Default)]
pub struct ScalarInvocation<'a> {
    pub statement_aux_data: Option<&'a mut dyn StatementAuxData>,
    /// A lazy accessor for Julian-day milliseconds. The statement owns and resets
    /// the cache; the accessor returns `None` when the VFS time is unavailable.
    pub stmt_current_time: Option<&'a mut dyn FnMut() -> Option<i64>>,
    /// Set for a deterministic-only opcode, not from the function's registration flags.
    pub determinism: Option<DeterminismRequirement>,
}

/// Live connection operations borrowed for a callback, not retained in a value cell.
pub trait FunctionHost {
    /// Supply the live connection error for [`FunctionContext::connection_error`].
    /// Hosts without diagnostic access return `None`.
    fn connection_error(&self) -> Option<DbError> {
        None
    }

    fn like_pattern_length_limit(&self) -> usize;
    /// Use the engine's PRNG with its configured VFS entropy provider.
    fn random_bytes(&mut self, output: &mut [u8]) -> DbResult<()>;
    fn last_insert_rowid(&self) -> DbResult<i64>;
    fn changes(&self) -> DbResult<i64>;
    fn total_changes(&self) -> DbResult<i64>;
    /// Report authorization for SQL load_extension(), not for the public C API.
    fn extension_loading_allowed(&self) -> bool;
    fn load_extension(&mut self, path: &[u8], entry: Option<&[u8]>) -> DbResult<()>;
}

#[derive(Default)]
struct ScopedCallbackOptions<'a> {
    invocation: ScalarInvocation<'a>,
    host: Option<&'a mut dyn FunctionHost>,
    argument_aux_data: Option<&'a mut dyn ArgumentAuxData>,
    retain_result_payload: bool,
    preserve_no_change: bool,
}

/// Observable outputs of one aggregate step, including when the callback fails.
#[must_use]
pub struct AggregateStepOutcome {
    pub skip_accumulator_load: bool,
    pub result: DbResult<()>,
}

enum StepArguments<'args, 'value> {
    Shared(&'args [FunctionValue<'args>]),
    Live(&'args mut [Mem<'value>]),
}

enum MutableStepRequest {
    Unavailable,
    Ready,
    Pending(MutableFunctionStep),
}

trait ArgumentSubtypes {
    fn subtype_at(&self, index: usize) -> Option<u8>;
}

impl ArgumentSubtypes for () {
    fn subtype_at(&self, _index: usize) -> Option<u8> {
        None
    }
}

impl ArgumentSubtypes for &[FunctionValue<'_>] {
    fn subtype_at(&self, index: usize) -> Option<u8> {
        self.get(index).and_then(|arg| arg.subtype())
    }
}

impl ArgumentSubtypes for &mut [Mem<'_>] {
    fn subtype_at(&self, index: usize) -> Option<u8> {
        self.get(index).and_then(Mem::subtype)
    }
}

struct CallbackContext<'a, 'value, 'invocation, Args = ()> {
    out: &'a mut Mem<'value>,
    state: &'a mut Option<Box<dyn Any + Send>>,
    invocation: ScalarInvocation<'invocation>,
    host: Option<&'invocation mut dyn FunctionHost>,
    argument_aux_data: Option<&'invocation mut dyn ArgumentAuxData>,
    environment: &'a dyn ValueEnvironment,
    args: Args,
    mutable_step_request: MutableStepRequest,
    collation: Option<ResolvedCollation<'a>>,
    encoding: Encoding,
    error: Option<CallbackError>,
    skip_accumulator_load: Option<bool>,
}

enum CallbackError {
    Explicit(DbError),
    ResultSetter(DbError),
}

impl CallbackError {
    fn check(pending: Option<Self>, length_limit: usize, out: &mut Mem<'_>) -> DbResult<()> {
        match pending {
            None => Ok(()),
            Some(Self::Explicit(error)) => Err(error),
            Some(Self::ResultSetter(fallback)) if fallback.code.primary() == ResultCode::NOMEM => {
                Err(error(fallback.code, "value allocation failed"))
            }
            Some(Self::ResultSetter(fallback)) => {
                let text = util::terminated(out.value_text(Encoding::Utf8)?.unwrap_or_default());
                // SQLite's %s starts in a stack buffer. Only growth must fit the limit,
                // including one byte for the NUL terminator.
                if text.len() >= SQLITE_PRINT_BUF_SIZE && text.len() >= length_limit {
                    return Err(fallback);
                }
                Err(DbError::from_bytes(fallback.code, copy_bytes(text)?))
            }
        }
    }
}

impl<'a, 'value> CallbackContext<'a, 'value, '_> {
    fn new(
        out: &'a mut Mem<'value>,
        state: &'a mut Option<Box<dyn Any + Send>>,
        environment: &'a dyn ValueEnvironment,
    ) -> Self {
        Self {
            out,
            state,
            invocation: ScalarInvocation::default(),
            host: None,
            argument_aux_data: None,
            environment,
            args: (),
            mutable_step_request: MutableStepRequest::Unavailable,
            collation: None,
            encoding: environment.connection_encoding(),
            error: None,
            skip_accumulator_load: None,
        }
    }

    fn run_step(mut self, step: &FunctionStep, args: StepArguments<'_, '_>) -> Self {
        match args {
            StepArguments::Shared(args) => {
                let mut ctx = self.with_args(args);
                step(&mut ctx, args);
                ctx.with_args(())
            }
            StepArguments::Live(args) => {
                let mut views = Vec::new();
                if views.try_reserve_exact(args.len()).is_err() {
                    self.set_error(oom());
                    return self;
                }
                views.extend(args.iter().map(Mem::callback_value));
                let mut ctx = self.with_args(views.as_slice());
                ctx.mutable_step_request = MutableStepRequest::Ready;
                step(&mut ctx, &views);
                // The registration adapter requests the real callback. End the
                // immutable argument borrows before lending the same cells mutably.
                let mut ctx = ctx.with_args(());
                let request = std::mem::replace(
                    &mut ctx.mutable_step_request,
                    MutableStepRequest::Unavailable,
                );
                if let MutableStepRequest::Pending(step) = request {
                    let mut ctx = ctx.with_args(args);
                    step(&mut ctx);
                    ctx.with_args(())
                } else {
                    ctx
                }
            }
        }
    }
}

impl<'a, 'value, 'invocation, Args: ArgumentSubtypes>
    CallbackContext<'a, 'value, 'invocation, Args>
{
    fn with_args<T>(self, args: T) -> CallbackContext<'a, 'value, 'invocation, T> {
        CallbackContext {
            out: self.out,
            state: self.state,
            invocation: self.invocation,
            host: self.host,
            argument_aux_data: self.argument_aux_data,
            environment: self.environment,
            args,
            mutable_step_request: self.mutable_step_request,
            collation: self.collation,
            encoding: self.encoding,
            error: self.error,
            skip_accumulator_load: self.skip_accumulator_load,
        }
    }

    fn check_result_size(&self) -> DbResult<()> {
        if self.out.too_big_for_limit(self.result_length_limit()) {
            Err(too_big())
        } else {
            Ok(())
        }
    }

    fn normalize_result(&mut self) -> DbResult<()> {
        if self.out.text || self.out.blob {
            self.check_result_size()?;
            self.out.change_encoding(self.encoding)?;
            self.check_result_size()?;
        }
        Ok(())
    }

    fn publish_owned_result(&mut self, value: Value) -> bool {
        self.out.set_value(value);
        if let Err(error) = self.normalize_result() {
            self.result_setter_failed(error);
            return false;
        }
        true
    }

    fn write_transient_result(&mut self, bytes: &[u8], encoding: Option<Encoding>) -> DbResult<()> {
        if bytes.len() > self.result_length_limit() {
            return Err(too_big());
        }
        self.out
            .copy_transient_bytes(bytes, usize::from(encoding == Some(Encoding::Utf8)))?;
        self.out
            .finish_byte_set(bytes.len(), encoding, false, false)?;
        self.normalize_result()
    }

    fn result_setter_failed(&mut self, error: DbError) {
        if error.code == ResultCode::NOMEM {
            self.set_error_nomem();
            return;
        }
        let fallback = if error.code == ResultCode::TOOBIG {
            match self.out.set_bytes(
                Some(ByteInput::Standard(ByteSource::Static(TOO_BIG_MESSAGE))),
                ByteLength::NulTerminated,
                Some(Encoding::Utf8),
                false,
                true,
                self.result_length_limit(),
            ) {
                Ok(()) => error,
                Err(diagnostic_error) => diagnostic_error,
            }
        } else {
            self.out.set_null();
            error
        };
        self.error = Some(CallbackError::ResultSetter(fallback));
    }

    fn finish(self) -> DbResult<()> {
        let length_limit = self.result_length_limit();
        CallbackError::check(self.error, length_limit, self.out)
    }
}

impl<Args: ArgumentSubtypes> FunctionContext for CallbackContext<'_, '_, '_, Args> {
    fn connection_encoding(&self) -> Encoding {
        self.encoding
    }

    fn connection_error(&self) -> Option<DbError> {
        self.host
            .as_deref()
            .and_then(FunctionHost::connection_error)
    }

    fn like_pattern_length_limit(&self) -> usize {
        match &self.host {
            Some(host) => host.like_pattern_length_limit(),
            None => self.environment.like_pattern_length_limit(),
        }
    }

    fn result_length_limit(&self) -> usize {
        self.environment.length_limit()
    }

    fn format_sql(&mut self, format: &[u8], args: &[FunctionValue<'_>]) -> DbResult<Vec<u8>> {
        format_callback_values(
            self.environment.value_memory().as_ref(),
            self.result_length_limit(),
            format,
            args,
        )
    }

    fn random_bytes(&mut self, output: &mut [u8]) -> DbResult<()> {
        self.host
            .as_deref_mut()
            .ok_or_else(function_host_unavailable)?
            .random_bytes(output)
    }

    fn last_insert_rowid(&self) -> DbResult<i64> {
        self.host
            .as_deref()
            .ok_or_else(function_host_unavailable)?
            .last_insert_rowid()
    }

    fn changes(&self) -> DbResult<i64> {
        self.host
            .as_deref()
            .ok_or_else(function_host_unavailable)?
            .changes()
    }

    fn total_changes(&self) -> DbResult<i64> {
        self.host
            .as_deref()
            .ok_or_else(function_host_unavailable)?
            .total_changes()
    }

    fn extension_loading_allowed(&self) -> bool {
        self.host
            .as_deref()
            .is_some_and(FunctionHost::extension_loading_allowed)
    }

    fn load_extension(&mut self, path: &[u8], entry: Option<&[u8]>) -> DbResult<()> {
        let host = self
            .host
            .as_deref_mut()
            .filter(|host| host.extension_loading_allowed())
            .ok_or_else(sql_extension_loading_denied)?;
        host.load_extension(util::terminated(path), entry.map(util::terminated))
    }

    fn skip_accumulator_load(&mut self) {
        if let Some(skip) = &mut self.skip_accumulator_load {
            *skip = true;
        } else {
            self.set_error(aggregate_step_required());
        }
    }

    fn set_result(&mut self, value: Value) {
        self.publish_owned_result(value);
    }

    fn result_int_real(&mut self) -> DbResult<()> {
        self.out.retag_int_as_int_real();
        Ok(())
    }

    fn set_result_value(&mut self, value: FunctionValue<'_>) {
        let result = self.out.copy_from(value.0).and_then(|()| {
            if self.out.text {
                self.out.change_encoding(self.encoding)?;
            }
            self.check_result_size()
        });
        if let Err(error) = result {
            self.result_setter_failed(error);
        }
    }

    fn set_result_text_with_origin(
        &mut self,
        bytes: Vec<u8>,
        encoding: Encoding,
    ) -> Option<TextOrigin> {
        if !self.publish_owned_result(Value::Text { bytes, encoding })
            || self.out.encoding != encoding
        {
            return None;
        }
        let origin = TextOrigin(Arc::new(()));
        self.out.text_origin = Some(origin.clone());
        Some(origin)
    }

    fn set_result_transient(&mut self, bytes: &[u8], encoding: Option<Encoding>) {
        if let Err(error) = self.write_transient_result(bytes, encoding) {
            self.result_setter_failed(error);
        }
    }

    fn set_result_managed(
        &mut self,
        bytes: Vec<u8>,
        encoding: Option<Encoding>,
        destructor: FuncDestructor,
    ) {
        let length = ByteLength::Exact(bytes.len());
        let result = self
            .out
            .set_owned_bytes_with_destructor(bytes, length, encoding, false, destructor)
            .and_then(|()| self.normalize_result());
        if let Err(error) = result {
            self.result_setter_failed(error);
        }
    }

    fn set_result_pointer(
        &mut self,
        value: Box<dyn Any + Send + Sync>,
        tag: &[u8],
        destructor: Option<FuncDestructor>,
    ) {
        if let Err(error) = self.out.set_boxed_pointer(value, tag, destructor) {
            self.result_setter_failed(error);
        }
    }

    fn set_result_subtype(&mut self, subtype: u8) {
        self.out.set_subtype(Some(subtype));
    }

    fn argument_subtype(&self, index: usize) -> Option<u8> {
        self.args.subtype_at(index)
    }

    fn request_mutable_step(&mut self, step: &MutableFunctionStep) {
        match self.mutable_step_request {
            MutableStepRequest::Ready => {
                self.mutable_step_request = MutableStepRequest::Pending(Arc::clone(step));
            }
            _ => self.set_error(mutable_function_arguments_required()),
        }
    }

    fn set_error(&mut self, error: DbError) {
        self.error = Some(CallbackError::Explicit(error));
    }

    fn set_error_nomem(&mut self) {
        self.out.set_null();
        self.out.connection.record_oom();
        self.set_error(oom());
    }

    fn statement_aux_data(&mut self) -> Option<&mut dyn StatementAuxData> {
        match &mut self.invocation.statement_aux_data {
            Some(store) => Some(&mut **store),
            None => None,
        }
    }

    fn argument_aux_data(&mut self) -> Option<&mut dyn ArgumentAuxData> {
        match &mut self.argument_aux_data {
            Some(store) => Some(&mut **store),
            None => None,
        }
    }

    fn stmt_current_time(&mut self) -> Option<i64> {
        self.invocation
            .stmt_current_time
            .as_mut()
            .and_then(|current_time| current_time())
    }

    fn check_nondeterministic(&self, function: &str) -> DbResult<()> {
        let context = match self.invocation.determinism {
            None => return Ok(()),
            Some(DeterminismRequirement::CheckConstraint) => "a CHECK constraint",
            Some(DeterminismRequirement::GeneratedColumn) => "a generated column",
            Some(DeterminismRequirement::Index) => "an index",
        };
        const PREFIX: &str = "non-deterministic use of ";
        const INFIX: &str = "() in ";
        let mut message = String::new();
        message.try_reserve_exact(
            function
                .len()
                .saturating_add(PREFIX.len() + INFIX.len() + context.len()),
        )?;
        message.push_str(PREFIX);
        message.push_str(function);
        message.push_str(INFIX);
        message.push_str(context);
        Err(DbError::new(ResultCode::ERROR, message))
    }

    fn aggregate_state(&mut self) -> &mut Option<Box<dyn Any + Send>> {
        self.state
    }

    fn collation(&self) -> Option<ResolvedCollation<'_>> {
        self.collation
    }
}

impl<'value> MutableFunctionContext<'value> for CallbackContext<'_, '_, '_, &mut [Mem<'value>]> {
    fn arguments(&self) -> &[Mem<'value>] {
        self.args
    }

    fn arguments_mut(&mut self) -> &mut [Mem<'value>] {
        self.args
    }
}

struct Aggregate {
    state: Option<Box<dyn Any + Send>>,
    finalize: Option<FunctionFinal>,
    connection: ValueConnection,
    scoped: bool,
}

impl Aggregate {
    fn new(
        mem: &Mem<'_>,
        finalize: &FunctionFinal,
        state: Option<Box<dyn Any + Send>>,
        function: &FuncDef,
    ) -> Self {
        Self {
            state,
            finalize: Some(finalize.clone()),
            connection: mem.connection.clone(),
            scoped: function.flags & crate::sqliteint::SQLITE_FUNC_ADAPTER_SCOPED != 0,
        }
    }

    fn run_finalize(&mut self) -> (Mem<'static>, Option<CallbackError>) {
        let mut out = Mem::for_connection(self.connection.clone());
        let mut ctx = CallbackContext::new(&mut out, &mut self.state, &self.connection);
        if let Some(finalize) = self.finalize.take() {
            finalize(&mut ctx);
        }
        let error = ctx.error;
        (out, error)
    }
}

impl Drop for Aggregate {
    fn drop(&mut self) {
        if self.finalize.is_some() {
            // SQLite calls xFinalize during release but does not publish its result or error.
            drop(self.run_finalize());
        }
    }
}

impl Mem<'_> {
    pub fn call_scalar(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
        collation: Option<ResolvedCollation<'_>>,
    ) -> DbResult<()> {
        self.call_scalar_with_invocation(function, args, collation, ScalarInvocation::default())
    }

    /// Run a scalar callback with a borrowed store owned by the executing statement.
    pub fn call_scalar_with_aux_data(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
        collation: Option<ResolvedCollation<'_>>,
        statement_aux_data: &mut dyn StatementAuxData,
    ) -> DbResult<()> {
        self.call_scalar_with_invocation(
            function,
            args,
            collation,
            ScalarInvocation {
                statement_aux_data: Some(statement_aux_data),
                ..ScalarInvocation::default()
            },
        )
    }

    /// Run a scalar callback with the executing statement's invocation services.
    pub fn call_scalar_with_invocation(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
        collation: Option<ResolvedCollation<'_>>,
        invocation: ScalarInvocation<'_>,
    ) -> DbResult<()> {
        self.call_scalar_inner(
            function,
            StepArguments::Shared(args),
            collation,
            ScopedCallbackOptions {
                invocation,
                ..ScopedCallbackOptions::default()
            },
        )
    }

    /// Run a scalar with live connection capabilities alongside statement services.
    pub fn call_scalar_with_host<'invocation>(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
        collation: Option<ResolvedCollation<'_>>,
        invocation: ScalarInvocation<'invocation>,
        host: &'invocation mut dyn FunctionHost,
    ) -> DbResult<()> {
        self.call_scalar_inner(
            function,
            StepArguments::Shared(args),
            collation,
            ScopedCallbackOptions {
                invocation,
                host: Some(host),
                ..ScopedCallbackOptions::default()
            },
        )
    }

    /// Run a scalar with the executing opcode's borrowed argument cache, in
    /// addition to any statement and connection services. The VM owns the
    /// cache and applies the opcode's P1 retention mask after the call, even
    /// when the callback returns an error.
    pub fn call_scalar_with_argument_aux_data<'invocation>(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
        collation: Option<ResolvedCollation<'_>>,
        invocation: ScalarInvocation<'invocation>,
        host: Option<&'invocation mut dyn FunctionHost>,
        argument_aux_data: &'invocation mut dyn ArgumentAuxData,
    ) -> DbResult<()> {
        self.call_scalar_inner(
            function,
            StepArguments::Shared(args),
            collation,
            ScopedCallbackOptions {
                invocation,
                host,
                argument_aux_data: Some(argument_aux_data),
                ..ScopedCallbackOptions::default()
            },
        )
    }

    /// Run a VDBE Function or PureFunc callback. The result starts as SQL NULL
    /// without releasing its prior payload. The payload remains until a result
    /// setter replaces it or the cell is released.
    /// The VM still owns argument auxdata retention for the opcode.
    pub fn call_vdbe_scalar<'invocation>(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
        collation: Option<ResolvedCollation<'_>>,
        invocation: ScalarInvocation<'invocation>,
        host: Option<&'invocation mut dyn FunctionHost>,
        argument_aux_data: Option<&'invocation mut dyn ArgumentAuxData>,
    ) -> DbResult<()> {
        self.call_scalar_inner(
            function,
            StepArguments::Shared(args),
            collation,
            ScopedCallbackOptions {
                invocation,
                host,
                argument_aux_data,
                retain_result_payload: true,
                preserve_no_change: false,
            },
        )
    }

    /// Run a VDBE scalar with exclusive, disjoint argument registers.
    /// Existing callbacks receive read-only views; opted-in callbacks can mutate
    /// the cells directly. The argument slice must not include the result register.
    pub fn call_vdbe_scalar_mut<'invocation>(
        &mut self,
        function: &FuncDef,
        args: &mut [Mem<'_>],
        collation: Option<ResolvedCollation<'_>>,
        invocation: ScalarInvocation<'invocation>,
        host: Option<&'invocation mut dyn FunctionHost>,
        argument_aux_data: Option<&'invocation mut dyn ArgumentAuxData>,
    ) -> DbResult<()> {
        self.call_scalar_inner(
            function,
            StepArguments::Live(args),
            collation,
            ScopedCallbackOptions {
                invocation,
                host,
                argument_aux_data,
                retain_result_payload: true,
                preserve_no_change: false,
            },
        )
    }

    fn call_scalar_inner(
        &mut self,
        function: &FuncDef,
        args: StepArguments<'_, '_>,
        collation: Option<ResolvedCollation<'_>>,
        options: ScopedCallbackOptions<'_>,
    ) -> DbResult<()> {
        let FunctionImplementation::Scalar(callback) = &function.implementation else {
            return Err(error(ResultCode::MISUSE, "scalar callback required"));
        };
        self.call_scoped_callback_inner(
            |ctx| ctx.run_step(callback, args).finish(),
            collation,
            options,
        )
    }

    /// Run a borrowed virtual-table or scalar callback with the normal result
    /// setters and live connection limits, without registering a function or
    /// storing the callback. An error reported through the result context takes
    /// precedence over a direct callback error, as in SQLite's virtual columns.
    pub fn call_scoped_callback<'invocation>(
        &mut self,
        callback: impl FnOnce(&mut dyn FunctionContext, &[FunctionValue<'_>]) -> DbResult<()>,
        args: &[FunctionValue<'_>],
        collation: Option<ResolvedCollation<'_>>,
        invocation: ScalarInvocation<'invocation>,
        host: Option<&'invocation mut dyn FunctionHost>,
        argument_aux_data: Option<&'invocation mut dyn ArgumentAuxData>,
    ) -> DbResult<()> {
        self.call_scoped_callback_inner(
            |ctx| {
                let mut ctx = ctx.with_args(args);
                let result = callback(&mut ctx, args);
                ctx.finish().and(result)
            },
            collation,
            ScopedCallbackOptions {
                invocation,
                host,
                argument_aux_data,
                ..ScopedCallbackOptions::default()
            },
        )
    }

    /// xColumn may leave the caller's no-change marker in place by not setting a result.
    pub fn call_virtual_column(
        &mut self,
        callback: impl FnOnce(&mut dyn FunctionContext) -> DbResult<()>,
    ) -> DbResult<()> {
        self.call_scoped_callback_inner(
            |mut ctx| {
                let result = callback(&mut ctx);
                ctx.finish().and(result)
            },
            None,
            ScopedCallbackOptions {
                preserve_no_change: true,
                ..ScopedCallbackOptions::default()
            },
        )
    }

    fn call_scoped_callback_inner(
        &mut self,
        callback: impl FnOnce(CallbackContext<'_, '_, '_>) -> DbResult<()>,
        collation: Option<ResolvedCollation<'_>>,
        options: ScopedCallbackOptions<'_>,
    ) -> DbResult<()> {
        let connection = self.connection.clone();
        let mut state = None;
        if options.retain_result_payload {
            self.set_vdbe_result_null();
        } else if !options.preserve_no_change || !self.is_no_change() {
            self.set_null();
        }
        let mut ctx = CallbackContext::new(self, &mut state, &connection);
        ctx.collation = collation;
        ctx.invocation = options.invocation;
        ctx.host = options.host;
        ctx.argument_aux_data = options.argument_aux_data;
        callback(ctx)
    }

    pub fn init_aggregate(&mut self, function: &FuncDef) -> DbResult<()> {
        let FunctionImplementation::Aggregate { finalize, .. } = &function.implementation else {
            return Err(error(ResultCode::MISUSE, "aggregate callback required"));
        };
        self.set_null();
        self.cell = Cell::Resource(CellResource::Aggregate(Aggregate::new(
            self, finalize, None, function,
        )));
        Ok(())
    }

    pub fn aggregate_state(&mut self) -> Option<&mut Option<Box<dyn Any + Send>>> {
        if let Cell::Resource(CellResource::Aggregate(aggregate)) = &mut self.cell {
            Some(&mut aggregate.state)
        } else {
            None
        }
    }

    pub fn has_scoped_aggregate_finalizer(&self) -> bool {
        matches!(&self.cell, Cell::Resource(CellResource::Aggregate(aggregate))
            if aggregate.scoped && aggregate.finalize.is_some())
    }

    /// Run xStep and expose its skip signal separately from any callback error.
    pub fn call_aggregate_step(
        &mut self,
        function: &FuncDef,
        args: &[FunctionValue<'_>],
        collation: Option<ResolvedCollation<'_>>,
        host: Option<&mut dyn FunctionHost>,
    ) -> AggregateStepOutcome {
        self.call_aggregate_step_inner(function, StepArguments::Shared(args), collation, host)
    }

    /// Run xStep with exclusive argument registers disjoint from the accumulator.
    /// Changes to the cells are retained even if the callback reports an error.
    pub fn call_aggregate_step_mut(
        &mut self,
        function: &FuncDef,
        args: &mut [Mem<'_>],
        collation: Option<ResolvedCollation<'_>>,
        host: Option<&mut dyn FunctionHost>,
    ) -> AggregateStepOutcome {
        self.call_aggregate_step_inner(function, StepArguments::Live(args), collation, host)
    }

    fn call_aggregate_step_inner(
        &mut self,
        function: &FuncDef,
        args: StepArguments<'_, '_>,
        collation: Option<ResolvedCollation<'_>>,
        host: Option<&mut dyn FunctionHost>,
    ) -> AggregateStepOutcome {
        let rejected = |message| AggregateStepOutcome {
            skip_accumulator_load: false,
            result: Err(error(ResultCode::MISUSE, message)),
        };
        let FunctionImplementation::Aggregate { step, finalize, .. } = &function.implementation
        else {
            return rejected("aggregate callback required");
        };
        if self.is_null() {
            self.set_null();
            self.cell = Cell::Resource(CellResource::Aggregate(Aggregate::new(
                self, finalize, None, function,
            )));
        }
        let Cell::Resource(CellResource::Aggregate(aggregate)) = &mut self.cell else {
            return rejected("aggregate accumulator required");
        };
        let mut out = Mem::for_connection(aggregate.connection.clone());
        let mut ctx = CallbackContext::new(&mut out, &mut aggregate.state, &aggregate.connection);
        ctx.collation = collation;
        ctx.host = host;
        ctx.skip_accumulator_load = Some(false);
        let ctx = ctx.run_step(step, args);
        AggregateStepOutcome {
            skip_accumulator_load: ctx.skip_accumulator_load == Some(true),
            result: ctx.finish(),
        }
    }

    pub fn finalize(&mut self, function: &FuncDef) -> DbResult<()> {
        if self.is_null() {
            self.init_aggregate(function)?;
        }
        let Cell::Resource(CellResource::Aggregate(aggregate)) = &mut self.cell else {
            return Err(error(ResultCode::MISUSE, "aggregate accumulator required"));
        };
        let (out, callback_error) = aggregate.run_finalize();
        *self = out;
        CallbackError::check(callback_error, self.connection.length_limit(), self)
    }

    pub fn agg_value(&mut self, out: &mut Mem<'_>, function: &FuncDef) -> DbResult<()> {
        let FunctionImplementation::Aggregate {
            window: Some(window),
            finalize,
            ..
        } = &function.implementation
        else {
            return Err(error(ResultCode::MISUSE, "window value callback required"));
        };
        let mut empty = None;
        let state = match &mut self.cell {
            Cell::Resource(CellResource::Aggregate(aggregate)) => &mut aggregate.state,
            Cell::Null | Cell::ClearedNull | Cell::RetainedResource { .. } => &mut empty,
            _ => return Err(error(ResultCode::MISUSE, "aggregate accumulator required")),
        };
        if self.connection.memory.is_some() && out.connection.memory.is_none() {
            *out = Mem::for_connection(self.connection.clone());
        } else {
            out.set_null();
        }
        let mut ctx = CallbackContext::new(out, state, &self.connection);
        (window.value)(&mut ctx);
        let result = ctx.finish();
        if empty.is_some() {
            self.cell = Cell::Resource(CellResource::Aggregate(Aggregate::new(
                self, finalize, empty, function,
            )));
        }
        result
    }
}

// Expr transports legacy token IDs without depending on the syntax crate.
const TK_CAST: u8 = 36;
const TK_COLLATE: u8 = 114;
const TK_STRING: u8 = 118;
const TK_NULL: u8 = 122;
const TK_FLOAT: u8 = 154;
const TK_BLOB: u8 = 155;
const TK_INTEGER: u8 = 156;
const TK_VARIABLE: u8 = 157;
const TK_TRUEFALSE: u8 = 171;
const TK_FUNCTION: u8 = 172;
const TK_UPLUS: u8 = 173;
const TK_UMINUS: u8 = 174;
const TK_REGISTER: u8 = 176;
const TK_SPAN: u8 = 181;

fn token(expr: &Expr) -> DbResult<&[u8]> {
    if let ExprLiteral::Token(bytes) = &expr.literal {
        Ok(bytes)
    } else {
        Err(error(
            ResultCode::MISUSE,
            "constant expression is missing its token",
        ))
    }
}

fn left(expr: &Expr) -> DbResult<&Expr> {
    expr.left
        .as_deref()
        .ok_or_else(|| error(ResultCode::MISUSE, "expression is missing its operand"))
}

fn cast_affinity(text: &[u8]) -> Affinity {
    let text = text.split(|&byte| byte == 0).next().unwrap_or_default();
    let contains = |needle: &[u8]| {
        text.windows(needle.len())
            .any(|s| s.eq_ignore_ascii_case(needle))
    };
    if contains(b"int") {
        Affinity::Integer
    } else if contains(b"char") || contains(b"clob") || contains(b"text") {
        Affinity::Text
    } else if contains(b"blob") {
        Affinity::Blob
    } else if contains(b"real") || contains(b"floa") || contains(b"doub") {
        Affinity::Real
    } else {
        Affinity::Numeric
    }
}

fn blob_literal(mem: &mut Mem<'_>, bytes: &[u8], encoding: Encoding) -> DbResult<()> {
    let invalid = || error(ResultCode::MISUSE, "invalid blob literal token");
    let bytes = bytes
        .strip_prefix(b"x'")
        .or_else(|| bytes.strip_prefix(b"X'"))
        .and_then(|bytes| bytes.strip_suffix(b"'"))
        .filter(|bytes| bytes.len() % 2 == 0)
        .ok_or_else(invalid)?;
    let len = bytes.len() / 2;
    mem.grow(len, false)?;
    mem.buffer.resize(len, 0);
    for (out, pair) in mem.buffer.iter_mut().zip(bytes.as_chunks::<2>().0) {
        let high = util::hex_to_int(pair[0]).ok_or_else(invalid)?;
        let low = util::hex_to_int(pair[1]).ok_or_else(invalid)?;
        *out = high << 4 | low;
    }
    mem.cell = Cell::Sql;
    mem.blob = true;
    mem.encoding = encoding;
    mem.len = len;
    Ok(())
}

fn literal(
    mut mem: Mem<'static>,
    expr: &Expr,
    op: u8,
    negate: bool,
    affinity: Affinity,
    encoding: Encoding,
) -> DbResult<Mem<'static>> {
    if let ExprLiteral::Integer(value) = expr.literal {
        let value = i64::from(value);
        mem.set_int64(if negate { -value } else { value });
    } else {
        let bytes = token(expr)?;
        let integer = if op == TK_INTEGER {
            util::dec_or_hex_to_i64(bytes)
        } else {
            IntegerParse::NotInteger(0)
        };
        if let IntegerParse::Exact(integer) = integer {
            mem.set_int64(if negate {
                integer.wrapping_neg()
            } else {
                integer
            });
        } else {
            let len = bytes
                .len()
                .checked_add(usize::from(negate))
                .ok_or_else(oom)?;
            if len > mem.connection.length_limit() {
                return Err(too_big());
            }
            let mut signed = Vec::new();
            let bytes = if negate {
                reserve(&mut signed, len)?;
                signed.push(b'-');
                signed.extend_from_slice(bytes);
                &signed
            } else {
                bytes
            };
            if op == TK_FLOAT {
                mem.set_double(util::atof(bytes).0);
            } else {
                mem.grow(len, false)?;
                mem.buffer.extend_from_slice(bytes);
                mem.cell = Cell::Sql;
                mem.text = true;
                mem.len = len;
            }
        }
    }
    mem.apply_affinity(
        if affinity == Affinity::Blob && op == TK_INTEGER {
            Affinity::Numeric
        } else {
            affinity
        },
        Encoding::Utf8,
    )?;
    if mem.number.is_some() {
        mem.text = false;
    }
    mem.change_encoding(encoding)?;
    Ok(mem)
}

fn value_from_expr_inner(
    env: &dyn ValueEnvironment,
    mut expr: &Expr,
    encoding: Encoding,
    affinity: Affinity,
    stat4: Option<&dyn Stat4Environment>,
) -> DbResult<Option<Mem<'static>>> {
    while matches!(expr.op, ExprOp::Token(TK_UPLUS | TK_SPAN)) {
        expr = left(expr)?;
    }
    let mut op = match expr.op {
        ExprOp::Token(TK_REGISTER) | ExprOp::Register => expr.op2,
        ExprOp::Token(op) => op,
        _ => return Ok(None),
    };
    let mut negate = false;
    if op == TK_UMINUS {
        let operand = left(expr)?;
        if let ExprOp::Token(kind @ (TK_INTEGER | TK_FLOAT)) = operand.op {
            let is_hex = match &operand.literal {
                ExprLiteral::Token(bytes) => bytes.starts_with(b"0x") || bytes.starts_with(b"0X"),
                _ => false,
            };
            if !is_hex {
                expr = operand;
                op = kind;
                negate = true;
            }
        }
    }
    let mut result = Mem::from_environment(env);
    match op {
        TK_STRING | TK_FLOAT | TK_INTEGER => {
            result = literal(result, expr, op, negate, affinity, encoding)?;
        }
        TK_CAST => {
            let Some(mut value) =
                value_from_expr_inner(env, left(expr)?, encoding, Affinity::Blob, stat4)?
            else {
                return Ok(None);
            };
            value.cast(env.cast_affinity(token(expr)?), encoding)?;
            value.apply_affinity(affinity, encoding)?;
            result = value;
        }
        TK_UMINUS => {
            let Some(mut value) =
                value_from_expr_inner(env, left(expr)?, encoding, affinity, stat4)?
            else {
                return Ok(None);
            };
            value.numerify()?;
            match value.number {
                Some(Number::Real(real)) => value.replace_number(Number::Real(-real)),
                Some(Number::Int(i64::MIN) | Number::IntReal(i64::MIN)) => {
                    value.replace_number(Number::Real(-(i64::MIN as f64)));
                }
                Some(Number::Int(int)) => value.replace_number(Number::Int(-int)),
                Some(Number::IntReal(int)) => value.replace_number(Number::IntReal(-int)),
                None => {}
            }
            value.apply_affinity(affinity, encoding)?;
            result = value;
        }
        TK_NULL => {}
        TK_BLOB => {
            let bytes = token(expr)?;
            if bytes.len().saturating_sub(3) / 2 > env.length_limit() {
                return Err(too_big());
            }
            blob_literal(&mut result, bytes, encoding)?;
        }
        TK_TRUEFALSE => {
            result.set_int64(i64::from(token(expr)?.eq_ignore_ascii_case(b"true")));
            result.apply_affinity(affinity, encoding)?;
        }
        TK_FUNCTION => {
            return match stat4 {
                Some(env) => value_from_function(env, expr, encoding, affinity),
                None => Ok(None),
            };
        }
        _ => return Ok(None),
    }
    Ok(Some(result))
}

pub fn value_from_expr(
    env: &dyn ValueEnvironment,
    expr: Option<&Expr>,
    encoding: Encoding,
    affinity: Affinity,
) -> DbResult<Option<Value>> {
    let Some(expr) = expr else {
        return Ok(None);
    };
    let Some(mut value) = value_from_expr_inner(env, expr, encoding, affinity, None)? else {
        return Ok(None);
    };
    if affinity == Affinity::Real
        && matches!(value.number, Some(Number::Int(int)) if !(-(1_i64 << 47)..1_i64 << 47).contains(&int))
    {
        value.realify()?;
    }
    value.into_value().map(Some)
}

/// STAT4 is opt-in. The ordinary constant extractor never invokes SQL functions.
pub trait Stat4Environment: ValueEnvironment {
    fn find_stat4_function(
        &self,
        name: &[u8],
        arity: usize,
        encoding: Encoding,
    ) -> Option<&FuncDef>;
    fn stat4_bound_value(&self, variable: VariableNumber) -> DbResult<Option<Value>>;
}

pub struct Stat4Record<'a> {
    pub key_info: &'a KeyInfo,
    fields: Vec<Value>,
    used: usize,
}

impl Stat4Record<'_> {
    pub fn fields(&self) -> &[Value] {
        &self.fields[..self.used]
    }
}

pub struct ValueNewStat4Ctx<'a, 'record> {
    pub key_info: &'a KeyInfo,
    pub record: &'record mut Option<Stat4Record<'a>>,
    pub index: usize,
}

impl ValueNewStat4Ctx<'_, '_> {
    fn value_new(&mut self) -> DbResult<&mut Value> {
        let KeyInfo::Index { fields, .. } = self.key_info else {
            return Err(error(
                ResultCode::MISUSE,
                "STAT4 requires index key information",
            ));
        };
        if self.index >= fields.len() {
            return Err(error(
                ResultCode::RANGE,
                "STAT4 value exceeds index column count",
            ));
        }
        if self.record.is_none() {
            let mut values = Vec::new();
            values.try_reserve_exact(fields.len()).map_err(|_| oom())?;
            values.resize_with(fields.len(), || Value::Null);
            *self.record = Some(Stat4Record {
                key_info: self.key_info,
                fields: values,
                used: 0,
            });
        }
        let record = self.record.as_mut().expect("record allocated above");
        if !std::ptr::eq(record.key_info, self.key_info) {
            return Err(error(
                ResultCode::MISUSE,
                "STAT4 record belongs to a different index",
            ));
        }
        record.used = self.index + 1;
        record.fields[self.index] = Value::Null;
        Ok(&mut record.fields[self.index])
    }

    pub fn extract(
        &mut self,
        env: &dyn Stat4Environment,
        expr: Option<&Expr>,
        affinity: Affinity,
    ) -> DbResult<bool> {
        let KeyInfo::Index { encoding, .. } = *self.key_info else {
            return Err(error(
                ResultCode::MISUSE,
                "STAT4 requires index key information",
            ));
        };
        if let Some(value) = stat4_expr(env, expr, encoding, affinity, Some(env))? {
            *self.value_new()? = value.into_value()?;
            Ok(true)
        } else {
            Ok(false)
        }
    }
}

fn stat4_expr(
    env: &dyn Stat4Environment,
    expr: Option<&Expr>,
    encoding: Encoding,
    affinity: Affinity,
    functions: Option<&dyn Stat4Environment>,
) -> DbResult<Option<Mem<'static>>> {
    let Some(mut expr) = expr else {
        return Ok(Some(Mem::from_environment(env)));
    };
    while expr.op == ExprOp::Token(TK_COLLATE) {
        expr = left(expr)?;
    }
    if expr.op == ExprOp::Token(TK_VARIABLE) {
        let Some(value) = env.stat4_bound_value(expr.column_or_variable)? else {
            return Ok(None);
        };
        let mut mem = Mem::from_environment(env);
        mem.set_value(value);
        mem.mark_from_bind();
        mem.apply_affinity(affinity, encoding)?;
        return Ok(Some(mem));
    }
    value_from_expr_inner(env, expr, encoding, affinity, functions)
}

fn value_from_function(
    env: &dyn Stat4Environment,
    expr: &Expr,
    encoding: Encoding,
    affinity: Affinity,
) -> DbResult<Option<Mem<'static>>> {
    let args = match &expr.arguments {
        ExprArguments::None => &[][..],
        ExprArguments::List(args) => &args.0,
        ExprArguments::Select(_) => {
            return Err(error(ResultCode::MISUSE, "invalid function arguments"))
        }
    };
    let Some(function) = env.find_stat4_function(token(expr)?, args.len(), encoding) else {
        return Ok(None);
    };
    if function.flags & (SQLITE_FUNC_CONSTANT | SQLITE_FUNC_SLOCHNG) == 0
        || function.flags & (SQLITE_FUNC_NEEDCOLL | SQLITE_FUNC_RUNONLY) != 0
    {
        return Ok(None);
    }
    let FunctionImplementation::Scalar(callback) = &function.implementation else {
        return Ok(None);
    };
    let mut values = Vec::new();
    values.try_reserve_exact(args.len()).map_err(|_| oom())?;
    for arg in args {
        let Some(value) = stat4_expr(env, Some(&arg.expr), encoding, affinity, None)? else {
            return Ok(None);
        };
        values.push(value);
    }
    let mut result = Mem::from_environment(env);
    let mut state = None;
    CallbackContext::new(&mut result, &mut state, env)
        .run_step(callback, StepArguments::Live(&mut values))
        .finish()?;
    result.apply_affinity(affinity, Encoding::Utf8)?;
    result.change_encoding(encoding)?;
    if result.too_big_for_limit(env.length_limit()) {
        return Err(too_big());
    }
    Ok(Some(result))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::malloc::{DbMemory, Heap, GLOBAL_HEAP_TEST};
    use crate::printf::sqlite3_str_accum_init_with_allocator;
    use crate::sqliteint::{
        ArgumentAuxDataStore, ExprOrigin, FuncDefHash, FunctionEncoding, FunctionRegistry,
        KeyCollation, KeyField, StatementAuxDataStore, StrAccum, WindowCallbacks,
    };
    use crate::status::SQLITE_STATUS_MEMORY_USED;
    use std::cell::Cell as Count;

    fn blob(bytes: &[u8]) -> Mem<'_> {
        let mut mem = Mem::default();
        mem.set_str(
            Some(ByteSource::Transient(bytes)),
            ByteLength::Exact(bytes.len()),
            None,
            false,
        )
        .unwrap();
        mem
    }

    fn text_argument(bytes: &[u8]) -> Mem<'static> {
        Mem::from_value(
            Value::Text {
                bytes: bytes.to_vec(),
                encoding: Encoding::Utf8,
            },
            ValueSettings::default(),
        )
    }

    #[test]
    fn value_ref_reads_the_stored_type_and_logical_bytes_without_conversion() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut mem = Mem::default();
        mem.set_int_real(i64::MAX);
        mem.value_text(Encoding::Utf8).unwrap();
        assert_eq!(mem.value_ref().unwrap(), ValueRef::IntReal(i64::MAX));

        mem.set_str(
            Some(ByteSource::Static(&[0, 0xff, 0, 0])),
            ByteLength::NulTerminated,
            Some(Encoding::Utf16Be),
            true,
        )
        .unwrap();
        assert_eq!(
            mem.value_ref().unwrap(),
            ValueRef::Text(&[0, 0xff], Encoding::Utf16Be)
        );
        assert_eq!(mem.cached_text(), Some((&[0, 0xff][..], Encoding::Utf16Be)));

        mem.set_value(Value::ZeroBlob(u64::MAX));
        assert_eq!(mem.cached_text(), None);
        assert_eq!(
            mem.value_ref().unwrap(),
            ValueRef::Blob {
                prefix: &[],
                zero_tail: u64::MAX,
                encoding: Encoding::Utf8,
            }
        );
        mem.set_no_change();
        assert_eq!(mem.value_ref().unwrap(), ValueRef::NoChange);
        mem.set_rowset().unwrap();
        assert_eq!(mem.value_ref().unwrap_err().code, ResultCode::MISUSE);
        let mut copy = Mem::default();
        assert_eq!(
            copy.copy_shared_from(&mut mem).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert!(mem.rowset_mut().is_some());
    }

    #[test]
    fn cached_text_borrows_existing_numeric_rendering() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut mem = Mem::default();
        mem.set_int64(42);
        assert_eq!(mem.cached_text(), None);

        mem.value_text(Encoding::Utf16Be).unwrap();
        assert_eq!(
            mem.cached_text(),
            Some((&[0, b'4', 0, b'2'][..], Encoding::Utf16Be))
        );
        assert_eq!(mem.value_ref().unwrap(), ValueRef::Integer(42));

        mem.soft_null();
        assert_eq!(mem.cached_text(), None);
    }

    #[test]
    fn retag_int_as_int_real_preserves_cached_text_and_metadata() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut mem = Mem::default();
        mem.set_int64(42);
        let text: &[u8] = &[0, b'4', 0, b'2'];
        assert_eq!(mem.value_text(Encoding::Utf16Be).unwrap(), Some(text));
        mem.set_subtype(Some(b'x'));
        mem.mark_from_bind();

        assert!(mem.retag_int_as_int_real());
        assert_eq!(mem.value_ref().unwrap(), ValueRef::IntReal(42));
        assert!(!mem.retag_int_as_int_real());
        assert_eq!(mem.value_ref().unwrap(), ValueRef::IntReal(42));
        assert_eq!(mem.cached_text(), Some((text, Encoding::Utf16Be)));
        assert_eq!(mem.value_text(Encoding::Utf16Be).unwrap(), Some(text));
        assert_eq!(mem.subtype(), Some(b'x'));
        assert!(mem.is_from_bind());
    }

    #[test]
    fn retag_int_as_int_real_does_not_coerce_non_integers() {
        for (value, expected) in [
            (Value::Null, ValueRef::Null),
            (Value::Real(4.25), ValueRef::Real(4.25)),
            (
                Value::Text {
                    bytes: b"42".to_vec(),
                    encoding: Encoding::Utf8,
                },
                ValueRef::Text(b"42", Encoding::Utf8),
            ),
        ] {
            let mut mem = Mem::from_value(value, ValueSettings::default());
            assert!(!mem.retag_int_as_int_real());
            assert_eq!(mem.value_ref().unwrap(), expected);
        }
    }

    #[test]
    fn materialized_blob_mut_updates_existing_storage_without_allocating() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        db.configure_lookaside(0, 0).unwrap();
        let mut mem = Mem::default().with_memory(db.memory());
        mem.set_zero_blob(3);
        mem.expand_blob().unwrap();
        let used = heap.status().value(SQLITE_STATUS_MEMORY_USED);
        heap.hard_heap_limit(used);

        mem.materialized_blob_mut().unwrap()[1] |= 0x40;
        let mut alias = Mem::default();
        alias.copy_shared_from(&mut mem).unwrap();
        assert_eq!(
            mem.materialized_blob_mut().unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            alias.callback_value().borrowed_blob(),
            Some(&[0, 0x40, 0][..])
        );
        drop(alias);

        mem.materialized_blob_mut().unwrap()[1] |= 0x04;
        assert_eq!(
            mem.callback_value().borrowed_blob(),
            Some(&[0, 0x44, 0][..])
        );
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), used);
        assert!(!db.malloc_failed());
    }

    #[test]
    fn materialized_blob_mut_rejects_zero_tails_and_nonwritable_bytes() {
        let mut mem = Mem::from_value(
            Value::BlobWithZeros {
                prefix: vec![0x80, 0],
                tail: u64::MAX,
            },
            ValueSettings::default(),
        );
        assert_eq!(
            mem.materialized_blob_mut().unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            mem.value_ref().unwrap(),
            ValueRef::Blob {
                prefix: &[0x80, 0],
                zero_tail: u64::MAX,
                encoding: Encoding::Utf8,
            }
        );
        mem.set_str(
            Some(ByteSource::Static(b"blob")),
            ByteLength::Exact(4),
            None,
            false,
        )
        .unwrap();
        assert_eq!(
            mem.materialized_blob_mut().unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            mem.callback_value().borrowed_blob(),
            Some(b"blob".as_slice())
        );

        mem.set_value(Value::Text {
            bytes: b"text".to_vec(),
            encoding: Encoding::Utf8,
        });
        // A cached BLOB representation does not make TEXT a writable BLOB.
        mem.value_blob().unwrap();
        assert_eq!(
            mem.materialized_blob_mut().unwrap_err().code,
            ResultCode::MISUSE
        );
        assert_eq!(
            mem.value_ref().unwrap(),
            ValueRef::Text(b"text", Encoding::Utf8)
        );
    }

    #[test]
    fn cleared_null_survives_cell_copies_but_not_value_replacement() {
        let mut source = Mem::default();
        source.set_cleared_null();
        source.soft_null();
        assert!(source.is_null());
        assert_eq!(source.value_ref().unwrap(), ValueRef::Null);

        let mut copy = Mem::default();
        copy.copy_shared_from(&mut source).unwrap();
        assert!(copy.is_cleared_null());
        copy.set_int_real(7);
        assert!(!copy.is_cleared_null());
        assert_eq!(copy.value_ref().unwrap(), ValueRef::IntReal(7));

        copy.copy_from(&source).unwrap();
        assert!(copy.is_cleared_null());
        copy.set_value(Value::Null);
        assert!(!copy.is_cleared_null());
        assert_eq!(copy.into_value().unwrap(), Value::Null);
    }

    #[test]
    fn shared_blob_copy_preserves_lazy_tail_and_detaches_on_write() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut source = Mem::from_bound_value(
            Value::BlobWithZeros {
                prefix: b"a\0".to_vec(),
                tail: 3,
            },
            ValueSettings::default(),
        );
        source.set_subtype(Some(42));
        source.change_encoding(Encoding::Utf16Le).unwrap();
        let limit = ValueLengthLimit::new(4);
        let mut copy = Mem::with_connection_length_limit(
            ValueSettings::default(),
            Encoding::Utf16Be,
            limit.clone(),
        );
        copy.copy_shared_from(&mut source).unwrap();
        assert!(std::ptr::eq(source.bytes(), copy.bytes()));
        assert_eq!(
            copy.value_ref().unwrap(),
            ValueRef::Blob {
                prefix: b"a\0",
                zero_tail: 3,
                encoding: Encoding::Utf16Le,
            }
        );
        assert_eq!(copy.subtype(), Some(42));
        assert!(copy.is_from_bind());
        assert!(copy.too_big());
        limit.set(5);
        assert!(!copy.too_big());

        let mut alias = Mem::default();
        alias.copy_shared_from(&mut copy).unwrap();
        copy.expand_blob().unwrap();
        assert_eq!(copy.value_blob().unwrap(), Some(b"a\0\0\0\0".as_slice()));
        assert_eq!(source.value_ref().unwrap(), alias.value_ref().unwrap());
        source.set_null();
        assert_eq!(
            alias.into_value().unwrap(),
            Value::BlobWithZeros {
                prefix: b"a\0".to_vec(),
                tail: 3,
            }
        );

        copy.set_value(Value::Integer(10));
        assert_eq!(copy.length_limit(), 5);
        assert_eq!(copy.connection.connection_encoding(), Encoding::Utf16Be);
    }

    #[test]
    fn soft_null_hides_external_bytes_without_running_the_destructor() {
        let destroyed = Arc::new(AtomicUsize::new(0));
        let mut source = Mem::default();
        source
            .set_text(
                Some(ByteSource::External {
                    bytes: b"payload",
                    class: TypeId::of::<u32>(),
                    destructor: FuncDestructor::new({
                        let destroyed = Arc::clone(&destroyed);
                        move || {
                            destroyed.fetch_add(1, Ordering::Relaxed);
                        }
                    }),
                }),
                ByteLength::Exact(7),
            )
            .unwrap();
        let mut alias = Mem::default();
        alias.copy_shared_from(&mut source).unwrap();
        source.soft_null();
        assert_eq!(source.value_ref().unwrap(), ValueRef::Null);
        assert_eq!(source.value_blob().unwrap(), None);
        assert_eq!(
            alias.value_ref().unwrap(),
            ValueRef::Text(b"payload", Encoding::Utf8)
        );
        drop(alias);
        assert_eq!(destroyed.load(Ordering::Relaxed), 0);
        source.set_value(Value::Null);
        assert_eq!(destroyed.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn as_integer_only_reads_the_integer_representation() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut integer = Mem::from_value(Value::Integer(i64::MIN), ValueSettings::default());
        assert_eq!(integer.as_integer(), Some(i64::MIN));
        assert!(integer.value_text(Encoding::Utf8).unwrap().is_some());
        assert_eq!(integer.as_integer(), Some(i64::MIN));

        for value in [
            Value::IntReal(42),
            Value::Real(42.0),
            Value::Text {
                bytes: b"42".to_vec(),
                encoding: Encoding::Utf8,
            },
            Value::Blob(b"42".to_vec()),
        ] {
            let mem = Mem::from_value(value, ValueSettings::default());
            assert_eq!(mem.as_integer(), None);
            assert_eq!(mem.int_value(), 42);
        }
        assert_eq!(Mem::default().as_integer(), None);
    }

    #[test]
    fn numeric_affinity_preserves_real_syntax_without_extra_integer_conversion() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        for (text, without_try, with_try) in [
            (
                b"9007199254740993".as_slice(),
                ValueRef::Integer(9_007_199_254_740_993),
                ValueRef::Integer(9_007_199_254_740_993),
            ),
            (b"48.00", ValueRef::Real(48.0), ValueRef::Integer(48)),
            (b"4.8e1", ValueRef::Real(48.0), ValueRef::Integer(48)),
        ] {
            for (try_for_int, expected) in [(false, without_try), (true, with_try)] {
                let mut mem = Mem::from_value(
                    Value::Text {
                        bytes: text.to_vec(),
                        encoding: Encoding::Utf8,
                    },
                    ValueSettings::default(),
                );
                mem.apply_numeric_affinity(try_for_int).unwrap();
                assert_eq!(mem.value_ref().unwrap(), expected);
                assert_eq!(mem.cached_text(), None);
            }
        }
    }

    #[test]
    fn numeric_affinity_keeps_cached_blob_unless_real_is_promoted_to_integer() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let integer = b"+0042".as_slice();
        let decimal = b"+0042.0".as_slice();
        let fractional = b"+0042.5".as_slice();
        for (text, try_for_int, expected, expected_blob) in [
            (integer, true, ValueRef::Integer(42), integer),
            (decimal, false, ValueRef::Real(42.0), decimal),
            (decimal, true, ValueRef::Integer(42), b"42"),
            (fractional, true, ValueRef::Real(42.5), fractional),
        ] {
            let mut mem = blob(text);
            mem.apply_numeric_affinity(try_for_int).unwrap();
            assert!(matches!(mem.value_ref().unwrap(), ValueRef::Blob { .. }));
            assert_eq!(mem.value_text(Encoding::Utf8).unwrap(), Some(text));

            mem.apply_numeric_affinity(try_for_int).unwrap();
            assert_eq!(mem.value_ref().unwrap(), expected);
            assert_eq!(mem.cached_text(), None);
            assert_eq!(mem.value_blob().unwrap(), Some(expected_blob));
        }
    }

    #[test]
    fn numeric_affinity_and_cast_have_different_prefix_and_precision_rules() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let enc = Encoding::Utf8;
        let mut mem = Mem::default();
        for (text, expected) in [
            (b"123e+5 junk".as_slice(), 123),
            (b"9223372036854775808", i64::MAX),
        ] {
            mem.set_text(
                Some(ByteSource::Transient(text)),
                ByteLength::Exact(text.len()),
            )
            .unwrap();
            mem.cast(Affinity::Integer, enc).unwrap();
            assert_eq!(mem.int_value(), expected);
        }
        let mut mem = Mem::from_value(
            Value::Text {
                bytes: b"123e+5 junk".to_vec(),
                encoding: enc,
            },
            ValueSettings::default(),
        );
        mem.apply_affinity(Affinity::Numeric, enc).unwrap();
        assert_eq!(
            mem.value_text(enc).unwrap(),
            Some(b"123e+5 junk".as_slice())
        );
        mem.cast(Affinity::Numeric, enc).unwrap();
        assert_eq!(mem.into_value().unwrap(), Value::Integer(12_300_000));

        let mut mem = Mem::default();
        mem.set_double(i64::MIN as f64);
        mem.integer_affinity(true);
        assert_eq!(
            mem.value_text(enc).unwrap(),
            Some(b"-9.2233720368547758e+18".as_slice())
        );
        mem.integer_affinity(false);
        assert_eq!(mem.into_value().unwrap(), Value::Integer(i64::MIN));

        let mut mem = Mem::default();
        mem.set_double(-0.0);
        mem.integer_affinity(false);
        assert_eq!(mem.real_value().unwrap().to_bits(), (-0.0_f64).to_bits());
        mem.set_double(f64::NAN);
        assert!(mem.boolean_value(true).unwrap());
        assert!(!mem.boolean_value(false).unwrap());
        assert_eq!(mem.boolean_value(-1_i32).unwrap(), -1);
    }

    #[test]
    fn blob_cast_clears_existing_subtype_without_changing_bytes() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let bytes = b"a\0b";
        let mut mem = blob(bytes);
        mem.set_subtype(Some(42));
        mem.cast(Affinity::Blob, Encoding::Utf8).unwrap();
        assert_eq!(mem.subtype(), None);
        assert_eq!(mem.into_value().unwrap(), Value::Blob(bytes.to_vec()));
    }

    #[test]
    fn numeric_text_access_preserves_subtype_on_growth_but_not_reuse() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut mem = Mem::default();
        mem.set_int64(42);
        mem.set_subtype(Some(17));
        assert_eq!(mem.value_text(Encoding::Utf8).unwrap(), Some(&b"42"[..]));
        assert_eq!(mem.subtype(), Some(17));

        mem.set_int64(7);
        mem.set_subtype(Some(17));
        assert_eq!(mem.value_text(Encoding::Utf8).unwrap(), Some(&b"7"[..]));
        assert_eq!(mem.subtype(), None);
    }

    #[test]
    fn encoding_changes_preserve_subtype_and_have_aligned_terminators() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut mem = Mem::default();
        let bytes = [0xfe, 0xff, 0, b'A', 0x55];
        mem.set_str(
            Some(ByteSource::Transient(&bytes)),
            ByteLength::Exact(bytes.len()),
            Some(Encoding::Utf16Le),
            false,
        )
        .unwrap();
        assert_eq!(mem.encoding(), Encoding::Utf16Be);
        assert_eq!(mem.value_bytes(Encoding::Utf16Le).unwrap(), 3);
        assert_eq!(mem.encoding(), Encoding::Utf16Be);
        mem.set_subtype(Some(42));
        assert_eq!(
            mem.terminated_text(Encoding::Utf16Le).unwrap(),
            Some(&[b'A', 0, 0x55, 0, 0, 0][..])
        );
        assert_eq!(
            mem.terminated_text(Encoding::Utf8).unwrap(),
            Some(b"A\0".as_slice())
        );
        assert_eq!(mem.subtype(), Some(42));

        let mut mem = blob(&[b'0', 0, b'2', 0, 0xff, 0x01]);
        mem.change_encoding(Encoding::Utf16Le).unwrap();
        let (real, status) = mem.real_value_rc().unwrap();
        assert_eq!(real, 2.0);
        assert!(status < 0);
    }

    #[test]
    fn external_destructors_fire_once_and_in_set_str_error_order() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let count = Arc::new(AtomicUsize::new(0));
        let tracked = |bytes, expected| ByteSource::External {
            bytes,
            class: TypeId::of::<u32>(),
            destructor: FuncDestructor::new({
                let count = count.clone();
                move || assert_eq!(count.fetch_add(1, Ordering::Relaxed), expected)
            }),
        };
        let mut mem = Mem::new(ValueSettings {
            length_limit: 2,
            ..ValueSettings::default()
        });
        mem.set_text(Some(tracked(b"ok", 1)), ByteLength::Exact(2))
            .unwrap();
        assert!(mem.is_of_class(TypeId::of::<u32>()));
        let error = mem
            .set_text(Some(tracked(b"big", 0)), ByteLength::Exact(3))
            .unwrap_err();
        assert_eq!(error.code, ResultCode::TOOBIG);
        assert!(mem.is_null());
        assert_eq!(count.load(Ordering::Relaxed), 2);

        mem.set_text(Some(tracked(b"xy", 2)), ByteLength::Exact(2))
            .unwrap();
        let mut copy = Mem::default();
        copy.shallow_copy_from(&mem).unwrap();
        assert_eq!(
            copy.terminated_text(Encoding::Utf8).unwrap(),
            Some(b"xy\0".as_slice())
        );
        assert!(!copy.is_of_class(TypeId::of::<u32>()));
        drop(copy);
        assert_eq!(count.load(Ordering::Relaxed), 2);
        mem.set_int64(5);
        assert_eq!(count.load(Ordering::Relaxed), 3);
    }

    #[test]
    fn formatted_text_keeps_its_lookaside_slot_until_the_cell_grows() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        db.configure_lookaside(64, 2).unwrap();
        let backing = heap.status().value(SQLITE_STATUS_MEMORY_USED);
        heap.hard_heap_limit(backing);
        let text = {
            let mut allocator = db.allocator();
            let mut acc = sqlite3_str_accum_init_with_allocator(None, 8, 0, &mut allocator);
            acc.append(b"a\0\xff").unwrap();
            let text = acc.take_text().unwrap().unwrap();
            assert!(!acc.is_malloced());
            acc.append(b"next").unwrap();
            assert_eq!(acc.text(), b"next");
            text
        };
        assert_eq!(db.lookaside_status(false), (1, 2));
        let mut mem = Mem::default();
        mem.set_int64(42);
        mem.adopt_formatted_text(text).unwrap();
        assert_eq!(
            mem.value_ref().unwrap(),
            ValueRef::Text(b"a\0\xff", Encoding::Utf8)
        );
        assert_eq!(
            mem.terminated_text(Encoding::Utf8).unwrap(),
            Some(&b"a\0\xff\0"[..])
        );
        assert_eq!(db.lookaside_status(false).0, 1);
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), backing);

        mem.grow(128, true).unwrap();
        assert_eq!(
            mem.terminated_text(Encoding::Utf8).unwrap(),
            Some(&b"a\0\xff\0"[..])
        );
        assert_eq!(db.lookaside_status(false).0, 0);
    }

    #[test]
    fn formatted_text_adoption_distinguishes_empty_text_from_an_oversize_result() {
        let limit = ValueLengthLimit::new(0);
        let mut mem =
            Mem::with_connection_length_limit(ValueSettings::default(), Encoding::Utf8, limit);
        mem.adopt_formatted_text(StrAccum::new(4, 0).finish().unwrap().bytes)
            .unwrap();
        assert_eq!(
            mem.value_ref().unwrap(),
            ValueRef::Text(b"", Encoding::Utf8)
        );
        assert_eq!(
            mem.terminated_text(Encoding::Utf8).unwrap(),
            Some(&b"\0"[..])
        );

        let mut acc = StrAccum::from_buffer(vec![0; 4], 4, 0);
        acc.append(b"a").unwrap();
        let error = mem
            .adopt_formatted_text(acc.take_text().unwrap().unwrap())
            .unwrap_err();
        assert_eq!(error.code, ResultCode::TOOBIG);
        assert!(mem.is_null());
    }

    #[test]
    fn owned_byte_destructor_moves_with_the_cell_but_is_not_shared() {
        let dropped = Arc::new(AtomicUsize::new(0));
        let mut source = Mem::default();
        source
            .set_owned_bytes_with_destructor(
                b"a\0b!".to_vec(),
                ByteLength::Exact(3),
                None,
                false,
                FuncDestructor::new({
                    let dropped = Arc::clone(&dropped);
                    move || {
                        dropped.fetch_add(1, Ordering::Relaxed);
                    }
                }),
            )
            .unwrap();
        let mut alias = Mem::default();
        alias.copy_shared_from(&mut source).unwrap();
        assert!(std::ptr::eq(source.bytes(), alias.bytes()));
        let mut moved = Mem::default();
        moved.move_from(&mut source);
        drop(source);
        moved.soft_null();
        assert_eq!(dropped.load(Ordering::Relaxed), 0);

        moved.release();
        assert_eq!(dropped.load(Ordering::Relaxed), 1);
        assert_eq!(alias.into_value().unwrap(), Value::Blob(b"a\0b".to_vec()));
        assert_eq!(dropped.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn owned_byte_destructors_run_in_set_str_error_order() {
        let count = Arc::new(AtomicUsize::new(0));
        let destructor = |expected| {
            let count = Arc::clone(&count);
            FuncDestructor::new(move || assert_eq!(count.fetch_add(1, Ordering::Relaxed), expected))
        };
        let mut mem = Mem::new(ValueSettings {
            length_limit: 2,
            ..ValueSettings::default()
        });
        let mut set_text = |bytes, length, expected| {
            mem.set_owned_bytes_with_destructor(
                bytes,
                length,
                Some(Encoding::Utf8),
                false,
                destructor(expected),
            )
        };
        set_text(b"ok\0".to_vec(), ByteLength::NulTerminated, 2).unwrap();
        let error = set_text(b"xy".to_vec(), ByteLength::NulTerminated, 0).unwrap_err();
        assert_eq!(error.code, ResultCode::MISUSE);
        let error = set_text(b"big".to_vec(), ByteLength::Exact(3), 1).unwrap_err();
        assert_eq!(error.code, ResultCode::TOOBIG);
        assert!(mem.is_null());
        assert_eq!(count.load(Ordering::Relaxed), 3);
    }

    #[test]
    fn zeroblob_size_is_lazy_and_copy_or_text_expands_it() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut mem = Mem::from_value(
            Value::BlobWithZeros {
                prefix: vec![0x41],
                tail: 3,
            },
            ValueSettings {
                length_limit: 3,
                ..ValueSettings::default()
            },
        );
        assert!(mem.too_big());
        assert_eq!(mem.value_bytes(Encoding::Utf16Le).unwrap(), 4);
        assert_eq!(mem.zero_tail, Some(3));
        let mut copy = Mem::default();
        copy.copy_from(&mem).unwrap();
        assert_eq!(copy.into_value().unwrap(), Value::Blob(vec![0x41, 0, 0, 0]));
        assert_eq!(
            mem.terminated_text(Encoding::Utf8).unwrap(),
            Some(b"A\0\0\0\0".as_slice())
        );
        mem.set_zero_blob(-1);
        assert_eq!(mem.value_bytes(Encoding::Utf8).unwrap(), 0);
        mem.set_zero_blob(SQLITE_MAX_ALLOCATION_SIZE as i64 + 1);
        assert_eq!(mem.expand_blob().unwrap_err().code, ResultCode::NOMEM);
        assert!(mem.is_null());
    }

    #[test]
    fn value_blob_preserves_bytes_distinguishes_null_and_expands_zero_tails() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let text = [0, b'A', 0, 0];
        let mut mem = Mem::from_value(
            Value::Text {
                bytes: text.to_vec(),
                encoding: Encoding::Utf16Be,
            },
            ValueSettings::default(),
        );
        assert_eq!(mem.value_blob().unwrap(), Some(text.as_slice()));
        assert_eq!(mem.encoding(), Encoding::Utf16Be);

        let mut mem = Mem::from_value(
            Value::BlobWithZeros {
                prefix: vec![0xff, 0x01],
                tail: 2,
            },
            ValueSettings::default(),
        );
        assert_eq!(mem.value_blob().unwrap(), Some(&[0xff, 0x01, 0, 0][..]));
        mem.set_zero_blob(0);
        assert_eq!(mem.value_blob().unwrap(), Some(&[][..]));
        mem.set_null();
        assert_eq!(mem.value_blob().unwrap(), None);

        mem.set_zero_blob(i64::MAX);
        assert_eq!(mem.value_blob().unwrap_err().code, ResultCode::NOMEM);
    }

    #[test]
    fn value_text_uses_the_live_encoding_of_a_blob_cast() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let bytes = [b'A', 0, 0, 0];
        for (encoding, expected) in [
            (Encoding::Utf16Le, b"A\0".as_slice()),
            (Encoding::Utf16Be, "\u{4100}\0".as_bytes()),
        ] {
            let mut cell = Mem::from_value(
                Value::Text {
                    bytes: bytes.to_vec(),
                    encoding,
                },
                ValueSettings::default(),
            );
            cell.cast(Affinity::Blob, encoding).unwrap();
            assert_eq!(cell.value_blob().unwrap(), Some(bytes.as_slice()));
            assert_eq!(cell.value_text(Encoding::Utf8).unwrap(), Some(expected));
        }
    }

    #[test]
    fn owning_a_copy_retains_bytes_but_does_not_take_over_a_pointer_destructor() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut copy = Mem::default();
        {
            let bytes = [b'a', 0, b'b'];
            let source = blob(&bytes);
            copy.copy_from(&source).unwrap();
        }
        assert_eq!(copy.value_bytes(Encoding::Utf8).unwrap(), 3);
        assert_eq!(
            copy.value_text(Encoding::Utf8).unwrap(),
            Some(b"a\0b".as_slice())
        );

        let calls = Arc::new(AtomicUsize::new(0));
        let mut owner = Mem::default();
        let mut moved = Mem::default();
        owner
            .set_pointer(
                7_u32,
                b"id",
                Some(FuncDestructor::new({
                    let calls = calls.clone();
                    move || {
                        calls.fetch_add(1, Ordering::Relaxed);
                    }
                })),
            )
            .unwrap();
        copy.copy_from(&owner).unwrap();
        moved.move_from(&mut owner);
        assert!(owner.is_null());
        assert_eq!(copy.with_pointer(b"id", |value: &u32| *value), Some(7));
        assert_eq!(copy.with_pointer(b"other", |value: &u32| *value), None);
        assert_eq!(copy.value_text(Encoding::Utf8).unwrap(), None);
        for subtype in [None, Some(b'x')] {
            moved.set_subtype(subtype);
            assert_eq!(moved.with_pointer(b"id", |value: &u32| *value), None);
        }
        moved.set_subtype(Some(b'p'));
        assert_eq!(moved.with_pointer(b"id", |value: &u32| *value), Some(7));
        assert_eq!(calls.load(Ordering::Relaxed), 0);
        moved.set_null();
        assert_eq!(calls.load(Ordering::Relaxed), 1);
        assert_eq!(copy.with_pointer(b"id", |value: &u32| *value), None);
    }

    struct Reader {
        reads: Count<usize>,
    }

    const SHORT_READ: ResultCode = ResultCode(ResultCode::IOERR.0 | (2 << 8));

    impl PayloadReader for Reader {
        fn max_record_size(&self) -> u64 {
            8
        }
        fn local_payload(&self) -> &[u8] {
            b"abc"
        }
        fn read_payload(&self, offset: u32, output: &mut [u8]) -> DbResult<()> {
            self.reads.set(self.reads.get() + 1);
            let offset = offset as usize;
            let bytes = b"abcdef"
                .get(offset..offset + output.len())
                .ok_or_else(|| error(SHORT_READ, "test short read"))?;
            output.copy_from_slice(bytes);
            Ok(())
        }
    }

    #[test]
    fn payload_fast_path_borrows_and_fallback_checks_bounds_and_propagates_io() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let reader = Reader {
            reads: Count::new(0),
        };
        let mut mem = Mem::default();
        mem.from_btree_zero_offset(&reader, 3).unwrap();
        assert_eq!(mem.bytes(), b"abc");
        assert_eq!(reader.reads.get(), 0);
        mem.from_btree_zero_offset(&reader, 4).unwrap();
        assert_eq!(mem.bytes(), b"abcd");
        assert_eq!(mem.data()[4..], [0; 8]);
        mem.from_btree(&reader, 4, 2).unwrap();
        assert_eq!(mem.bytes(), b"ef");
        assert_eq!(mem.from_btree(&reader, 5, 2).unwrap_err().code, SHORT_READ);
        assert_eq!(
            mem.from_btree(&reader, u32::MAX, 1).unwrap_err().code,
            ResultCode::CORRUPT
        );
        assert_eq!(reader.reads.get(), 3);
        assert!(mem.is_null());
    }

    #[test]
    fn aggregate_value_keeps_state_and_finalization_installs_result_even_on_error() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let calls = Arc::new(AtomicUsize::new(0));
        let function = FuncDef {
            name: Arc::from(b"aggregate".as_slice()),
            arity: 0,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::new(|_, _| {}),
                finalize: Arc::new({
                    let calls = calls.clone();
                    move |ctx| {
                        calls.fetch_add(1, Ordering::Relaxed);
                        let count = ctx
                            .aggregate_state()
                            .take()
                            .unwrap()
                            .downcast::<i64>()
                            .unwrap();
                        ctx.set_result(Value::Integer(*count + 1));
                        ctx.set_error(error(ResultCode::CONSTRAINT_TRIGGER, "aggregate error"));
                    }
                }),
                window: Some(WindowCallbacks {
                    value: Arc::new(|ctx| {
                        let count = ctx
                            .aggregate_state()
                            .get_or_insert_with(|| Box::new(10_i64))
                            .downcast_mut::<i64>()
                            .unwrap();
                        *count += 1;
                        let result = *count;
                        ctx.set_result(Value::Integer(result));
                        ctx.set_result_subtype(42);
                    }),
                    inverse: Arc::new(|_, _| {}),
                }),
            },
            destructor: None,
        };
        let mut accumulator = Mem::default();
        let mut out = Mem::default();
        accumulator.agg_value(&mut out, &function).unwrap();
        assert_eq!(out.int_value(), 11);
        assert_eq!(out.subtype(), Some(42));
        accumulator.agg_value(&mut out, &function).unwrap();
        assert_eq!(out.int_value(), 12);
        assert_eq!(
            accumulator.finalize(&function).unwrap_err().code,
            ResultCode::CONSTRAINT_TRIGGER
        );
        assert_eq!(accumulator.int_value(), 13);
        accumulator.release();
        assert_eq!(calls.load(Ordering::Relaxed), 1);
        accumulator.init_aggregate(&function).unwrap();
        *accumulator.aggregate_state().unwrap() = Some(Box::new(22_i64));
        accumulator.set_null();
        assert_eq!(calls.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn aggregate_callbacks_enforce_connection_length_and_encoding() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let settings = ValueSettings {
            length_limit: 4,
            ..ValueSettings::default()
        };
        let encoding = Encoding::Utf16Le;
        let text = |bytes: &[u8]| Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        };
        let returns =
            |value: Value| -> FunctionFinal { Arc::new(move |ctx| ctx.set_result(value.clone())) };
        let function = |window, final_result| FuncDef {
            name: Arc::from(b"aggregate".as_slice()),
            arity: 0,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::new(|_, _| {}),
                finalize: returns(final_result),
                window: Some(WindowCallbacks {
                    value: returns(window),
                    inverse: Arc::new(|_, _| {}),
                }),
            },
            destructor: None,
        };
        let mut accumulator = Mem::with_connection_encoding(settings, encoding);
        let mut out = Mem::default();
        let too_large = function(Value::Blob(vec![0; 5]), text(b"abc"));
        assert_eq!(
            accumulator
                .agg_value(&mut out, &too_large)
                .unwrap_err()
                .code,
            ResultCode::TOOBIG
        );
        assert!(out.is_null());
        assert_eq!(
            accumulator.finalize(&too_large).unwrap_err().code,
            ResultCode::TOOBIG
        );
        assert!(accumulator.is_null());

        let fits = function(text(b"ab"), text(b"cd"));
        accumulator.agg_value(&mut out, &fits).unwrap();
        assert_eq!(
            out.into_value().unwrap(),
            Value::Text {
                bytes: b"a\0b\0".to_vec(),
                encoding,
            }
        );
        accumulator.finalize(&fits).unwrap();
        assert_eq!(
            accumulator.into_value().unwrap(),
            Value::Text {
                bytes: b"c\0d\0".to_vec(),
                encoding,
            }
        );
    }

    #[test]
    fn finalizer_enforces_limit_lowered_during_callback() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        for value in [
            Value::Blob(vec![0; 128]),
            Value::Text {
                bytes: vec![b'a'; 33],
                encoding: Encoding::Utf8,
            },
        ] {
            let limit = ValueLengthLimit::new(256);
            let mut accumulator = Mem::with_connection_length_limit(
                ValueSettings::default(),
                Encoding::Utf16Le,
                limit.clone(),
            );
            let function = FuncDef {
                name: Arc::from(b"aggregate".as_slice()),
                arity: 0,
                encoding: Encoding::Utf8,
                flags: 0,
                implementation: FunctionImplementation::Aggregate {
                    step: Arc::new(|_, _| {}),
                    finalize: Arc::new(move |ctx| {
                        assert_eq!(ctx.result_length_limit(), 256);
                        limit.set(64);
                        assert_eq!(ctx.result_length_limit(), 64);
                        ctx.set_result(value.clone());
                    }),
                    window: None,
                },
                destructor: None,
            };
            accumulator.init_aggregate(&function).unwrap();
            assert_eq!(accumulator.finalize(&function).unwrap_err(), too_big());
        }
    }

    #[test]
    fn finalizer_bounds_result_setter_diagnostics_using_live_length_limit() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut text_with_nul = [b'x'; 200];
        text_with_nul[127] = 0;
        let default_message = b"string or blob too big".as_slice();
        for (text, lowered_limit, expected) in [
            ([b'x'; 200].as_slice(), 128, default_message),
            ([b'x'; 128].as_slice(), 128, default_message),
            (text_with_nul.as_slice(), 128, &[b'x'; 127]),
            ([b'x'; 69].as_slice(), 64, &[b'x'; 69]),
            ([b'x'; 70].as_slice(), 64, default_message),
        ] {
            let limit = ValueLengthLimit::new(256);
            let mut accumulator = Mem::with_connection_length_limit(
                ValueSettings::default(),
                Encoding::Utf8,
                limit.clone(),
            );
            let replacement = text.to_vec();
            let function = FuncDef {
                name: Arc::from(b"aggregate".as_slice()),
                arity: 0,
                encoding: Encoding::Utf8,
                flags: 0,
                implementation: FunctionImplementation::Aggregate {
                    step: Arc::new(|_, _| {}),
                    finalize: Arc::new(move |ctx| {
                        ctx.set_result(Value::Blob(vec![0; 300]));
                        ctx.set_result(Value::Text {
                            bytes: replacement.clone(),
                            encoding: Encoding::Utf8,
                        });
                        limit.set(lowered_limit);
                    }),
                    window: None,
                },
                destructor: None,
            };
            let error = accumulator.finalize(&function).unwrap_err();
            assert_eq!(error.code, ResultCode::TOOBIG);
            assert_eq!(error.message_bytes(), expected);
            assert_eq!(accumulator.bytes(), text);
        }
    }

    #[test]
    fn relabeling_a_blob_invalidates_the_old_utf8_terminator() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut mem = Mem::default();
        mem.set_text(Some(ByteSource::Static(b"A\0")), ByteLength::NulTerminated)
            .unwrap();
        mem.cast(Affinity::Blob, Encoding::Utf8).unwrap();
        mem.change_encoding(Encoding::Utf16Le).unwrap();
        assert_eq!(
            mem.terminated_text(Encoding::Utf16Le).unwrap(),
            Some(&b"A\0\0\0"[..])
        );
    }

    #[test]
    fn cast_to_text_expands_zero_tails_before_coercion() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        for (value, expected) in [
            (Value::ZeroBlob(2), &b"\0\0"[..]),
            (
                Value::BlobWithZeros {
                    prefix: vec![b'A'],
                    tail: 2,
                },
                &b"A\0\0"[..],
            ),
        ] {
            let mut mem = Mem::from_value(value, ValueSettings::default());
            mem.cast(Affinity::Text, Encoding::Utf8).unwrap();
            assert_eq!(
                mem.into_value().unwrap(),
                Value::Text {
                    bytes: expected.to_vec(),
                    encoding: Encoding::Utf8
                }
            );
        }
    }

    #[test]
    fn hosted_translation_retains_its_heap_charge_and_honors_sticky_oom() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        db.configure_lookaside(0, 0).unwrap();
        let mut mem = Mem::from_bound_value(
            Value::Text {
                bytes: vec![b'a'; 16],
                encoding: Encoding::Utf8,
            },
            ValueSettings::default(),
        )
        .with_memory(db.memory());
        heap.hard_heap_limit(24);
        assert_eq!(
            mem.value_text(Encoding::Utf16Le).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert!(db.malloc_failed());
        assert_eq!(mem.bytes(), &[b'a'; 16]);
        assert!(mem.is_from_bind());
        heap.hard_heap_limit(0);
        assert_eq!(
            mem.value_text(Encoding::Utf16Le).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(db.allocator().api_exit(ResultCode::OK), ResultCode::NOMEM);
        assert_eq!(
            mem.value_text(Encoding::Utf16Le).unwrap(),
            Some([b'a', 0].repeat(16).as_slice())
        );
        assert!(!mem.is_from_bind());
        assert!(heap.status().value(SQLITE_STATUS_MEMORY_USED) >= 34);
        mem.release();
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 0);
    }

    #[test]
    fn relabelled_blob_keeps_a_compatible_static_terminator_without_allocating() {
        let heap = Heap::new(true);
        let db = DbMemory::new(heap.clone(), Arc::default());
        let mut mem = Mem::default().with_memory(db.memory());
        mem.set_text(Some(ByteSource::Static(b"AB\0\0")), ByteLength::NulTerminated)
            .unwrap();
        mem.cast(Affinity::Blob, Encoding::Utf8).unwrap();
        mem.change_encoding(Encoding::Utf16Le).unwrap();
        heap.hard_heap_limit(1);
        assert_eq!(mem.terminated_text(Encoding::Utf16Le).unwrap(), Some(b"AB\0\0".as_slice()));
        assert!(!db.malloc_failed());
    }

    #[test]
    fn numeric_stringification_only_clears_bind_origin_when_reusing_a_buffer() {
        let bound = Mem::from_bound_value(Value::Integer(42), ValueSettings::default());
        for reuse in [false, true] {
            let mut cell = Mem::default();
            if reuse {
                cell.set_text(Some(ByteSource::Transient(b"buffer")), ByteLength::Exact(6)).unwrap();
            }
            cell.shallow_copy_from(&bound).unwrap();
            assert!(cell.is_from_bind());
            assert_eq!(cell.value_text(Encoding::Utf8).unwrap(), Some(b"42".as_slice()));
            assert_eq!(cell.is_from_bind(), !reuse);
        }
    }

    #[test]
    fn successful_cross_width_translation_clears_bound_origin_but_keeps_subtype() {
        let heap = Heap::new(true);
        let db = DbMemory::new(heap, Arc::default());
        for (start, other, bytes, swapped) in [
            (Encoding::Utf16Le, Encoding::Utf16Be, [b'a', 0], [0, b'a']),
            (Encoding::Utf16Be, Encoding::Utf16Le, [0, b'a'], [b'a', 0]),
        ] {
            let mut mem = Mem::from_bound_value(
                Value::Text {
                    bytes: bytes.to_vec(),
                    encoding: start,
                },
                ValueSettings::default(),
            )
            .with_memory(db.memory());
            mem.set_subtype(Some(7));
            assert_eq!(mem.value_text(start).unwrap(), Some(bytes.as_slice()));
            assert!(mem.callback_value().is_from_bind());
            assert_eq!(mem.value_text(other).unwrap(), Some(swapped.as_slice()));
            assert!(mem.callback_value().is_from_bind());
            assert_eq!(mem.value_text(Encoding::Utf8).unwrap(), Some(&b"a"[..]));
            assert!(!mem.callback_value().is_from_bind());
            assert_eq!(mem.subtype(), Some(7));
        }
    }

    #[test]
    fn hosted_transient_copy_and_release_time_finalizer_share_connection_oom() {
        let heap = Heap::new(true);
        let interrupt = Arc::new(crate::sqliteint::InterruptFlag::default());
        let mut db = DbMemory::new(heap.clone(), interrupt.clone());
        db.configure_lookaside(64, 1).unwrap();
        heap.hard_heap_limit(96);
        let mut mem = Mem::with_connection_encoding(ValueSettings::default(), Encoding::Utf16Le)
            .with_memory(db.memory());
        let bytes = [b'x'; 96];
        assert_eq!(
            mem.set_text(
                Some(ByteSource::Transient(&bytes)),
                ByteLength::Exact(bytes.len())
            )
            .unwrap_err()
            .code,
            ResultCode::NOMEM
        );
        assert!(db.malloc_failed());
        assert_eq!(db.allocator().api_exit(ResultCode::OK), ResultCode::NOMEM);
        let finalize_calls = Arc::new(AtomicUsize::new(0));
        let finalize = Arc::new({
            let finalize_calls = finalize_calls.clone();
            move |ctx: &mut dyn FunctionContext| {
                finalize_calls.fetch_add(1, Ordering::Relaxed);
                ctx.set_result(Value::Text {
                    bytes: vec![b'y'; 48],
                    encoding: Encoding::Utf8,
                });
            }
        });
        let function = FuncDef {
            name: b"aggregate".as_slice().into(),
            arity: 0,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::new(|_, _| {}),
                finalize,
                window: None,
            },
            destructor: None,
        };
        db.set_vm_depth(1);
        mem.init_aggregate(&function).unwrap();
        mem.release();
        assert_eq!(finalize_calls.load(Ordering::Relaxed), 1);
        assert!(mem.is_null());
        assert!(db.malloc_failed());
        assert!(interrupt.load());
    }

    fn aggregate_with_finalizer(finalize: FunctionFinal) -> FuncDef {
        FuncDef {
            name: b"aggregate".as_slice().into(),
            arity: 0,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::new(|_, _| {}),
                finalize,
                window: None,
            },
            destructor: None,
        }
    }

    #[test]
    fn same_encoding_transient_results_obey_the_budget_during_finalize_and_release() {
        let heap = Heap::new(true);
        let interrupt = Arc::new(crate::sqliteint::InterruptFlag::default());
        let mut db = DbMemory::new(heap.clone(), interrupt.clone());
        let used = || heap.status().value(SQLITE_STATUS_MEMORY_USED);
        for encoding in [Some(Encoding::Utf8), None] {
            let function = aggregate_with_finalizer(Arc::new(move |ctx| {
                let bytes = [b'x'; 96];
                if encoding.is_none() {
                    ctx.set_result(Value::Blob(bytes.to_vec()));
                }
                ctx.set_result_transient(&bytes, encoding);
            }));
            let mut mem = Mem::default().with_memory(db.memory());

            heap.hard_heap_limit(64);
            assert_eq!(mem.finalize(&function).unwrap_err().code, ResultCode::NOMEM);
            assert!(mem.is_null());
            assert!(db.malloc_failed());
            assert_eq!(db.allocator().api_exit(ResultCode::OK), ResultCode::NOMEM);

            db.set_vm_depth(1);
            mem.init_aggregate(&function).unwrap();
            mem.release();
            assert!(db.malloc_failed());
            assert!(interrupt.load());
            assert_eq!(used(), 0);
            db.set_vm_depth(0);
            assert_eq!(db.allocator().api_exit(ResultCode::OK), ResultCode::NOMEM);

            heap.hard_heap_limit(0);
            mem.finalize(&function).unwrap();
            assert_eq!(mem.bytes(), &[b'x'; 96]);
            assert_eq!(mem.text, encoding.is_some());
            assert!(used() >= 96);
            mem.release();
            assert_eq!(used(), 0);
        }
    }

    #[test]
    fn release_discards_explicit_nomem_but_keeps_an_allocation_fault() {
        for signal_oom in [false, true] {
            let interrupt = Arc::new(crate::sqliteint::InterruptFlag::default());
            let mut db = DbMemory::new(Heap::new(true), interrupt.clone());
            let mut mem = Mem::default().with_memory(db.memory());
            let function = aggregate_with_finalizer(Arc::new(move |ctx| {
                ctx.set_result(Value::Integer(42));
                if signal_oom {
                    ctx.set_error_nomem();
                } else {
                    ctx.set_error(error(ResultCode::NOMEM, "reported, not allocated"));
                }
            }));

            db.set_vm_depth(1);
            mem.init_aggregate(&function).unwrap();
            mem.release();
            assert!(mem.is_null());
            assert_eq!(db.malloc_failed(), signal_oom);
            assert_eq!(interrupt.load(), signal_oom);

            db.set_vm_depth(0);
            db.allocator().api_exit(ResultCode::OK);
            let error = mem.finalize(&function).unwrap_err();
            if signal_oom {
                assert_eq!(error, oom());
                assert!(mem.is_null());
            } else {
                assert_eq!(error.code, ResultCode::NOMEM);
                assert_eq!(error.message_bytes(), b"reported, not allocated");
                assert_eq!(mem.int_value(), 42);
            }
        }
    }

    #[test]
    fn callback_is_text_distinguishes_borrowed_text_from_blob() {
        let text = Value::Text {
            bytes: b"42".to_vec(),
            encoding: Encoding::Utf8,
        };
        for (value, expected) in [(text, true), (Value::Blob(b"42".to_vec()), false)] {
            let original = Mem::from_value(value, ValueSettings::default());
            let mut borrowed = Mem::default();
            borrowed.shallow_copy_from(&original).unwrap();
            assert_eq!(borrowed.callback_value().is_text(), expected);
        }
        assert!(!Mem::default().callback_value().is_text());
    }

    #[test]
    fn callback_is_text_does_not_count_cached_numeric_text() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        for value in [Value::Integer(42), Value::IntReal(42), Value::Real(4.25)] {
            let mut mem = Mem::from_value(value, ValueSettings::default());
            assert!(mem.value_text(Encoding::Utf8).unwrap().is_some());
            assert!(!mem.callback_value().is_text());

            mem.cast(Affinity::Text, Encoding::Utf8).unwrap();
            assert!(mem.callback_value().is_text());
        }
    }

    #[test]
    fn callback_borrowed_blob_returns_logical_bytes_even_when_empty() {
        let mut original = Mem::default();
        original
            .set_str(
                Some(ByteSource::Owned(b"a\0b".to_vec())),
                ByteLength::Exact(2),
                None,
                false,
            )
            .unwrap();
        let mut borrowed = Mem::default();
        borrowed.shallow_copy_from(&original).unwrap();
        for mem in [&original, &borrowed] {
            assert_eq!(
                mem.callback_value().borrowed_blob(),
                Some(b"a\0".as_slice())
            );
        }

        let empty = Mem::from_value(Value::Blob(Vec::new()), ValueSettings::default());
        assert_eq!(empty.callback_value().borrowed_blob(), Some(b"".as_slice()));
    }

    #[test]
    fn callback_borrowed_blob_rejects_non_blob_storage_classes() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        for value in [
            Value::Null,
            Value::NoChange,
            Value::Integer(42),
            Value::Real(4.25),
        ] {
            let mem = Mem::from_value(value, ValueSettings::default());
            assert_eq!(mem.callback_value().borrowed_blob(), None);
        }

        let mut blob = Mem::from_value(Value::Blob(b"42".to_vec()), ValueSettings::default());
        assert_eq!(
            blob.value_text(Encoding::Utf8).unwrap(),
            Some(b"42".as_slice())
        );
        assert!(blob.callback_value().is_text());
        assert_eq!(blob.callback_value().borrowed_blob(), None);
    }

    #[test]
    fn callback_borrowed_blob_requires_zero_tails_to_be_materialized() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut mem = Mem::from_value(Value::ZeroBlob(3), ValueSettings::default());
        assert_eq!(mem.callback_value().borrowed_blob(), None);

        let mut prefix = Mem::from_value(
            Value::BlobWithZeros {
                prefix: vec![b'a'],
                tail: 2,
            },
            ValueSettings::default(),
        );
        assert_eq!(prefix.callback_value().borrowed_blob(), None);
        prefix.expand_blob().unwrap();
        assert_eq!(
            prefix.callback_value().borrowed_blob(),
            Some(b"a\0\0".as_slice())
        );

        mem.set_zero_blob(0);
        assert_eq!(mem.callback_value().borrowed_blob(), None);
        mem.expand_blob().unwrap();
        assert_eq!(mem.callback_value().borrowed_blob(), Some(b"".as_slice()));
    }

    fn scalar(name: &[u8], implementation: FunctionStep) -> FuncDef {
        FuncDef {
            name: Arc::from(name),
            arity: -1,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Scalar(implementation),
            destructor: None,
        }
    }

    #[test]
    fn mutable_scalar_converts_registers_for_a_later_immutable_callback() {
        let enc = Encoding::Utf8;
        let builtins = FuncDefHash::default();
        let mut registry = FunctionRegistry::default();
        registry
            .create_func(
                &builtins,
                FuncDef {
                    name: Arc::from(b"convert".as_slice()),
                    arity: 2,
                    encoding: enc,
                    flags: 0,
                    implementation: FunctionImplementation::scalar_mut(Arc::new(|ctx| {
                        let [integer, real] = ctx.arguments_mut() else {
                            panic!("expected two argument registers");
                        };
                        integer.apply_numeric_affinity(false).unwrap();
                        real.apply_numeric_affinity(false).unwrap();
                        assert_eq!(integer.value_ref().unwrap(), ValueRef::Integer(42));
                        assert_eq!(real.value_ref().unwrap(), ValueRef::Real(3.5));
                        assert_eq!(ctx.argument_subtype(0), Some(74));
                        let time = ctx.stmt_current_time().unwrap();
                        ctx.set_result(Value::Integer(time));
                    })),
                    destructor: None,
                },
                FunctionEncoding::One(enc),
                false,
                false,
                || panic!("a new function does not expire statements"),
            )
            .unwrap();
        let convert = registry
            .find_function(&builtins, b"CONVERT", 2, enc, false)
            .callable()
            .unwrap();
        let observe = scalar(
            b"observe",
            Arc::new(|ctx, args| {
                assert!(!args[0].is_text() && !args[1].is_text());
                assert_eq!(args[0].int_value(), 42);
                assert_eq!(ctx.argument_subtype(0), Some(74));
                ctx.set_result_value(args[1]);
            }),
        );
        let mut registers = [text_argument(b"42"), text_argument(b"3.5"), Mem::default()];
        let (args, result) = registers.split_at_mut(2);
        args[0].set_subtype(Some(74));
        let out = &mut result[0];
        let views = [args[0].callback_value(), args[1].callback_value()];
        assert_eq!(
            out.call_scalar(convert, &views, None).unwrap_err().code,
            ResultCode::MISUSE
        );
        assert!(views.iter().all(|arg| arg.is_text()));
        out.call_vdbe_scalar_mut(
            convert,
            args,
            None,
            ScalarInvocation {
                stmt_current_time: Some(&mut || Some(123)),
                ..ScalarInvocation::default()
            },
            None,
            None,
        )
        .unwrap();
        assert_eq!(out.value_ref().unwrap(), ValueRef::Integer(123));
        out.call_vdbe_scalar_mut(
            &observe,
            args,
            None,
            ScalarInvocation::default(),
            None,
            None,
        )
        .unwrap();
        assert_eq!(out.value_ref().unwrap(), ValueRef::Real(3.5));
    }

    struct TestFunctionHost {
        diagnostic: Option<DbError>,
        like_limit: usize,
        counters: [i64; 3],
        authorized: bool,
        loads: usize,
        random_fails: bool,
    }

    impl FunctionHost for TestFunctionHost {
        fn connection_error(&self) -> Option<DbError> {
            self.diagnostic.clone()
        }

        fn like_pattern_length_limit(&self) -> usize {
            self.like_limit
        }

        fn random_bytes(&mut self, output: &mut [u8]) -> DbResult<()> {
            if self.random_fails {
                return Err(error(ResultCode::IOERR, "entropy provider failed"));
            }
            for (index, byte) in output.iter_mut().enumerate() {
                *byte = (self.like_limit + index) as u8;
            }
            Ok(())
        }

        fn last_insert_rowid(&self) -> DbResult<i64> {
            Ok(self.counters[0])
        }

        fn changes(&self) -> DbResult<i64> {
            Ok(self.counters[1])
        }

        fn total_changes(&self) -> DbResult<i64> {
            Ok(self.counters[2])
        }

        fn extension_loading_allowed(&self) -> bool {
            self.authorized
        }

        fn load_extension(&mut self, path: &[u8], entry: Option<&[u8]>) -> DbResult<()> {
            assert_eq!(path, b"extension-\xff");
            assert_eq!(entry, Some(b"init".as_slice()));
            self.loads += 1;
            Err(DbError::from_bytes(
                ResultCode::CANTOPEN,
                b"cannot open \xff".as_slice(),
            ))
        }
    }

    #[test]
    fn scalar_host_services_are_live_scoped_and_fail_closed() {
        let probe = scalar(
            b"host_probe",
            Arc::new(|ctx, _| {
                assert_eq!(ctx.connection_encoding(), Encoding::Utf16Be);
                let mut random = [0; 2];
                if let Err(error) = ctx.random_bytes(&mut random) {
                    assert_eq!(random, [0; 2]);
                    ctx.set_error(error);
                    return;
                }
                let limit = ctx.like_pattern_length_limit();
                assert_eq!(random, [limit as u8, (limit + 1) as u8]);
                let rowid = ctx.last_insert_rowid().unwrap();
                assert_eq!(ctx.changes().unwrap(), rowid + 1);
                assert_eq!(ctx.total_changes().unwrap(), rowid + 2);
                ctx.set_result(Value::Integer(rowid + limit as i64));
            }),
        );
        let mut out = Mem::with_connection_encoding(ValueSettings::default(), Encoding::Utf16Be);
        let mut host = TestFunctionHost {
            diagnostic: None,
            like_limit: 7,
            counters: [-10, -9, -8],
            authorized: false,
            loads: 0,
            random_fails: false,
        };
        for (limit, rowid) in [(7, -10), (18, 20)] {
            host.like_limit = limit;
            host.counters = [rowid, rowid + 1, rowid + 2];
            out.call_scalar_with_host(&probe, &[], None, ScalarInvocation::default(), &mut host)
                .unwrap();
            assert_eq!(out.int_value(), rowid + limit as i64);
        }
        host.random_fails = true;
        assert_eq!(
            out.call_scalar_with_host(&probe, &[], None, ScalarInvocation::default(), &mut host)
                .unwrap_err(),
            error(ResultCode::IOERR, "entropy provider failed")
        );
        assert_eq!(
            out.call_scalar(&probe, &[], None).unwrap_err(),
            function_host_unavailable()
        );

        let load = scalar(
            b"load",
            Arc::new(|ctx, _| {
                let allowed = ctx.extension_loading_allowed();
                let failure = ctx
                    .load_extension(b"extension-\xff\0ignored", Some(b"init\0ignored"))
                    .unwrap_err();
                assert_eq!(allowed, failure.code == ResultCode::CANTOPEN);
                ctx.set_error(failure);
            }),
        );
        for allowed in [false, true] {
            host.authorized = allowed;
            let failure = out
                .call_scalar_with_host(&load, &[], None, ScalarInvocation::default(), &mut host)
                .unwrap_err();
            if allowed {
                assert_eq!(failure.code, ResultCode::CANTOPEN);
                assert_eq!(failure.message_bytes(), b"cannot open \xff");
            } else {
                assert_eq!(failure, sql_extension_loading_denied());
            }
            assert_eq!(host.loads, usize::from(allowed));
        }
        assert_eq!(
            out.call_scalar(&load, &[], None).unwrap_err(),
            sql_extension_loading_denied()
        );
    }

    #[test]
    fn callback_connection_diagnostic_is_independent_of_its_result_error() {
        let callback_error = error(ResultCode::ERROR, "callback failure");
        let probe = |expected: Option<DbError>| {
            let callback_error = callback_error.clone();
            scalar(
                b"diagnostic_probe",
                Arc::new(move |ctx, _| {
                    assert_eq!(ctx.connection_error(), expected);
                    ctx.set_error(callback_error.clone());
                    assert_eq!(ctx.connection_error(), expected);
                }),
            )
        };
        let diagnostic = DbError::from_bytes(
            ResultCode::CONSTRAINT_TRIGGER,
            b"connection failure: \xff".as_slice(),
        );
        let mut host = TestFunctionHost {
            diagnostic: None,
            like_limit: 0,
            counters: [0; 3],
            authorized: false,
            loads: 0,
            random_fails: false,
        };
        let mut out = Mem::default();
        assert_eq!(
            out.call_scalar(&probe(None), &[], None),
            Err(callback_error.clone())
        );
        for expected in [None, Some(diagnostic), None] {
            host.diagnostic = expected.clone();
            assert_eq!(
                out.call_scalar_with_host(
                    &probe(expected.clone()),
                    &[],
                    None,
                    ScalarInvocation::default(),
                    &mut host,
                ),
                Err(callback_error.clone())
            );
            assert_eq!(host.diagnostic, expected);
        }
    }

    #[test]
    fn scoped_callback_applies_live_result_limit_before_direct_error() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let limit = ValueLengthLimit::new(128);
        let mut out = Mem::with_connection_length_limit(
            ValueSettings::default(),
            Encoding::Utf8,
            limit.clone(),
        );
        let mut bytes = [0; 80];
        let direct_error = error(ResultCode::IOERR, "column read failed");
        assert_eq!(
            out.call_scoped_callback(
                |ctx, _| {
                    bytes[0] = 42;
                    assert_eq!(ctx.result_length_limit(), 128);
                    limit.set(64);
                    ctx.set_result_transient(&bytes, None);
                    Err(direct_error.clone())
                },
                &[],
                None,
                ScalarInvocation::default(),
                None,
                None,
            ),
            Err(too_big())
        );
        assert_eq!(bytes[0], 42);
        assert_eq!(
            out.call_scoped_callback(
                |_, _| Err(direct_error.clone()),
                &[],
                None,
                ScalarInvocation::default(),
                None,
                None,
            ),
            Err(direct_error)
        );
    }

    #[test]
    fn vdbe_scalar_releases_external_result_at_the_setter_not_callback_entry() {
        for retain in [false, true] {
            let destroyed = Arc::new(AtomicUsize::new(0));
            let mut out = Mem::default();
            out.set_text(
                Some(ByteSource::External {
                    bytes: b"old result",
                    class: TypeId::of::<u32>(),
                    destructor: FuncDestructor::new({
                        let destroyed = Arc::clone(&destroyed);
                        move || {
                            destroyed.fetch_add(1, Ordering::Relaxed);
                        }
                    }),
                }),
                ByteLength::Exact(b"old result".len()),
            )
            .unwrap();
            let write_result = scalar(
                b"write_result",
                Arc::new({
                    let destroyed = Arc::clone(&destroyed);
                    move |ctx, _| {
                        assert_eq!(destroyed.load(Ordering::Relaxed), usize::from(!retain));
                        ctx.set_result(Value::Integer(42));
                        assert_eq!(destroyed.load(Ordering::Relaxed), 1);
                    }
                }),
            );
            if retain {
                out.call_vdbe_scalar(
                    &write_result,
                    &[],
                    None,
                    ScalarInvocation::default(),
                    None,
                    None,
                )
                .unwrap();
            } else {
                out.call_scalar(&write_result, &[], None).unwrap();
            }
            assert_eq!(out.value_ref().unwrap(), ValueRef::Integer(42));
            drop(out);
            assert_eq!(destroyed.load(Ordering::Relaxed), 1);
        }
    }

    #[test]
    fn vdbe_scalar_without_result_hides_pointer_until_cell_release() {
        let destroyed = Arc::new(AtomicUsize::new(0));
        let mut out = Mem::default();
        out.set_pointer(
            42_u32,
            b"test",
            Some(FuncDestructor::new({
                let destroyed = Arc::clone(&destroyed);
                move || {
                    destroyed.fetch_add(1, Ordering::Relaxed);
                }
            })),
        )
        .unwrap();
        let no_result = scalar(
            b"no_result",
            Arc::new({
                let destroyed = Arc::clone(&destroyed);
                move |_, _| assert_eq!(destroyed.load(Ordering::Relaxed), 0)
            }),
        );
        for _ in 0..2 {
            out.call_vdbe_scalar(
                &no_result,
                &[],
                None,
                ScalarInvocation::default(),
                None,
                None,
            )
            .unwrap();
            assert_eq!(out.value_ref().unwrap(), ValueRef::Null);
            assert_eq!(out.subtype(), None);
            assert!(matches!(
                out.callback_value().to_sql_result(),
                Ok(Value::Null)
            ));
            out.set_subtype(Some(POINTER_SUBTYPE));
            assert_eq!(out.with_pointer(b"test", |value: &u32| *value), None);
        }
        assert_eq!(destroyed.load(Ordering::Relaxed), 0);
        out.release();
        assert_eq!(destroyed.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn callback_format_uses_sql_coercions_and_the_live_length_limit() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        const EXPECTED: &[u8] = b"  42|9223372036854775807|2.5|'a''\xff'|NULL";
        let limit = ValueLengthLimit::new(EXPECTED.len() + 1);
        let render = scalar(
            b"format",
            Arc::new({
                let limit = limit.clone();
                move |ctx, args| {
                    let format = b"%n%*d|%d|%g|%Q|%Q\0ignored";
                    assert_eq!(ctx.format_sql(format, args).unwrap(), EXPECTED);
                    limit.set(EXPECTED.len());
                    let failure = ctx.format_sql(format, args).unwrap_err();
                    ctx.set_error(failure);
                }
            }),
        );
        let settings = ValueSettings::default();
        let utf8 = |text: &[u8]| Value::Text {
            bytes: text.to_vec(),
            encoding: Encoding::Utf8,
        };
        let inputs = [
            utf8(b"4"),
            utf8(b"42x"),
            Value::Integer(i64::MAX),
            Value::Text {
                bytes: b"\x002\x00.\x005".to_vec(),
                encoding: Encoding::Utf16Be,
            },
            utf8(b"a'\xff\0tail"),
        ]
        .map(|value| Mem::from_value(value, settings));
        let args = inputs.each_ref().map(Mem::callback_value);
        let mut out = Mem::with_connection_length_limit(settings, Encoding::Utf8, limit);
        assert_eq!(
            out.call_scalar(&render, &args, None).unwrap_err(),
            too_big()
        );
        assert_eq!(inputs[3].encoding(), Encoding::Utf16Be);
    }

    #[test]
    fn callback_format_oom_uses_the_connection_budget() {
        let heap = Heap::new(true);
        heap.hard_heap_limit(32);
        let db = DbMemory::new(heap, Arc::default());
        let mut out = Mem::default().with_memory(db.memory());
        let render = scalar(
            b"format",
            Arc::new(|ctx, args| {
                assert!(ctx.format_sql(b"", args).unwrap().is_empty());
                let failure = ctx.format_sql(b"%064d", args).unwrap_err();
                ctx.set_error(failure);
            }),
        );
        assert_eq!(
            out.call_scalar(&render, &[], None).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert!(db.memory().malloc_failed());
    }

    #[test]
    fn aggregate_step_skip_is_per_row_and_survives_callback_error() {
        let function = FuncDef {
            name: Arc::from(b"aggregate".as_slice()),
            arity: 1,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::new(|ctx, args| match args[0].int_value() {
                    0 => ctx.skip_accumulator_load(),
                    -1 => {
                        ctx.skip_accumulator_load();
                        ctx.set_error(error(ResultCode::ERROR, "failed after skip"));
                    }
                    value => *ctx.aggregate_state() = Some(Box::new(value)),
                }),
                finalize: Arc::new(|ctx| {
                    let value = ctx.aggregate_state().take().unwrap();
                    ctx.set_result(Value::Integer(*value.downcast::<i64>().unwrap()));
                }),
                window: None,
            },
            destructor: None,
        };
        let mut accumulator = Mem::default();
        for (input, skip) in [(0, true), (-1, true), (42, false), (0, true)] {
            let value = Mem::from_value(Value::Integer(input), ValueSettings::default());
            let outcome =
                accumulator.call_aggregate_step(&function, &[value.callback_value()], None, None);
            assert_eq!(outcome.skip_accumulator_load, skip);
            if input == -1 {
                assert_eq!(
                    outcome.result.unwrap_err(),
                    error(ResultCode::ERROR, "failed after skip")
                );
            } else {
                outcome.result.unwrap();
            }
        }
        accumulator.finalize(&function).unwrap();
        assert_eq!(accumulator.int_value(), 42);
    }

    #[test]
    fn mutable_aggregate_step_keeps_live_conversion_and_skip_on_error() {
        let function = FuncDef {
            name: Arc::from(b"sum_nonnegative".as_slice()),
            arity: 1,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::aggregate_mut(
                Arc::new(|ctx| {
                    let arg = &mut ctx.arguments_mut()[0];
                    arg.apply_numeric_affinity(false).unwrap();
                    let value = arg.int_value();
                    if value < 0 {
                        ctx.skip_accumulator_load();
                        ctx.set_error(error(ResultCode::ERROR, "negative argument"));
                    } else {
                        let state = ctx.aggregate_state().get_or_insert_with(|| Box::new(0_i64));
                        *state.downcast_mut::<i64>().unwrap() += value;
                    }
                }),
                Arc::new(|ctx| {
                    let sum = ctx.aggregate_state().take().unwrap();
                    ctx.set_result(Value::Integer(*sum.downcast::<i64>().unwrap()));
                }),
                None,
            ),
            destructor: None,
        };
        let mut accumulator = Mem::default();
        for (input, value) in [(b"8".as_slice(), 8), (b"-2", -2), (b"3", 3)] {
            let mut args = [text_argument(input)];
            let outcome = accumulator.call_aggregate_step_mut(&function, &mut args, None, None);
            assert_eq!(args[0].value_ref().unwrap(), ValueRef::Integer(value));
            assert_eq!(outcome.skip_accumulator_load, value < 0);
            if value < 0 {
                assert_eq!(
                    outcome.result.unwrap_err(),
                    error(ResultCode::ERROR, "negative argument")
                );
            } else {
                outcome.result.unwrap();
            }
        }
        accumulator.finalize(&function).unwrap();
        assert_eq!(accumulator.int_value(), 11);
    }

    #[test]
    fn callback_text_origin_distinguishes_byte_equal_results_and_follows_aliases() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        const KEY: i32 = -1;
        const TEXT: &[u8] = b"\"rendered\"";
        let render = scalar(
            b"render",
            Arc::new(|ctx, _| {
                let origin = ctx
                    .set_result_text_with_origin(TEXT.to_vec(), Encoding::Utf8)
                    .unwrap();
                ctx.statement_aux_data()
                    .unwrap()
                    .insert(KEY, Box::new(origin))
                    .unwrap();
                ctx.set_result_subtype(74);
            }),
        );
        let mut store = StatementAuxDataStore::default();
        let mut rendered = Mem::default();
        rendered
            .call_scalar_with_aux_data(&render, &[], None, &mut store)
            .unwrap();
        let origin = store
            .get_mut(KEY)
            .unwrap()
            .downcast_ref::<TextOrigin>()
            .unwrap()
            .clone();
        assert_eq!(rendered.callback_value().text_origin(), Some(&origin));

        let mut equal = Mem::from_value(
            Value::Text {
                bytes: TEXT.to_vec(),
                encoding: Encoding::Utf8,
            },
            ValueSettings::default(),
        );
        equal.set_subtype(Some(74));
        assert_eq!(equal.callback_value().text_origin(), None);
        equal
            .call_scalar_with_aux_data(&render, &[], None, &mut store)
            .unwrap();
        assert_eq!(equal.bytes(), rendered.bytes());
        assert_ne!(equal.callback_value().text_origin(), Some(&origin));

        let mut alias = rendered.callback_value().copy_cell().unwrap();
        assert_eq!(alias.callback_value().text_origin(), Some(&origin));
        assert_eq!(alias.value_text(Encoding::Utf8).unwrap(), Some(TEXT));
        assert_eq!(alias.callback_value().text_origin(), Some(&origin));
        let mut copy = Mem::default();
        copy.copy_from(&alias).unwrap();
        assert_eq!(copy.callback_value().text_origin(), Some(&origin));
        let mut moved = Mem::default();
        moved.move_from(&mut copy);
        moved.set_subtype(None);
        assert_eq!(moved.callback_value().text_origin(), Some(&origin));
        assert_eq!(copy.callback_value().text_origin(), None);

        alias.change_encoding(Encoding::Utf16Le).unwrap();
        assert_eq!(alias.callback_value().text_origin(), None);
        assert_eq!(alias.callback_value().subtype(), Some(74));
        moved
            .set_text(
                Some(ByteSource::Static(TEXT)),
                ByteLength::Exact(TEXT.len()),
            )
            .unwrap();
        assert_eq!(moved.callback_value().text_origin(), None);
        assert_eq!(rendered.callback_value().text_origin(), Some(&origin));
    }

    #[test]
    fn callback_text_origin_is_not_published_for_transcoded_or_oversized_text() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        const TEXT: &[u8] = b"transcoded result";
        let encoded_len = TEXT.len() * 2;
        let render = scalar(
            b"render",
            Arc::new(|ctx, _| {
                assert_eq!(
                    ctx.set_result_text_with_origin(TEXT.to_vec(), Encoding::Utf8),
                    None
                );
            }),
        );
        let limit = ValueLengthLimit::new(encoded_len);
        let mut out = Mem::with_connection_length_limit(
            ValueSettings::default(),
            Encoding::Utf16Le,
            limit.clone(),
        );
        out.call_scalar(&render, &[], None).unwrap();
        assert_eq!(out.bytes().len(), encoded_len);
        assert_eq!(out.encoding(), Encoding::Utf16Le);
        assert_eq!(out.callback_value().text_origin(), None);
        limit.set(encoded_len - 1);
        assert_eq!(out.call_scalar(&render, &[], None).unwrap_err(), too_big());
        assert_eq!(out.callback_value().text_origin(), None);
    }

    #[test]
    fn scalar_statement_aux_data_is_shared_across_callbacks_but_not_executions() {
        const KEY: i32 = -1;
        let seed = scalar(
            b"seed",
            Arc::new(|ctx, _| {
                ctx.statement_aux_data()
                    .unwrap()
                    .insert(KEY, Box::new(41i64))
                    .unwrap();
            }),
        );
        let bump = scalar(
            b"bump",
            Arc::new(|ctx, _| {
                let Some(store) = ctx.statement_aux_data() else {
                    ctx.set_result(Value::Integer(-1));
                    return;
                };
                if let Some(value) = store.get_mut(KEY) {
                    let count = value.downcast_mut::<i64>().unwrap();
                    *count += 1;
                    let result = *count;
                    ctx.set_result(Value::Integer(result));
                }
            }),
        );
        let mut store = StatementAuxDataStore::default();
        let mut other_store = StatementAuxDataStore::default();
        let mut first = Mem::default();
        let mut result = Mem::default();
        first
            .call_scalar_with_aux_data(&seed, &[], None, &mut store)
            .unwrap();
        for expected in [42, 43] {
            result
                .call_scalar_with_aux_data(&bump, &[], None, &mut store)
                .unwrap();
            assert_eq!(result.int_value(), expected);
        }
        result
            .call_scalar_with_aux_data(&bump, &[], None, &mut other_store)
            .unwrap();
        assert!(result.is_null());
        result.call_scalar(&bump, &[], None).unwrap();
        assert_eq!(result.int_value(), -1);

        store.clear();
        result
            .call_scalar_with_aux_data(&bump, &[], None, &mut store)
            .unwrap();
        assert!(result.is_null());
    }

    #[test]
    fn scalar_argument_aux_data_is_scoped_to_the_borrowed_call_site() {
        let probe = scalar(
            b"cache_probe",
            Arc::new(|ctx, _| {
                let Some(cache) = ctx.argument_aux_data() else {
                    return;
                };
                let calls = if let Some(state) = cache.get_mut(0) {
                    let calls = state.downcast_mut::<i64>().unwrap();
                    *calls += 1;
                    *calls
                } else {
                    cache.insert(0, Box::new(1i64)).unwrap();
                    1
                };
                let statement_value = *ctx
                    .statement_aux_data()
                    .unwrap()
                    .get_mut(-1)
                    .unwrap()
                    .downcast_mut::<i64>()
                    .unwrap();
                let clock = ctx.stmt_current_time().unwrap();
                let rowid = ctx.last_insert_rowid().unwrap();
                ctx.set_result(Value::Integer(statement_value + clock + rowid + calls));
            }),
        );
        let mut result = Mem::default();
        let mut statement = StatementAuxDataStore::default();
        statement.insert(-1, Box::new(100i64)).unwrap();
        let mut clock = || Some(10);
        let mut host = TestFunctionHost {
            diagnostic: None,
            like_limit: 0,
            counters: [20, 0, 0],
            authorized: false,
            loads: 0,
            random_fails: false,
        };
        let arg = Mem::default();
        let args = [arg.callback_value()];
        let mut invoke = |site: &mut ArgumentAuxDataStore| {
            result
                .call_scalar_with_argument_aux_data(
                    &probe,
                    &args,
                    None,
                    ScalarInvocation {
                        statement_aux_data: Some(&mut statement),
                        stmt_current_time: Some(&mut clock),
                        determinism: None,
                    },
                    Some(&mut host),
                    site,
                )
                .unwrap();
            result.int_value()
        };
        let mut first = ArgumentAuxDataStore::default();
        let mut second = ArgumentAuxDataStore::default();
        assert_eq!(invoke(&mut first), 131);
        first.retain_mask(1);
        assert_eq!(invoke(&mut first), 132);
        assert_eq!(invoke(&mut second), 131);
        first.retain_mask(0);
        assert_eq!(invoke(&mut first), 131);

        result.call_scalar(&probe, &args, None).unwrap();
        assert!(result.is_null());
    }

    #[test]
    fn scalar_callbacks_borrow_the_clock_for_the_active_statement_execution() {
        let read_time = scalar(
            b"read_time",
            Arc::new(|ctx, _| {
                let time = ctx.stmt_current_time();
                assert_eq!(ctx.stmt_current_time(), time);
                ctx.set_result(time.map_or(Value::Null, Value::Integer));
            }),
        );
        let mut first = Mem::default();
        let mut second = Mem::default();
        let mut reads = 0;
        for time in [210_866_760_000_000, 210_866_760_001_000] {
            let mut cached_time = None;
            let mut clock = || {
                Some(*cached_time.get_or_insert_with(|| {
                    reads += 1;
                    time
                }))
            };
            for out in [&mut first, &mut second] {
                out.call_scalar_with_invocation(
                    &read_time,
                    &[],
                    None,
                    ScalarInvocation {
                        stmt_current_time: Some(&mut clock),
                        ..ScalarInvocation::default()
                    },
                )
                .unwrap();
                assert_eq!(out.int_value(), time);
            }
        }
        assert_eq!(reads, 2);

        first
            .call_scalar_with_invocation(
                &read_time,
                &[],
                None,
                ScalarInvocation {
                    stmt_current_time: Some(&mut || None),
                    ..ScalarInvocation::default()
                },
            )
            .unwrap();
        assert!(first.is_null());
        second.call_scalar(&read_time, &[], None).unwrap();
        assert!(second.is_null());
    }

    #[test]
    fn scalar_determinism_check_rejects_only_nondeterministic_use_in_restricted_invocations() {
        let date = scalar(
            b"date",
            Arc::new(|ctx, args| {
                if let Some(arg) = args.first() {
                    ctx.set_result(Value::Integer(arg.int_value()));
                } else if let Err(error) = ctx.check_nondeterministic("date") {
                    ctx.set_error(error);
                } else {
                    let time = ctx.stmt_current_time();
                    ctx.set_result(time.map_or(Value::Null, Value::Integer));
                }
            }),
        );
        let input = Mem::from_value(Value::Integer(42), ValueSettings::default());
        let mut out = Mem::default();
        for (requirement, expected) in [
            (
                DeterminismRequirement::CheckConstraint,
                "non-deterministic use of date() in a CHECK constraint",
            ),
            (
                DeterminismRequirement::GeneratedColumn,
                "non-deterministic use of date() in a generated column",
            ),
            (
                DeterminismRequirement::Index,
                "non-deterministic use of date() in an index",
            ),
        ] {
            let mut clock = || panic!("restricted calls must not need the clock");
            let mut invoke = |args: &[FunctionValue<'_>]| {
                out.call_scalar_with_invocation(
                    &date,
                    args,
                    None,
                    ScalarInvocation {
                        stmt_current_time: Some(&mut clock),
                        determinism: Some(requirement),
                        ..ScalarInvocation::default()
                    },
                )
            };
            let error = invoke(&[]).unwrap_err();
            assert_eq!(error, DbError::new(ResultCode::ERROR, expected));
            invoke(&[input.callback_value()]).unwrap();
            assert_eq!(out.int_value(), 42);
        }
        out.call_scalar(&date, &[], None).unwrap();
        assert!(out.is_null());
    }

    #[test]
    fn callback_arguments_retain_pointer_subtype_and_bound_origin() {
        let destroyed = Arc::new(AtomicUsize::new(0));
        let produce = scalar(
            b"produce",
            Arc::new({
                let destroyed = destroyed.clone();
                move |ctx, _| {
                    let destroyed = destroyed.clone();
                    ctx.set_result_pointer(
                        Box::new(42i64),
                        b"id",
                        Some(FuncDestructor::new(move || {
                            destroyed.fetch_add(1, Ordering::Relaxed);
                        })),
                    );
                }
            }),
        );
        let consume = scalar(
            b"consume",
            Arc::new(|ctx, args| {
                assert!(args[0].is_null());
                assert_eq!(ctx.argument_subtype(0), Some(b'p'));
                assert_eq!(args[0].with_pointer(b"other", |id: &i64| *id), None);
                assert_eq!(args[1].int_value(), args[2].int_value());
                assert!(args[1].is_from_bind());
                assert!(!args[2].is_from_bind());
                ctx.set_result(Value::Integer(
                    args[0].with_pointer(b"id", |id: &i64| *id).unwrap(),
                ));
            }),
        );
        let mut pointer = Mem::default();
        pointer.call_scalar(&produce, &[], None).unwrap();
        let mut bound = Mem::default();
        bound
            .copy_from(&Mem::from_bound_value(
                Value::Integer(7),
                ValueSettings::default(),
            ))
            .unwrap();
        let mut moved = Mem::default();
        moved.move_from(&mut bound);
        let literal = Mem::from_value(Value::Integer(7), ValueSettings::default());
        let mut result = Mem::default();
        result
            .call_scalar(
                &consume,
                &[
                    pointer.callback_value(),
                    moved.callback_value(),
                    literal.callback_value(),
                ],
                None,
            )
            .unwrap();
        assert_eq!(result.int_value(), 42);
        assert_eq!(destroyed.load(Ordering::Relaxed), 0);
        drop(pointer);
        assert_eq!(destroyed.load(Ordering::Relaxed), 1);
        let mut bound_null = Mem::from_bound_value(Value::Null, ValueSettings::default());
        assert!(bound_null.callback_value().is_from_bind());
        bound_null.set_null();
        assert!(!bound_null.callback_value().is_from_bind());
    }

    #[test]
    fn forwarded_callback_pointer_is_a_nonowning_alias() {
        let destroyed = Arc::new(AtomicUsize::new(0));
        let mut input = Mem::default();
        input
            .set_pointer(
                42i64,
                b"id",
                Some(FuncDestructor::new({
                    let destroyed = destroyed.clone();
                    move || {
                        destroyed.fetch_add(1, Ordering::Relaxed);
                    }
                })),
            )
            .unwrap();
        let forward = scalar(
            b"forward",
            Arc::new(|ctx, args| ctx.set_result_value(args[0])),
        );
        let mut out = Mem::default();
        let mut alias = Mem::default();
        out.call_scalar(&forward, &[input.callback_value()], None)
            .unwrap();
        alias
            .call_scalar(&forward, &[out.callback_value()], None)
            .unwrap();
        out.set_null();
        assert_eq!(destroyed.load(Ordering::Relaxed), 0);
        assert!(alias.is_null());
        assert_eq!(alias.subtype(), Some(b'p'));
        assert_eq!(alias.with_pointer(b"id", |id: &i64| *id), Some(42));
        assert_eq!(alias.with_pointer(b"other", |id: &i64| *id), None);

        drop(input);
        assert_eq!(destroyed.load(Ordering::Relaxed), 1);
        assert_eq!(alias.with_pointer(b"id", |id: &i64| *id), None);
        drop(alias);
        assert_eq!(destroyed.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn forwarded_callback_text_keeps_subtype_and_checks_size_after_conversion() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let forward = scalar(
            b"forward",
            Arc::new(|ctx, args| ctx.set_result_value(args[0])),
        );
        let text = b"forwarded text exceeds the next limit";
        let utf16le: Vec<_> = text.iter().flat_map(|&byte| [byte, 0]).collect();
        let mut input = Mem::from_value(
            Value::Text {
                bytes: utf16le.clone(),
                encoding: Encoding::Utf16Le,
            },
            ValueSettings::default(),
        );
        input.set_subtype(Some(74));
        let limit = ValueLengthLimit::new(text.len());
        let mut out = Mem::with_connection_length_limit(
            ValueSettings::default(),
            Encoding::Utf8,
            limit.clone(),
        );

        out.call_scalar(&forward, &[input.callback_value()], None)
            .unwrap();
        assert_eq!(out.bytes(), text);
        assert_eq!(out.encoding(), Encoding::Utf8);
        assert_eq!(out.subtype(), Some(74));
        assert_eq!(input.bytes(), utf16le);
        assert_eq!(input.encoding(), Encoding::Utf16Le);

        limit.set(text.len() - 1);
        assert_eq!(
            out.call_scalar(&forward, &[input.callback_value()], None)
                .unwrap_err(),
            too_big()
        );
    }

    #[test]
    fn finalize_and_window_value_publish_owned_pointer_results() {
        let destroyed = Arc::new(AtomicUsize::new(0));
        let pointer_result: FunctionFinal = Arc::new({
            let destroyed = destroyed.clone();
            move |ctx| {
                let destroyed = destroyed.clone();
                ctx.set_result_pointer(
                    Box::new(7u32),
                    b"result",
                    Some(FuncDestructor::new(move || {
                        destroyed.fetch_add(1, Ordering::Relaxed);
                    })),
                );
            }
        });
        let function = FuncDef {
            name: b"aggregate".as_slice().into(),
            arity: 0,
            encoding: Encoding::Utf8,
            flags: 0,
            implementation: FunctionImplementation::Aggregate {
                step: Arc::new(|_, _| {}),
                finalize: pointer_result.clone(),
                window: Some(WindowCallbacks {
                    value: pointer_result,
                    inverse: Arc::new(|_, _| {}),
                }),
            },
            destructor: None,
        };
        let mut accumulator = Mem::default();
        let mut out = Mem::default();
        accumulator.agg_value(&mut out, &function).unwrap();
        accumulator.finalize(&function).unwrap();
        for value in [&out, &accumulator] {
            assert!(value.callback_value().is_null());
            assert_eq!(value.with_pointer(b"result", |n: &u32| *n), Some(7));
        }
        assert_eq!(destroyed.load(Ordering::Relaxed), 0);
        out.set_null();
        assert_eq!(destroyed.load(Ordering::Relaxed), 1);
        drop(accumulator);
        assert_eq!(destroyed.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn no_change_stays_null_across_cell_copies_moves_and_internal_value_transport() {
        let mut unchanged = Mem::default();
        unchanged.set_no_change();
        let mut copy = Mem::default();
        copy.copy_from(&unchanged).unwrap();
        assert!(copy.callback_value().is_no_change());
        let mut moved = Mem::default();
        moved.move_from(&mut copy);
        assert!(moved.is_null());
        assert!(!copy.is_no_change());
        let internal = moved.into_value().unwrap();
        assert!(internal.is_null());
        assert!(internal.is_no_change());
        let restored = Mem::from_value(internal, ValueSettings::default());
        let argument = restored.callback_value();
        assert!(argument.is_null());
        assert!(argument.is_no_change());
        assert!(!Mem::default().callback_value().is_no_change());
    }

    #[test]
    fn fresh_float_stringification_reads_the_current_connection_precision() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let digits = ValueFloatDigits::new(17);
        let mut mem = Mem::default().with_live_float_digits(digits.clone());
        mem.set_double(1.234567890123);
        digits.set(3);
        assert_eq!(mem.value_text(Encoding::Utf8).unwrap(), Some(&b"1.23"[..]));
        digits.set(6);
        assert_eq!(mem.value_text(Encoding::Utf8).unwrap(), Some(&b"1.23"[..]));
        mem.set_double(1.234567890123);
        assert_eq!(
            mem.value_text(Encoding::Utf8).unwrap(),
            Some(&b"1.23457"[..])
        );
    }

    #[test]
    fn value_blob_formats_live_numbers_as_utf8_and_reuses_existing_bytes() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let digits = ValueFloatDigits::new(17);
        let mut mem = Mem::with_connection_encoding(ValueSettings::default(), Encoding::Utf16Le)
            .with_live_float_digits(digits.clone());
        mem.set_double(1.234567890123);
        digits.set(3);
        assert_eq!(mem.value_blob().unwrap(), Some(b"1.23".as_slice()));
        digits.set(6);
        assert_eq!(mem.value_blob().unwrap(), Some(b"1.23".as_slice()));
        mem.set_double(1.234567890123);
        assert_eq!(mem.value_blob().unwrap(), Some(b"1.23457".as_slice()));

        mem.set_int64(i64::MIN);
        assert_eq!(
            mem.value_blob().unwrap(),
            Some(b"-9223372036854775808".as_slice())
        );
    }

    fn expr(op: u8, tok: &[u8], operand: Option<Expr>) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0));
        expr.literal = ExprLiteral::Token(tok.into());
        expr.left = operand.map(Box::new);
        expr
    }

    #[test]
    fn defaults_distinguish_nonconstant_and_null_and_fold_literal_boundaries() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let env = ValueSettings::default();
        let fold =
            |expr: &Expr, aff| value_from_expr(&env, Some(expr), Encoding::Utf8, aff).unwrap();
        let min = expr(
            TK_UMINUS,
            b"",
            Some(expr(TK_INTEGER, b"9223372036854775808", None)),
        );
        assert_eq!(fold(&min, Affinity::Blob), Some(Value::Integer(i64::MIN)));
        assert_eq!(
            fold(&min, Affinity::Real),
            Some(Value::Real(i64::MIN as f64))
        );
        let negated_hex = expr(
            TK_UMINUS,
            b"",
            Some(expr(TK_INTEGER, b"0x8000000000000000", None)),
        );
        assert_eq!(
            fold(&negated_hex, Affinity::Blob),
            Some(Value::Real(-(i64::MIN as f64)))
        );
        let cast = expr(
            TK_CAST,
            b"FLOATING POINT",
            Some(expr(TK_STRING, b"42x", None)),
        );
        assert_eq!(fold(&cast, Affinity::Blob), Some(Value::Integer(42)));
        assert_eq!(
            fold(&expr(TK_NULL, b"", None), Affinity::Text),
            Some(Value::Null)
        );
        assert_eq!(fold(&expr(TK_FUNCTION, b"abs", None), Affinity::Blob), None);
        assert_eq!(
            fold(&expr(TK_BLOB, b"X'00fF'", None), Affinity::Blob),
            Some(Value::Blob(vec![0, 255]))
        );
    }

    struct FunctionEnv {
        function: FuncDef,
        length_limit: ValueLengthLimit,
        encoding: Encoding,
        like_limit: usize,
    }

    impl ValueEnvironment for FunctionEnv {
        fn value_settings(&self) -> ValueSettings {
            ValueSettings {
                length_limit: self.length_limit.get(),
                ..ValueSettings::default()
            }
        }

        fn connection_encoding(&self) -> Encoding {
            self.encoding
        }

        fn like_pattern_length_limit(&self) -> usize {
            self.like_limit
        }
    }

    impl Stat4Environment for FunctionEnv {
        fn find_stat4_function(&self, name: &[u8], arity: usize, _: Encoding) -> Option<&FuncDef> {
            (self.function.name.as_ref() == name && arity == 0).then_some(&self.function)
        }

        fn stat4_bound_value(&self, _: VariableNumber) -> DbResult<Option<Value>> {
            Ok(None)
        }
    }

    #[test]
    fn stat4_functions_are_opt_in_and_validate_callback_results_before_affinity() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut env = FunctionEnv {
            function: FuncDef {
                name: Arc::from(b"probe".as_slice()),
                arity: 0,
                encoding: Encoding::Utf8,
                flags: SQLITE_FUNC_CONSTANT,
                implementation: FunctionImplementation::Scalar(Arc::new(|ctx, _| {
                    assert_eq!(ctx.connection_encoding(), Encoding::Utf16Be);
                    assert_eq!(ctx.like_pattern_length_limit(), 11);
                    ctx.set_result(Value::Integer(7));
                })),
                destructor: None,
            },
            length_limit: ValueLengthLimit::new(4),
            encoding: Encoding::Utf16Be,
            like_limit: 11,
        };
        let key = KeyInfo::Index {
            encoding: Encoding::Utf8,
            key_fields: 1,
            fields: vec![KeyField {
                collation: KeyCollation::IntrinsicBinary,
                sort: Default::default(),
            }],
        };
        let call = expr(TK_FUNCTION, b"probe", None);
        assert_eq!(
            value_from_expr(&env, Some(&call), Encoding::Utf8, Affinity::Blob).unwrap(),
            None
        );
        let mut record = None;
        let mut probe = ValueNewStat4Ctx {
            key_info: &key,
            record: &mut record,
            index: 0,
        };
        assert!(probe.extract(&env, Some(&call), Affinity::Blob).unwrap());
        assert_eq!(
            probe.record.as_ref().unwrap().fields(),
            &[Value::Integer(7)]
        );
        env.function.flags |= SQLITE_FUNC_RUNONLY;
        assert!(!probe.extract(&env, Some(&call), Affinity::Blob).unwrap());
        env.function.flags &= !SQLITE_FUNC_RUNONLY;
        for (bytes, encoding) in [
            (b"00007".as_slice(), Encoding::Utf8),
            (b"007".as_slice(), Encoding::Utf16Be),
        ] {
            env.encoding = encoding;
            env.function.implementation =
                FunctionImplementation::Scalar(Arc::new(move |ctx, _| {
                    ctx.set_result(Value::Text {
                        bytes: bytes.to_vec(),
                        encoding: Encoding::Utf8,
                    });
                }));
            assert_eq!(
                probe
                    .extract(&env, Some(&call), Affinity::Numeric)
                    .unwrap_err()
                    .code,
                ResultCode::TOOBIG
            );
        }
        env.length_limit.set(256);
        let limit = env.length_limit.clone();
        env.function.implementation = FunctionImplementation::Scalar(Arc::new(move |ctx, _| {
            limit.set(64);
            ctx.set_result(Value::Blob(vec![0; 128]));
            ctx.set_result(Value::Text {
                bytes: b"custom diagnostic\0hidden".to_vec(),
                encoding: Encoding::Utf8,
            });
        }));
        let error = probe
            .extract(&env, Some(&call), Affinity::Numeric)
            .unwrap_err();
        assert_eq!(error.code, ResultCode::TOOBIG);
        assert_eq!(error.message_bytes(), b"custom diagnostic");
        assert_eq!(
            probe.record.as_ref().unwrap().fields(),
            &[Value::Integer(7)]
        );

        env.function.implementation = FunctionImplementation::scalar_mut(Arc::new(|ctx| {
            assert!(ctx.arguments().is_empty());
            ctx.set_result(Value::Integer(8));
        }));
        assert!(probe.extract(&env, Some(&call), Affinity::Blob).unwrap());
        assert_eq!(
            probe.record.as_ref().unwrap().fields(),
            &[Value::Integer(8)]
        );
    }
}
