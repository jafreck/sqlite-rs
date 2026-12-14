//! SQLite's byte-oriented formatter and string accumulator.

use crate::global::SQLITE3_CONFIG;
use crate::malloc::{global_heap, malloc_init, Allocation, ConnectionMemory};
use crate::sqliteint::{
    AccumulatedString, Allocator, DbError, DbResult, Expr, ExprFlags, ExprLiteral, ExprOrigin,
    FpDecode, FpSpecial, FunctionValue, LogSink, PrintfArguments, RCStr, ResultCode, SelectFlags,
    SourceArguments, SourceBinding, SrcItem, StrAccum, Token, Value, SQLITE_PRINTF_INTERNAL,
    SQLITE_PRINTF_MALLOCED, SQLITE_PRINTF_SQLFUNC,
};
use crate::sqlitelimit::{SQLITE_MAX_ALLOCATION_SIZE, SQLITE_MAX_LENGTH};
use std::ops::{Deref, DerefMut};
use std::{borrow::Cow, cell::Cell, sync::Arc};

pub const SQLITE_PRINT_BUF_SIZE: usize = 70;
pub const SQLITE_MAX_LOG_MESSAGE: usize = SQLITE_PRINT_BUF_SIZE * 10;
pub const SQLITE_FP_PRECISION_LIMIT: i32 = 100_000_000;

const LOWER_HEX: &[u8; 16] = b"0123456789abcdef";
const UPPER_HEX: &[u8; 16] = b"0123456789ABCDEF";

pub enum PrintfArg<'a> {
    Integer(i64),
    Unsigned(u64),
    Real(f64),
    Text(Option<&'a [u8]>),
    /// `%z` consumes this allocation, including when formatting fails.
    OwnedText(&'a Cell<Option<FormattedString>>),
    Count(&'a Cell<i32>),
    Token(Option<Token<'a>>),
    Expr(Option<&'a Expr>),
    Source(&'a SrcItem),
}

/// SQL mode uses the engine's value conversions, not Rust's string parsers.
pub trait SqlPrintfValues {
    fn integer(&self, value: &Value) -> DbResult<i64>;
    fn real(&self, value: &Value) -> DbResult<f64>;
    fn text<'a>(&self, value: &'a Value) -> DbResult<Option<Cow<'a, [u8]>>>;
}

/// Pull promoted C arguments as the formatter consumes them. The ABI adapter
/// owns the argument cursor and any foreign pointers; core never reads them.
pub trait NativePrintfArguments {
    fn integer(&mut self, wide: bool) -> i64;
    fn pointer(&mut self) -> usize;
    fn real(&mut self) -> f64;
    fn text(&mut self, precision: Option<usize>, chars: bool, json: bool) -> Option<&[u8]>;
    fn owned_text(&mut self) -> DbResult<Option<FormattedString>>;
    fn set_count(&mut self, count: i32);
}

pub enum FormatArguments<'a, 'b> {
    Native(&'a [PrintfArg<'b>]),
    Sql(&'a mut PrintfArguments<'b>, &'a dyn SqlPrintfValues),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ErrorOffset {
    #[default]
    Searching,
    Unknown,
    Located(usize),
}

/// Optional connection services and a floating-point decoder override.
#[derive(Default)]
pub struct PrintfContext<'a> {
    pub decode_float: Option<FloatDecoder<'a>>,
    pub sql: Option<&'a [u8]>,
    pub error_offset: Option<&'a mut ErrorOffset>,
    /// Reports accumulator errors; it does not promote scratch OOM to connection OOM.
    pub report_error: Option<&'a mut dyn FnMut(ResultCode)>,
    /// Used by `sqlite3_vmprintf_internal` and `sqlite3_mprintf_internal`.
    pub allocator: Option<&'a mut PrintfAllocator<'a>>,
}

pub type PrintfAllocator<'a> = dyn Allocator<Allocation = Allocation> + 'a;
pub type FloatDecoder<'a> = &'a dyn Fn(f64, i32, i32) -> FpDecode;

/// A connection-private accumulator borrows its allocator until it is finished.
pub type ConnectionStrAccum<'db> = StrAccum<&'db mut PrintfAllocator<'db>>;

pub trait AccumulatorAllocator {
    fn connection(&mut self) -> Option<&mut PrintfAllocator<'_>>;
}

impl AccumulatorAllocator for () {
    fn connection(&mut self) -> Option<&mut PrintfAllocator<'_>> {
        None
    }
}

impl AccumulatorAllocator for &mut PrintfAllocator<'_> {
    fn connection(&mut self) -> Option<&mut PrintfAllocator<'_>> {
        Some(&mut **self)
    }
}

impl<'a> PrintfContext<'a> {
    fn split(&mut self) -> (Option<&mut PrintfAllocator<'a>>, PrintfContext<'_>) {
        (
            self.allocator.as_deref_mut(),
            PrintfContext {
                decode_float: self.decode_float,
                sql: self.sql,
                error_offset: self.error_offset.as_deref_mut(),
                report_error: self
                    .report_error
                    .as_mut()
                    .map(|report| &mut **report as &mut dyn FnMut(ResultCode)),
                allocator: None,
            },
        )
    }
}

pub fn sqlite3_record_error_byte_offset(offset: &mut ErrorOffset, sql: &[u8], token: Token<'_>) {
    if *offset == ErrorOffset::Searching {
        if let Some(start) = token.bytes.first() {
            // The token may have been indexed relative to a different SQL tail.
            if let Some(index) = sql
                .iter()
                .take_while(|&&byte| byte != 0)
                .position(|byte| std::ptr::eq(byte, start))
            {
                *offset = ErrorOffset::Located(index);
            }
        }
    }
}

pub fn sqlite3_record_error_offset_of_expr(offset: &mut ErrorOffset, mut expr: &Expr) {
    loop {
        if !expr.is_full_size() {
            return;
        }
        if let ExprOrigin::Offset(n) = expr.origin {
            if n > 0
                && !expr
                    .flags
                    .intersects(ExprFlags::OUTER_ON.union(ExprFlags::INNER_ON))
            {
                if !expr.flags.intersects(ExprFlags::FROM_DDL) {
                    *offset = ErrorOffset::Located(n);
                }
                return;
            }
        }
        let Some(left) = expr.left.as_deref() else {
            return;
        };
        expr = left;
    }
}

fn accumulator_error(code: ResultCode) -> DbError {
    match code {
        ResultCode::TOOBIG => DbError::new(code, "string or blob too big"),
        ResultCode::NOMEM => DbError::new(code, "out of memory"),
        _ => DbError::new(code, "string accumulator is in an error state"),
    }
}

pub fn sqlite3_str_accum_set_error(
    acc: &mut StrAccum<impl AccumulatorAllocator>,
    error: ResultCode,
) {
    assert!(matches!(error, ResultCode::TOOBIG | ResultCode::NOMEM));
    acc.error = Some(error);
    if acc.max_allocation != 0 {
        sqlite3_str_reset(acc);
    }
    if error == ResultCode::TOOBIG {
        if let Some(allocator) = acc.allocator.connection() {
            allocator.report_accumulator_too_big();
        }
    }
}

pub(crate) enum StringStorage {
    Base(Vec<u8>),
    Allocated(Allocation),
}

/// A SQLite byte string. The trailing NUL is not part of its byte-slice view.
pub struct FormattedString {
    storage: StringStorage,
    len: usize,
}

impl FormattedString {
    pub(crate) const fn empty() -> Self {
        Self::from_base(Vec::new())
    }

    pub(crate) const fn from_base(base: Vec<u8>) -> Self {
        Self {
            storage: StringStorage::Base(base),
            len: 0,
        }
    }

    pub(crate) fn into_storage(self) -> StringStorage {
        self.storage
    }

    pub fn from_terminated_allocation(allocation: Allocation) -> DbResult<Self> {
        let len = allocation
            .as_ref()
            .iter()
            .position(|&b| b == 0)
            .ok_or_else(bad_argument)?;
        Ok(Self {
            storage: StringStorage::Allocated(allocation),
            len,
        })
    }

    pub fn into_allocation(self) -> Option<Allocation> {
        match self.storage {
            StringStorage::Allocated(allocation) => Some(allocation),
            StringStorage::Base(_) => None,
        }
    }

    fn storage(&self) -> &[u8] {
        match &self.storage {
            StringStorage::Base(bytes) => bytes,
            StringStorage::Allocated(bytes) => bytes.as_ref(),
        }
    }

    fn storage_mut(&mut self) -> &mut [u8] {
        match &mut self.storage {
            StringStorage::Base(bytes) => bytes,
            StringStorage::Allocated(bytes) => bytes.as_mut(),
        }
    }
}

impl Deref for FormattedString {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.storage()[..self.len]
    }
}

impl AsRef<[u8]> for FormattedString {
    fn as_ref(&self) -> &[u8] {
        self
    }
}

impl std::fmt::Debug for FormattedString {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_ref().fmt(f)
    }
}

impl PartialEq for FormattedString {
    fn eq(&self, other: &Self) -> bool {
        self.as_ref() == other.as_ref()
    }
}

impl Eq for FormattedString {}

// A borrowed base is used for snprintf, log messages and short mprintf results.
struct Output<'a, A> {
    acc: &'a mut StrAccum<A>,
    base: Option<&'a mut [u8]>,
    base_len: usize,
    memory: Option<&'a ConnectionMemory>,
}

impl<'a, A: AccumulatorAllocator> Output<'a, A> {
    fn new(acc: &'a mut StrAccum<A>) -> Self {
        Self {
            acc,
            base: None,
            base_len: 0,
            memory: None,
        }
    }

    fn with_base(acc: &'a mut StrAccum<A>, base: &'a mut [u8]) -> Self {
        Self {
            base: Some(base),
            ..Self::new(acc)
        }
    }

    fn len(&self) -> usize {
        if self.base.is_some() {
            self.base_len
        } else {
            self.acc.buffer.len
        }
    }

    fn capacity(&self) -> usize {
        self.base
            .as_ref()
            .map_or(self.acc.buffer.storage().len(), |base| base.len())
    }

    fn text(&self) -> &[u8] {
        match &self.base {
            Some(base) => &base[..self.base_len],
            None => self.acc.text(),
        }
    }

    fn text_mut(&mut self) -> &mut [u8] {
        let len = self.len();
        &mut self.storage_mut()[..len]
    }

    fn storage_mut(&mut self) -> &mut [u8] {
        match self.base.as_deref_mut() {
            Some(base) => base,
            None => self.acc.buffer.storage_mut(),
        }
    }

    fn advance(&mut self, additional: usize) {
        if self.base.is_some() {
            self.base_len += additional;
        } else {
            self.acc.buffer.len += additional;
        }
    }

    fn set_error(&mut self, error: ResultCode) {
        sqlite3_str_accum_set_error(self.acc, error);
        if self.acc.max_allocation != 0 {
            self.base = None;
            self.base_len = 0;
        }
    }

    fn status(&self) -> DbResult<()> {
        self.acc
            .error()
            .map_or(Ok(()), |code| Err(accumulator_error(code)))
    }

    fn enlarge(&mut self, additional: usize) -> usize {
        if self.acc.error().is_some() {
            return 0;
        }
        let len = self.len();
        let maximum = self.acc.max_allocation as usize;
        if maximum == 0 {
            self.set_error(ResultCode::TOOBIG);
            return self.capacity().saturating_sub(len + 1);
        }
        let Some(needed) = len
            .checked_add(additional)
            .and_then(|n| n.checked_add(1))
            .filter(|&needed| needed <= maximum)
        else {
            self.set_error(ResultCode::TOOBIG);
            return 0;
        };
        let capacity = needed
            .checked_add(len)
            .filter(|&grown| grown <= maximum)
            .unwrap_or(needed);
        if self.allocate_output(capacity).is_err() {
            self.set_error(ResultCode::NOMEM);
            return 0;
        }
        additional
    }

    fn allocate_output(&mut self, capacity: usize) -> DbResult<()> {
        let len = self.len();
        let old = std::mem::replace(&mut self.acc.buffer, FormattedString::empty());
        let allocation = match old.storage {
            StringStorage::Allocated(mut old) => {
                if let Some(memory) = self.memory {
                    memory.grow(&mut old, capacity)?;
                    old
                } else if let Some(allocator) = self.acc.allocator.connection() {
                    allocator.db_realloc_or_free(old, capacity)?
                } else {
                    global_heap().reallocate(&mut old, capacity)?;
                    old
                }
            }
            StringStorage::Base(owned) => {
                let mut new = if let Some(memory) = self.memory {
                    memory.allocate(capacity)?
                } else if let Some(allocator) = self.acc.allocator.connection() {
                    allocator.db_malloc_raw(capacity)?
                } else {
                    global_heap().allocate(capacity)?
                };
                let base = self.base.take();
                let text = base.as_deref().unwrap_or(&owned);
                new.as_mut()[..len].copy_from_slice(&text[..len]);
                new
            }
        };
        self.acc.buffer = FormattedString {
            storage: StringStorage::Allocated(allocation),
            len,
        };
        self.acc.printf_flags |= SQLITE_PRINTF_MALLOCED;
        Ok(())
    }

    fn room(&mut self, additional: usize) -> usize {
        if self.len().saturating_add(additional) >= self.capacity() {
            self.enlarge(additional)
        } else {
            additional
        }
    }

    fn append(&mut self, text: &[u8]) {
        let n = self.room(text.len());
        if n != 0 {
            let len = self.len();
            self.storage_mut()[len..len + n].copy_from_slice(&text[..n]);
            self.advance(n);
        }
    }

    fn repeat(&mut self, count: usize, byte: u8) {
        let n = self.room(count);
        if n != 0 {
            let len = self.len();
            self.storage_mut()[len..len + n].fill(byte);
            self.advance(n);
        }
    }

    fn copy_suffix(&mut self, n: usize) -> bool {
        self.room(n);
        if self.acc.error().is_some() {
            return false;
        }
        let end = self.len();
        self.storage_mut().copy_within(end - n..end, end);
        self.advance(n);
        true
    }

    fn terminate(&mut self) {
        let len = self.len();
        if let Some(terminator) = self.storage_mut().get_mut(len) {
            *terminator = 0;
        }
    }

    fn materialize(&mut self) -> DbResult<()> {
        if let Err(error) = self.allocate_output(self.len() + 1) {
            self.set_error(ResultCode::NOMEM);
            return Err(error);
        }
        self.terminate();
        Ok(())
    }

    fn temp(&mut self, needed: usize) -> DbResult<Allocation> {
        self.status()?;
        if needed > self.capacity().max(self.acc.max_allocation as usize) {
            self.set_error(ResultCode::TOOBIG);
            return Err(accumulator_error(ResultCode::TOOBIG));
        }
        self.allocate_temp(needed)
    }

    fn allocate_temp(&mut self, needed: usize) -> DbResult<Allocation> {
        // SQLite's scratch buffers bypass connection lookaside, unlike the result.
        malloc_init()
            .and_then(|()| global_heap().allocate(needed))
            .inspect_err(|_| self.set_error(ResultCode::NOMEM))
    }
}

pub fn sqlite3_str_accum_init(base: Option<Vec<u8>>, maximum: u32, flags: u8) -> StrAccum {
    let flags = flags & !SQLITE_PRINTF_MALLOCED;
    match base {
        Some(base) => StrAccum::from_buffer(base, maximum, flags),
        None => StrAccum::new(maximum, flags),
    }
}

/// Bind an internal accumulator's output growth and finalization to a connection.
pub fn sqlite3_str_accum_init_with_allocator<'db>(
    base: Option<Vec<u8>>,
    maximum: u32,
    flags: u8,
    allocator: &'db mut PrintfAllocator<'db>,
) -> ConnectionStrAccum<'db> {
    sqlite3_str_accum_init(base, maximum, flags).with_allocator(allocator)
}

pub fn sqlite3_str_accum_enlarge(
    acc: &mut StrAccum<impl AccumulatorAllocator>,
    additional: usize,
) -> usize {
    Output::new(acc).room(additional)
}

pub fn sqlite3_str_accum_enlarge_if_needed(
    acc: &mut StrAccum<impl AccumulatorAllocator>,
    additional: usize,
) -> ResultCode {
    Output::new(acc).room(additional);
    acc.error().unwrap_or(ResultCode::OK)
}

pub fn sqlite3_str_append(
    acc: &mut StrAccum<impl AccumulatorAllocator>,
    text: &[u8],
) -> DbResult<()> {
    let mut out = Output::new(acc);
    out.append(text);
    out.status()
}

pub fn sqlite3_str_appendall(
    acc: &mut StrAccum<impl AccumulatorAllocator>,
    text: Option<&[u8]>,
) -> DbResult<()> {
    let text = c_bytes(text.unwrap_or_default());
    sqlite3_str_append(acc, &text[..text.len() & 0x3fff_ffff])
}

pub fn sqlite3_str_appendchar(
    acc: &mut StrAccum<impl AccumulatorAllocator>,
    count: i32,
    byte: u8,
) -> DbResult<()> {
    let mut out = Output::new(acc);
    if count >= 0 {
        out.repeat(count as usize, byte);
    }
    out.status()
}

pub fn sqlite3_str_new(maximum: Option<u32>) -> StrAccum {
    // The public builder allocates a descriptor separately from its text.
    const DESCRIPTOR_SIZE: usize = 2 * std::mem::size_of::<usize>() + 16;
    match malloc_init().and_then(|()| global_heap().allocate(DESCRIPTOR_SIZE)) {
        Ok(descriptor) => {
            let mut acc = StrAccum::new(maximum.unwrap_or(SQLITE_MAX_LENGTH as u32), 0);
            acc.descriptor = Some(descriptor);
            acc
        }
        Err(_) => StrAccum::failed(ResultCode::NOMEM),
    }
}

pub fn sqlite3_str_reset<A>(acc: &mut StrAccum<A>) {
    acc.buffer = FormattedString::empty();
    acc.printf_flags &= !SQLITE_PRINTF_MALLOCED;
}

pub fn sqlite3_str_errcode<A>(acc: Option<&StrAccum<A>>) -> ResultCode {
    acc.map_or(ResultCode::NOMEM, |acc| {
        acc.error().unwrap_or(ResultCode::OK)
    })
}

pub fn sqlite3_str_length<A>(acc: Option<&StrAccum<A>>) -> usize {
    acc.map_or(0, |acc| acc.text().len())
}

pub fn sqlite3_str_value<A>(acc: Option<&StrAccum<A>>) -> Option<&[u8]> {
    acc.map(StrAccum::text).filter(|bytes| !bytes.is_empty())
}

impl<A: AccumulatorAllocator> StrAccum<A> {
    /// Detach the NUL-terminated buffer without allocating or copying.
    /// Returns `None` if no buffer was installed. On success the builder has
    /// no backing buffer, but keeps its allocator, length limit, and format flags.
    /// A sticky error is returned without detaching any partial output.
    pub fn take_text(&mut self) -> DbResult<Option<FormattedString>> {
        let mut out = Output::new(self);
        out.status()?;
        if out.capacity() == 0 {
            return Ok(None);
        }
        out.terminate();
        self.printf_flags &= !SQLITE_PRINTF_MALLOCED;
        Ok(Some(std::mem::replace(
            &mut self.buffer,
            FormattedString::empty(),
        )))
    }
}

pub fn sqlite3_str_truncate<A>(acc: Option<&mut StrAccum<A>>, len: i32) {
    if let (Some(acc), Ok(len)) = (acc, usize::try_from(len)) {
        if len < acc.buffer.len {
            acc.buffer.len = len;
            acc.buffer.storage_mut()[len] = 0;
        }
    }
}

pub(crate) fn finish_accumulator(
    mut acc: StrAccum<impl AccumulatorAllocator>,
) -> DbResult<AccumulatedString> {
    let truncated = match (acc.error, acc.fixed_buffer) {
        (None, _) => false,
        (Some(ResultCode::TOOBIG), true) => true,
        (Some(code), _) => return Err(accumulator_error(code)),
    };
    let mut out = Output::new(&mut acc);
    if out.capacity() != 0 && out.acc.max_allocation != 0 && !out.acc.is_malloced() {
        out.materialize()?;
    } else {
        out.terminate();
    }
    Ok(AccumulatedString {
        bytes: acc.buffer,
        truncated,
    })
}

pub fn sqlite3_str_accum_finish(
    acc: StrAccum<impl AccumulatorAllocator>,
) -> DbResult<Option<FormattedString>> {
    let has_buffer = !acc.buffer.storage().is_empty();
    let finished = acc.finish()?;
    Ok(has_buffer.then_some(finished.bytes))
}

pub fn sqlite3_str_finish(acc: Option<StrAccum>) -> DbResult<Option<FormattedString>> {
    acc.map_or(Ok(None), sqlite3_str_accum_finish)
}

pub fn sqlite3_str_free(acc: Option<StrAccum>) {
    drop(acc);
}

fn c_bytes(bytes: &[u8]) -> &[u8] {
    &bytes[..bytes
        .iter()
        .position(|&byte| byte == 0)
        .unwrap_or(bytes.len())]
}

fn continuation(byte: u8) -> bool {
    byte & 0xc0 == 0x80
}

fn text_prefix(bytes: &[u8], precision: Option<usize>, chars: bool) -> &[u8] {
    let Some(limit) = precision else {
        return c_bytes(bytes);
    };
    if !chars {
        return c_bytes(&bytes[..limit.min(bytes.len())]);
    }
    let mut end = 0;
    for _ in 0..limit {
        let Some(&byte) = bytes.get(end).filter(|&&byte| byte != 0) else {
            break;
        };
        end += 1;
        if byte >= 0xc0 {
            while bytes.get(end).is_some_and(|&byte| continuation(byte)) {
                end += 1;
            }
        }
    }
    &bytes[..end]
}

enum Arguments<'a, 'b> {
    Native(std::slice::Iter<'a, PrintfArg<'b>>),
    Foreign(&'a mut dyn NativePrintfArguments),
    Sql(&'a mut PrintfArguments<'b>, &'a dyn SqlPrintfValues),
    Callback(std::slice::Iter<'a, FunctionValue<'b>>),
}

impl<'a, 'b> From<FormatArguments<'a, 'b>> for Arguments<'a, 'b> {
    fn from(mode: FormatArguments<'a, 'b>) -> Self {
        match mode {
            FormatArguments::Native(args) => Self::Native(args.iter()),
            FormatArguments::Sql(args, ops) => Self::Sql(args, ops),
        }
    }
}

impl<'a, 'b> Arguments<'a, 'b> {
    fn native(&mut self) -> DbResult<&'a PrintfArg<'b>> {
        let Self::Native(args) = self else {
            return Err(bad_argument());
        };
        args.next().ok_or_else(bad_argument)
    }

    fn sql_arg(args: &mut PrintfArguments<'b>) -> Option<&'b Value> {
        let value = args.args.get(args.used)?;
        args.used += 1;
        Some(value)
    }

    fn is_sql(&self) -> bool {
        matches!(self, Self::Sql(..) | Self::Callback(_))
    }

    fn integer(&mut self) -> DbResult<i64> {
        self.integer_field(false, false)
    }

    fn integer_field(&mut self, wide: bool, pointer: bool) -> DbResult<i64> {
        match self {
            Self::Foreign(args) if pointer => Ok(args.pointer() as i64),
            Self::Foreign(args) => Ok(args.integer(wide)),
            Self::Sql(args, ops) => Self::sql_arg(args).map_or(Ok(0), |v| ops.integer(v)),
            Self::Callback(args) => Ok(args.next().map_or(0, |v| v.int_value())),
            Self::Native(_) => match self.native()? {
                PrintfArg::Integer(n) => Ok(*n),
                PrintfArg::Unsigned(n) => Ok(*n as i64),
                _ => Err(bad_argument()),
            },
        }
    }

    fn real(&mut self) -> DbResult<f64> {
        match self {
            Self::Foreign(args) => Ok(args.real()),
            Self::Sql(args, ops) => Self::sql_arg(args).map_or(Ok(0.0), |v| ops.real(v)),
            Self::Callback(args) => args.next().map_or(Ok(0.0), |v| v.copy_cell()?.real_value()),
            Self::Native(_) => match self.native()? {
                PrintfArg::Real(n) => Ok(*n),
                _ => Err(bad_argument()),
            },
        }
    }

    fn text(&mut self, field: &Field) -> DbResult<Option<Cow<'_, [u8]>>> {
        match self {
            Self::Foreign(args) => Ok(args
                .text(field.precision, field.chars, matches!(field.code, b'j' | b'J'))
                .map(Cow::Borrowed)),
            Self::Sql(args, ops) => Self::sql_arg(args).map_or(Ok(None), |v| ops.text(v)),
            Self::Callback(args) => args.next().map_or(Ok(None), |v| v.printf_text()),
            Self::Native(_) => match self.native()? {
                PrintfArg::Text(bytes) => Ok(bytes.map(Cow::Borrowed)),
                _ => Err(bad_argument()),
            },
        }
    }
}

fn bad_argument() -> DbError {
    DbError::new(
        ResultCode::MISUSE,
        "missing or invalid SQLite printf argument",
    )
}

#[derive(Default)]
struct Field {
    left: bool,
    sign: Option<u8>,
    alternate: bool,
    chars: bool,
    zero: bool,
    group: bool,
    width: usize,
    precision: Option<usize>,
    long: bool,
    code: u8,
}

fn decimal_field(format: &[u8], at: &mut usize) -> usize {
    let mut n = 0u32;
    while let Some(&byte) = format.get(*at).filter(|byte| byte.is_ascii_digit()) {
        n = n.wrapping_mul(10).wrapping_add(u32::from(byte - b'0'));
        *at += 1;
    }
    (n & 0x7fff_ffff) as usize
}

fn parse_field(format: &[u8], at: &mut usize, args: &mut Arguments<'_, '_>) -> DbResult<Field> {
    let mut field = Field::default();
    while let Some(&byte) = format.get(*at) {
        match byte {
            b'-' => field.left = true,
            b'+' | b' ' => field.sign = Some(byte),
            b'#' => field.alternate = true,
            b'!' => field.chars = true,
            b'0' => field.zero = true,
            b',' => field.group = true,
            _ => break,
        }
        *at += 1;
    }
    match format.get(*at) {
        Some(b'1'..=b'9') => field.width = decimal_field(format, at),
        Some(b'*') => {
            *at += 1;
            let n = args.integer()? as i32;
            field.left |= n < 0;
            field.width = n.checked_abs().unwrap_or(0) as usize;
        }
        _ => {}
    }
    if format.get(*at) == Some(&b'.') {
        *at += 1;
        field.precision = if format.get(*at) == Some(&b'*') {
            *at += 1;
            (args.integer()? as i32).checked_abs().map(|n| n as usize)
        } else {
            Some(decimal_field(format, at))
        };
    }
    if format.get(*at) == Some(&b'l') {
        field.long = true;
        *at += 1;
        if format.get(*at) == Some(&b'l') {
            *at += 1;
        }
    }
    if let Some(&code) = format.get(*at) {
        field.code = code;
        *at += 1;
    }
    Ok(field)
}

fn padded(
    out: &mut Output<'_, impl AccumulatorAllocator>,
    field: &Field,
    text: &[u8],
    chars: bool,
) {
    let width = if chars {
        text.iter().filter(|&&byte| !continuation(byte)).count()
    } else {
        text.len()
    };
    let pad = field.width.saturating_sub(width);
    if pad > 0 && !field.left {
        out.repeat(pad, b' ');
    }
    out.append(text);
    if pad > 0 && field.left {
        out.repeat(pad, b' ');
    }
}

fn digits<'a>(mut n: u64, radix: u64, charset: &[u8; 16], buf: &'a mut [u8]) -> &'a [u8] {
    let mut start = buf.len();
    loop {
        start -= 1;
        buf[start] = charset[(n % radix) as usize];
        n /= radix;
        if n == 0 {
            return &buf[start..];
        }
    }
}

fn integer(
    out: &mut Output<'_, impl AccumulatorAllocator>,
    mut field: Field,
    arg: i64,
    sql: bool,
) -> DbResult<()> {
    let signed = matches!(field.code, b'd' | b'i' | b'r');
    let wide = sql || field.long || field.code == b'p';
    let arg = if wide {
        arg
    } else if signed {
        i64::from(arg as i32)
    } else {
        i64::from(arg as u32)
    };
    let (n, sign) = if signed {
        (
            arg.unsigned_abs(),
            if arg < 0 { Some(b'-') } else { field.sign },
        )
    } else {
        (arg as u64, None)
    };
    let (radix, charset, prefix): (_, _, &[u8]) = match field.code {
        b'x' => (16, LOWER_HEX, b"0x"),
        b'X' | b'p' => (
            16,
            UPPER_HEX,
            if field.code == b'p' { b"0x" } else { b"0X" },
        ),
        b'o' => (8, UPPER_HEX, b"0"),
        _ => (10, UPPER_HEX, b""),
    };
    let prefix = if field.alternate && n != 0 {
        prefix
    } else {
        b""
    };
    let ordinal: &[u8] = if field.code == b'r' {
        match (n / 10 % 10, n % 10) {
            (1, _) => b"th",
            (_, 1) => b"st",
            (_, 2) => b"nd",
            (_, 3) => b"rd",
            _ => b"th",
        }
    } else {
        b""
    };
    let group = field.group && matches!(field.code, b'd' | b'i' | b'u');
    let mut precision = field.precision.unwrap_or(0);
    if field.zero {
        field.width = field.width.saturating_sub(prefix.len());
        precision = precision.max(field.width.saturating_sub(usize::from(sign.is_some())));
    }
    let mut stack = [0; SQLITE_PRINT_BUF_SIZE];
    let mut heap;
    let buf = if precision < SQLITE_PRINT_BUF_SIZE - 10 - SQLITE_PRINT_BUF_SIZE / 3 {
        &mut stack[..]
    } else {
        let needed = precision + 10 + if group { precision / 3 } else { 0 };
        heap = out.temp(needed)?;
        heap.as_mut()
    };
    let mut raw = [0; 24];
    let raw = digits(n, radix, charset, &mut raw);
    let min_digits = precision.max(raw.len() + ordinal.len());
    let leading = min_digits - raw.len() - ordinal.len();
    let mut len = 0;
    if let Some(sign) = sign {
        buf[len] = sign;
        len += 1;
    }
    buf[len..len + prefix.len()].copy_from_slice(prefix);
    len += prefix.len();
    let bytes = std::iter::repeat_n(b'0', leading)
        .chain(raw.iter().copied())
        .chain(ordinal.iter().copied());
    for (i, byte) in bytes.enumerate() {
        if group && i != 0 && (min_digits - i).is_multiple_of(3) {
            buf[len] = b',';
            len += 1;
        }
        buf[len] = byte;
        len += 1;
    }
    padded(out, &field, &buf[..len], false);
    Ok(())
}

fn character(
    out: &mut Output<'_, impl AccumulatorAllocator>,
    mut field: Field,
    args: &mut Arguments<'_, '_>,
) -> DbResult<()> {
    let mut buf = [0; 4];
    let len = if args.is_sql() {
        match args.text(&field)? {
            Some(s) if !s.is_empty() => {
                let mut len = 1;
                if s[0] >= 0xc0 {
                    while len < 4 && s.get(len).is_some_and(|&byte| continuation(byte)) {
                        len += 1;
                    }
                }
                buf[..len].copy_from_slice(&s[..len]);
                len
            }
            _ => 1,
        }
    } else {
        // Unlike Rust char, SQLite %c also encodes surrogates and non-Unicode integers.
        let ch = args.integer()? as u32;
        let (len, lead, mask) = match ch {
            0..=0x7f => (1, 0, 0x7f),
            0x80..=0x7ff => (2, 0xc0, 0x1f),
            0x800..=0xffff => (3, 0xe0, 0x0f),
            _ => (4, 0xf0, 0x07),
        };
        buf[0] = lead | (((ch >> (6 * (len - 1))) as u8) & mask);
        for (i, byte) in buf[1..len].iter_mut().enumerate() {
            *byte = 0x80 | (((ch >> (6 * (len - 2 - i))) as u8) & 0x3f);
        }
        len
    };
    let text = &buf[..len];
    if let Some(count @ 2..) = field.precision {
        field.width = field.width.saturating_sub(count - 1);
        if field.width > 1 && !field.left {
            out.repeat(field.width - 1, b' ');
            field.width = 0;
        }
        out.append(text);
        let mut left = count - 2;
        let mut copies = 1;
        while left > 0 {
            let n = copies.min(left);
            if !out.copy_suffix(n * len) {
                break;
            }
            left -= n;
            copies *= 2;
        }
    }
    padded(out, &field, text, true);
    Ok(())
}

fn sql_quote(
    out: &mut Output<'_, impl AccumulatorAllocator>,
    field: &Field,
    text: Option<&[u8]>,
) -> DbResult<()> {
    let quote = if field.code == b'w' { b'"' } else { b'\'' };
    let wrap = field.code == b'Q' && text.is_some();
    let fallback: &[u8] = if field.code == b'Q' {
        b"NULL"
    } else {
        b"(NULL)"
    };
    let input = text_prefix(text.unwrap_or(fallback), field.precision, field.chars);
    let mut quotes = 0;
    let mut controls = 0;
    let mut backslashes = 0;
    for &byte in input {
        quotes += usize::from(byte == quote);
        controls += usize::from(byte < 0x20);
        backslashes += usize::from(byte == b'\\');
    }
    let escapes = field.alternate && (field.code == b'q' || (wrap && controls > 0));
    let unistr = wrap && escapes;
    let needed = input
        .len()
        .saturating_add(quotes)
        .saturating_add(if unistr { 13 } else { 3 })
        .saturating_add(if escapes {
            backslashes.saturating_add(controls.saturating_mul(5))
        } else {
            0
        });
    let mut stack = [0; SQLITE_PRINT_BUF_SIZE];
    let mut heap;
    let buf = if needed > stack.len() {
        heap = out.temp(needed)?;
        heap.as_mut()
    } else {
        &mut stack[..]
    };
    let mut tail = &mut buf[..];
    let opening: &[u8] = if unistr {
        b"unistr('"
    } else if wrap {
        b"'"
    } else {
        b""
    };
    put_bytes(&mut tail, opening);
    for &byte in input {
        if byte == quote || (escapes && byte == b'\\') {
            put_bytes(&mut tail, &[byte, byte]);
        } else if escapes && byte < 0x20 {
            put_bytes(
                &mut tail,
                &[
                    b'\\',
                    b'u',
                    b'0',
                    b'0',
                    LOWER_HEX[usize::from(byte >> 4)],
                    LOWER_HEX[usize::from(byte & 15)],
                ],
            );
        } else {
            put_bytes(&mut tail, &[byte]);
        }
    }
    let closing: &[u8] = if unistr {
        b"')"
    } else if wrap {
        b"'"
    } else {
        b""
    };
    put_bytes(&mut tail, closing);
    let unused = tail.len();
    padded(out, field, &buf[..buf.len() - unused], field.chars);
    Ok(())
}

fn put_bytes(tail: &mut &mut [u8], bytes: &[u8]) {
    let (slot, rest) = std::mem::take(tail).split_at_mut(bytes.len());
    slot.copy_from_slice(bytes);
    *tail = rest;
}

fn put_repeat(tail: &mut &mut [u8], count: usize, byte: u8) {
    let (slot, rest) = std::mem::take(tail).split_at_mut(count);
    slot.fill(byte);
    *tail = rest;
}

fn json_quote(out: &mut Output<'_, impl AccumulatorAllocator>, field: &Field, text: Option<&[u8]>) {
    let start = out.len();
    let quote = field.code == b'J';
    if let Some(bytes) = text {
        if quote {
            out.append(b"\"");
        }
        let mut limit = field.precision.unwrap_or(0x7fff_ffff).min(bytes.len());
        if field.precision.is_some() && field.chars {
            let mut i = 0;
            while i < limit && bytes[i] != 0 {
                if continuation(bytes[i]) && limit < bytes.len() {
                    limit += 1;
                }
                i += 1;
            }
            if i == limit {
                while bytes.get(limit).is_some_and(|&b| continuation(b)) {
                    limit += 1;
                }
            }
        }
        let bytes = c_bytes(&bytes[..limit]);
        let mut at = 0;
        for (i, &byte) in bytes.iter().enumerate() {
            let unicode = [
                b'\\',
                b'u',
                b'0',
                b'0',
                LOWER_HEX[usize::from(byte >> 4)],
                LOWER_HEX[usize::from(byte & 15)],
            ];
            let escaped: &[u8] = match byte {
                b'"' => b"\\\"",
                b'\\' => b"\\\\",
                8 => b"\\b",
                b'\t' => b"\\t",
                b'\n' => b"\\n",
                12 => b"\\f",
                b'\r' => b"\\r",
                1..=31 => &unicode,
                _ => continue,
            };
            if at < i {
                out.append(&bytes[at..i]);
            }
            out.append(escaped);
            at = i + 1;
        }
        if at < bytes.len() {
            out.append(&bytes[at..]);
        }
        if quote {
            out.append(b"\"");
        }
    } else if quote {
        out.append(b"null");
    }
    if field.width > 0 && out.acc.error().is_none() {
        let rendered = &out.text()[start..];
        let width = if field.chars {
            rendered.iter().filter(|&&byte| !continuation(byte)).count()
        } else {
            rendered.len()
        };
        let pad = field.width.saturating_sub(width);
        if pad != 0 {
            out.repeat(pad, b' ');
            if !field.left && out.acc.error().is_none() {
                out.text_mut()[start..].rotate_right(pad);
            }
        }
    }
}

fn floating(
    out: &mut Output<'_, impl AccumulatorAllocator>,
    field: &Field,
    value: f64,
    context: &PrintfContext<'_>,
) -> DbResult<()> {
    let generic = matches!(field.code, b'g' | b'G');
    let mut precision = field
        .precision
        .unwrap_or(6)
        .min(SQLITE_FP_PRECISION_LIMIT as usize);
    if generic {
        precision = precision.max(1);
    }
    let round = match field.code {
        b'f' => -(precision as i32),
        b'e' | b'E' => precision as i32 + 1,
        _ => precision as i32,
    };
    let negative;
    let point;
    let digits;
    let decoded;
    if value.is_nan() {
        padded(out, field, if field.zero { b"null" } else { b"NaN" }, false);
        return Ok(());
    } else if value.is_infinite() {
        negative = value.is_sign_negative();
        if !field.zero {
            let sign = if negative { Some(b'-') } else { field.sign };
            let text = [sign.unwrap_or_default(), b'I', b'n', b'f'];
            padded(out, field, &text[usize::from(sign.is_none())..], false);
            return Ok(());
        }
        point = 1000;
        digits = b"9".as_slice();
    } else {
        let decode = context.decode_float.unwrap_or(&crate::util::fp_decode);
        decoded = decode(value, round, if field.chars { 20 } else { 16 });
        negative = decoded.negative;
        point = decoded.decimal_point;
        digits = decoded
            .buffer
            .get(decoded.significant_digits.clone())
            .filter(|digits| {
                matches!(decoded.special, FpSpecial::Finite)
                    && (-323..=309).contains(&point)
                    && !digits.is_empty()
                    && digits.iter().all(u8::is_ascii_digit)
            })
            .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "invalid finite printf decode"))?;
    }

    let sign = if negative {
        if field.alternate && field.sign.is_none() && field.code == b'f' && point <= round {
            None
        } else {
            Some(b'-')
        }
    } else {
        field.sign
    };
    let exponent = point - 1;
    let scientific = if generic {
        precision -= 1;
        if exponent < -4 || exponent > precision as i32 {
            true
        } else {
            precision = (precision as i32 - exponent) as usize;
            false
        }
    } else {
        field.code != b'f'
    };
    let trim = if generic {
        !field.alternate
    } else {
        field.chars
    };
    let e2 = if scientific { 0 } else { exponent };
    let integer_places = (e2 + 1).max(0) as usize;
    let separators = if field.group {
        integer_places.saturating_sub(1) / 3
    } else {
        0
    };
    let needed = e2.max(0) as usize
        + precision
        + field.width
        + 10
        + if field.group && e2 > 0 {
            (e2 as usize).div_ceil(3)
        } else {
            0
        };
    let mut temporary = None;
    if out.len().saturating_add(needed) >= out.capacity() {
        if out.acc.max_allocation == 0 && out.acc.error().is_none() {
            temporary = Some(out.allocate_temp(needed)?);
        } else if out.enlarge(needed) < needed {
            return Ok(());
        }
    }

    let decimal = precision != 0 || field.alternate || field.chars;
    let mut leading = ((-1 - e2).max(0) as usize).min(precision);
    let start = integer_places.min(digits.len());
    let mut fraction = &digits[start..(start + precision - leading).min(digits.len())];
    let mut trailing = precision - leading - fraction.len();
    if trim {
        trailing = 0;
        while fraction.last() == Some(&b'0') {
            fraction = &fraction[..fraction.len() - 1];
        }
        if fraction.is_empty() {
            leading = 0;
            trailing = usize::from(decimal && field.chars);
        }
    }
    let decimal = decimal && (!trim || leading + fraction.len() + trailing != 0);
    let mag = exponent.unsigned_abs();
    let mut suffix = [0; 5];
    let suffix = if scientific {
        suffix[0] = if matches!(field.code, b'E' | b'G') {
            b'E'
        } else {
            b'e'
        };
        suffix[1] = if exponent < 0 { b'-' } else { b'+' };
        let mut at = 2;
        if mag >= 100 {
            suffix[at] = b'0' + (mag / 100) as u8;
            at += 1;
        }
        suffix[at] = b'0' + (mag / 10 % 10) as u8;
        suffix[at + 1] = b'0' + (mag % 10) as u8;
        &suffix[..at + 2]
    } else {
        &suffix[..0]
    };
    let len = usize::from(sign.is_some())
        + integer_places.max(1)
        + separators
        + usize::from(decimal)
        + leading
        + fraction.len()
        + trailing
        + suffix.len();
    let pad = field.width.saturating_sub(len);
    let output_len = len + pad;
    let offset = out.len();
    let buf = match &mut temporary {
        Some(allocation) => allocation.as_mut(),
        None => &mut out.storage_mut()[offset..],
    };
    let mut tail = &mut buf[..];
    if !field.left && !field.zero && pad != 0 {
        put_repeat(&mut tail, pad, b' ');
    }
    if let Some(sign) = sign {
        put_bytes(&mut tail, &[sign]);
    }
    if !field.left && field.zero && pad != 0 {
        put_repeat(&mut tail, pad, b'0');
    }
    if integer_places == 0 {
        put_bytes(&mut tail, b"0");
    } else if separators == 0 {
        put_bytes(&mut tail, &digits[..start]);
        put_repeat(&mut tail, integer_places - start, b'0');
    } else {
        for i in 0..integer_places {
            if i != 0 && (integer_places - i).is_multiple_of(3) {
                put_bytes(&mut tail, b",");
            }
            put_bytes(&mut tail, &[digits.get(i).copied().unwrap_or(b'0')]);
        }
    }
    if decimal {
        put_bytes(&mut tail, b".");
        put_repeat(&mut tail, leading, b'0');
        put_bytes(&mut tail, fraction);
        put_repeat(&mut tail, trailing, b'0');
    }
    put_bytes(&mut tail, suffix);
    if field.left {
        put_repeat(&mut tail, pad, b' ');
    }
    if let Some(mut temporary) = temporary {
        // The C fallback terminates at the unpadded end but appends the full field.
        temporary.as_mut()[len] = 0;
        out.append(&temporary.as_ref()[..output_len]);
    } else {
        out.advance(output_len);
        out.terminate();
    }
    Ok(())
}

fn source_item(
    out: &mut Output<'_, impl AccumulatorAllocator>,
    item: &SrcItem,
    prefer_name: bool,
) -> DbResult<()> {
    if let Some(alias) = item.alias.as_deref().filter(|_| !prefer_name) {
        out.append(c_bytes(alias));
    } else if let Some(name) = &item.name {
        if let SourceBinding::Database(database) = &item.binding {
            out.append(c_bytes(database));
            out.append(b".");
        }
        out.append(c_bytes(name));
    } else if let Some(alias) = &item.alias {
        out.append(c_bytes(alias));
    } else if let SourceBinding::Subquery(subquery) = &item.binding {
        let sel = &subquery.select;
        let id = || {
            sel.id
                .map(|id| id.0)
                .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "unnumbered SQLite subquery"))
        };
        let (prefix, number, suffix): (&[u8], _, &[u8]) =
            if sel.flags.contains(SelectFlags::NESTED_FROM) {
                (b"(join-", id()?, b")")
            } else if sel.flags.contains(SelectFlags::MULTI_VALUE) {
                let SourceArguments::ValuesRowCount(rows) = item.arguments else {
                    return Err(DbError::new(
                        ResultCode::INTERNAL,
                        "missing SQLite VALUES row count",
                    ));
                };
                (b"", rows, b"-ROW VALUES CLAUSE")
            } else {
                (b"(subquery-", id()?, b")")
            };
        let mut buf = [0; 10];
        out.append(prefix);
        out.append(digits(number.into(), 10, UPPER_HEX, &mut buf));
        out.append(suffix);
    } else {
        return Err(DbError::new(
            ResultCode::INTERNAL,
            "unnamed SQLite source item",
        ));
    }
    Ok(())
}

fn owned_text(
    out: &mut Output<'_, impl AccumulatorAllocator>,
    field: &Field,
    args: &mut Arguments<'_, '_>,
) -> DbResult<()> {
    let bytes = match args {
        Arguments::Foreign(args) => args.owned_text()?,
        _ => match args.native()? {
            PrintfArg::OwnedText(text) => text.take(),
            PrintfArg::Text(None) => None,
            _ => return Err(bad_argument()),
        },
    };
    if let Some(mut bytes) = bytes {
        if out.len() == 0
            && out.acc.max_allocation != 0
            && field.width == 0
            && field.precision.is_none()
            && out.acc.error().is_none()
            && matches!(bytes.storage, StringStorage::Allocated(_))
        {
            bytes.len = c_bytes(&bytes).len() & 0x7fff_ffff;
            out.acc.buffer = bytes;
            out.acc.printf_flags |= SQLITE_PRINTF_MALLOCED;
            out.base = None;
            return Ok(());
        }
        padded(
            out,
            field,
            text_prefix(&bytes, field.precision, field.chars),
            field.chars,
        );
    } else {
        padded(out, field, b"", field.chars);
    }
    Ok(())
}

fn render(
    out: &mut Output<'_, impl AccumulatorAllocator>,
    format: &[u8],
    mut args: Arguments<'_, '_>,
    context: &mut PrintfContext<'_>,
) -> DbResult<()> {
    if !args.is_sql() && out.acc.printf_flags() & SQLITE_PRINTF_SQLFUNC != 0 {
        return Err(bad_argument());
    }
    let format = c_bytes(format);
    let mut at = 0;
    while at < format.len() {
        if format[at] != b'%' {
            let end = format[at..]
                .iter()
                .position(|&byte| byte == b'%')
                .map_or(format.len(), |offset| at + offset);
            out.append(&format[at..end]);
            at = end;
            if at == format.len() {
                break;
            }
        }
        at += 1;
        if at == format.len() {
            out.append(b"%");
            break;
        }
        let field = parse_field(format, &mut at, &mut args)?;
        match field.code {
            b'd' | b'i' | b'u' | b'x' | b'X' | b'p' | b'o' | b'r' => {
                let value = args.integer_field(field.long, field.code == b'p')?;
                integer(out, field, value, args.is_sql())?;
            }
            b'f' | b'e' | b'E' | b'g' | b'G' => floating(out, &field, args.real()?, context)?,
            b'c' => character(out, field, &mut args)?,
            b'%' => padded(out, &field, b"%", false),
            b'n' => {
                if let Arguments::Foreign(args) = &mut args {
                    args.set_count(out.len() as i32);
                } else if !args.is_sql() {
                    let PrintfArg::Count(count) = args.native()? else {
                        return Err(bad_argument());
                    };
                    count.set(out.len() as i32);
                }
                out.append(b"");
            }
            b'z' if !args.is_sql() => owned_text(out, &field, &mut args)?,
            b's' | b'z' => {
                let text = args.text(&field)?;
                let text = text_prefix(
                    text.as_deref().unwrap_or_default(),
                    field.precision,
                    field.chars,
                );
                padded(out, &field, text, field.chars);
            }
            b'q' | b'Q' | b'w' => sql_quote(out, &field, args.text(&field)?.as_deref())?,
            b'j' | b'J' => json_quote(out, &field, args.text(&field)?.as_deref()),
            b'T' | b'S' if out.acc.printf_flags() & SQLITE_PRINTF_INTERNAL == 0 => break,
            b'T' if field.alternate => {
                let PrintfArg::Expr(expr) = args.native()? else {
                    return Err(bad_argument());
                };
                if let Some(expr) =
                    expr.filter(|expr| !matches!(expr.literal, ExprLiteral::Integer(_)))
                {
                    if let ExprLiteral::Token(text) = &expr.literal {
                        out.append(c_bytes(text));
                    }
                    if let Some(offset) = context.error_offset.as_deref_mut() {
                        sqlite3_record_error_offset_of_expr(offset, expr);
                    }
                }
                out.append(b"");
            }
            b'T' => {
                let PrintfArg::Token(token) = args.native()? else {
                    return Err(bad_argument());
                };
                if let Some(token) = token.filter(|token| !token.bytes.is_empty()) {
                    out.append(token.bytes);
                    if let (Some(offset), Some(sql)) =
                        (context.error_offset.as_deref_mut(), context.sql)
                    {
                        sqlite3_record_error_byte_offset(offset, sql, token);
                    }
                }
                out.append(b"");
            }
            b'S' => {
                let PrintfArg::Source(item) = args.native()? else {
                    return Err(bad_argument());
                };
                source_item(out, item, field.chars)?;
                out.append(b"");
            }
            _ => break,
        }
    }
    Ok(())
}

fn render_checked(
    out: &mut Output<'_, impl AccumulatorAllocator>,
    format: &[u8],
    args: Arguments<'_, '_>,
    context: &mut PrintfContext<'_>,
) -> DbResult<()> {
    let prior = out.acc.error();
    let result = render(out, format, args, context);
    if let Err(error) = &result {
        if out.acc.error().is_none() && matches!(error.code, ResultCode::NOMEM | ResultCode::TOOBIG)
        {
            out.set_error(error.code);
        }
    }
    if let (None, Some(code), Some(report)) = (prior, out.acc.error(), &mut context.report_error) {
        report(code);
    }
    result.and_then(|()| out.status())
}

/// SQL mode needs a connection-backed accumulator. Publication of a SQL result,
/// not this append, promotes accumulator-only OOM to connection OOM.
pub fn sqlite3_str_vappendf(
    acc: &mut StrAccum<impl AccumulatorAllocator>,
    format: &[u8],
    args: FormatArguments<'_, '_>,
    context: &mut PrintfContext<'_>,
) -> DbResult<()> {
    if matches!(args, FormatArguments::Sql(..)) && acc.allocator.connection().is_none() {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "SQL printf requires the connection allocator",
        ));
    }
    render_checked(&mut Output::new(acc), format, args.into(), context)
}

pub(crate) fn format_callback_values(
    memory: Option<&ConnectionMemory>,
    length_limit: usize,
    format: &[u8],
    args: &[FunctionValue<'_>],
) -> DbResult<Vec<u8>> {
    let maximum = u32::try_from(length_limit).unwrap_or(u32::MAX);
    let mut acc = StrAccum::new(maximum, SQLITE_PRINTF_SQLFUNC);
    let mut out = Output {
        memory,
        ..Output::new(&mut acc)
    };
    render_checked(
        &mut out,
        format,
        Arguments::Callback(args.iter()),
        &mut PrintfContext::default(),
    )
    .and_then(|()| {
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(out.len())?;
        bytes.extend_from_slice(out.text());
        Ok(bytes)
    })
    .inspect_err(|error| {
        // format() publishes accumulator errors as callback errors, including sticky OOM.
        if error.code == ResultCode::NOMEM {
            if let Some(memory) = memory {
                memory.oom_fault();
            }
        }
    })
}

pub fn sqlite3_str_appendf(
    acc: &mut StrAccum<impl AccumulatorAllocator>,
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<()> {
    sqlite3_str_vappendf(acc, format, FormatArguments::Native(args), context)
}

fn mprintf(
    mut acc: StrAccum<impl AccumulatorAllocator>,
    memory: Option<&ConnectionMemory>,
    format: &[u8],
    args: Arguments<'_, '_>,
    context: &mut PrintfContext<'_>,
) -> DbResult<FormattedString> {
    let mut base = [0; SQLITE_PRINT_BUF_SIZE];
    let mut out = Output {
        memory,
        ..Output::with_base(&mut acc, &mut base)
    };
    let result = render_checked(&mut out, format, args, context)
        .and_then(|()| {
            if out.base.is_some() {
                out.materialize().inspect_err(|_| {
                    if let Some(report) = &mut context.report_error {
                        report(ResultCode::NOMEM);
                    }
                })?;
            } else {
                out.terminate();
            }
            Ok(())
        });
    if acc.error() == Some(ResultCode::NOMEM) {
        if let Some(memory) = memory {
            memory.oom_fault();
        } else if let Some(allocator) = acc.allocator.connection() {
            allocator.oom_fault();
        }
    }
    result.map(|()| acc.buffer)
}

pub fn sqlite3_vmprintf(
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<FormattedString> {
    malloc_init()?;
    mprintf(
        StrAccum::new(SQLITE_MAX_LENGTH as u32, 0),
        None,
        format,
        Arguments::Native(args.iter()),
        context,
    )
}

pub fn sqlite3_mprintf(
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<FormattedString> {
    sqlite3_vmprintf(format, args, context)
}

pub fn sqlite3_vmprintf_internal(
    maximum: u32,
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<FormattedString> {
    let (allocator, mut diagnostics) = context.split();
    let allocator = allocator.ok_or_else(|| {
        DbError::new(
            ResultCode::MISUSE,
            "internal mprintf requires the connection allocator",
        )
    })?;
    mprintf(
        sqlite3_str_accum_init_with_allocator(None, maximum, SQLITE_PRINTF_INTERNAL, allocator),
        None,
        format,
        Arguments::Native(args.iter()),
        &mut diagnostics,
    )
}

/// Format with internal conversions using the connection's memory handle.
/// `context.allocator` is not used; diagnostic callbacks and offsets still apply.
pub fn sqlite3_vmprintf_for_connection(
    memory: &ConnectionMemory,
    maximum: u32,
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<FormattedString> {
    mprintf(
        StrAccum::new(maximum, SQLITE_PRINTF_INTERNAL),
        Some(memory),
        format,
        Arguments::Native(args.iter()),
        context,
    )
}

pub fn sqlite3_mprintf_internal(
    maximum: u32,
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<FormattedString> {
    sqlite3_vmprintf_internal(maximum, format, args, context)
}

pub fn sqlite3_vsnprintf(
    buffer: &mut [u8],
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<usize> {
    snprintf(buffer, format, Arguments::Native(args.iter()), context)
}

fn snprintf(
    buffer: &mut [u8],
    format: &[u8],
    args: Arguments<'_, '_>,
    context: &mut PrintfContext<'_>,
) -> DbResult<usize> {
    if buffer.is_empty() {
        return Ok(0);
    }
    let mut acc = StrAccum::new(0, 0);
    let mut out = Output::with_base(&mut acc, buffer);
    let result = render_checked(&mut out, format, args, context);
    out.terminate();
    match result {
        Err(error) if error.code != ResultCode::TOOBIG => Err(error),
        _ => Ok(out.len()),
    }
}

pub fn vmprintf_native(format: &[u8], args: &mut dyn NativePrintfArguments) -> DbResult<FormattedString> {
    malloc_init()?;
    mprintf(
        StrAccum::new(SQLITE_MAX_LENGTH as u32, 0),
        None,
        format,
        Arguments::Foreign(args),
        &mut PrintfContext::default(),
    )
}

pub fn vsnprintf_native(
    buffer: &mut [u8],
    format: &[u8],
    args: &mut dyn NativePrintfArguments,
) -> DbResult<usize> {
    snprintf(buffer, format, Arguments::Foreign(args), &mut PrintfContext::default())
}

pub fn sqlite3_snprintf(
    buffer: &mut [u8],
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<usize> {
    sqlite3_vsnprintf(buffer, format, args, context)
}

pub fn sqlite3_log(
    code: ResultCode,
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<()> {
    let log = SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .log
        .clone();
    if let Some(log) = log {
        render_log_message(&log, code, format, args, context)?;
    }
    Ok(())
}

fn render_log_message(
    log: &LogSink,
    code: ResultCode,
    format: &[u8],
    args: &[PrintfArg<'_>],
    context: &mut PrintfContext<'_>,
) -> DbResult<()> {
    let mut buffer = [0; SQLITE_MAX_LOG_MESSAGE];
    let mut acc = StrAccum::new(0, 0);
    let mut out = Output::with_base(&mut acc, &mut buffer);
    let result = render_checked(&mut out, format, Arguments::Native(args.iter()), context);
    log(code, c_bytes(out.text()));
    match result {
        Err(error) if error.code != ResultCode::TOOBIG => Err(error),
        _ => Ok(()),
    }
}

const RCSTR_HEADER: usize = std::mem::size_of::<u64>();

#[derive(Debug)]
pub struct RcString {
    allocation: Allocation,
    len: usize,
}

impl Deref for RcString {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.allocation.as_ref()[RCSTR_HEADER..RCSTR_HEADER + self.len]
    }
}

impl DerefMut for RcString {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.allocation.as_mut()[RCSTR_HEADER..RCSTR_HEADER + self.len]
    }
}

fn rcstr_size(size: usize) -> DbResult<usize> {
    size.checked_add(RCSTR_HEADER + 1)
        .filter(|&bytes| bytes <= SQLITE_MAX_ALLOCATION_SIZE)
        .ok_or_else(|| accumulator_error(ResultCode::NOMEM))
}

pub fn sqlite3_rc_str_new(size: usize) -> DbResult<RCStr> {
    let bytes = rcstr_size(size)?;
    malloc_init()?;
    let mut string = RcString {
        allocation: global_heap().allocate(bytes)?,
        len: size + 1,
    };
    string.fill(0);
    Ok(Arc::new(string))
}

pub fn sqlite3_rc_str_ref(string: &RCStr) -> RCStr {
    Arc::clone(string)
}

pub fn sqlite3_rc_str_unref(string: RCStr) {
    drop(string);
}

pub fn sqlite3_rc_str_resize(mut string: RCStr, size: usize) -> DbResult<RCStr> {
    let bytes = rcstr_size(size)?;
    let original = Arc::get_mut(&mut string)
        .ok_or_else(|| DbError::new(ResultCode::MISUSE, "cannot resize a shared SQLite string"))?;
    let keep = size.min(original.len - 1);
    global_heap().reallocate(&mut original.allocation, bytes)?;
    original.len = size + 1;
    original[keep..].fill(0);
    Ok(string)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::malloc::{DbMemory, Heap, GLOBAL_HEAP_TEST};
    use crate::sqliteint::{CursorId, Encoding, ExprOp, Parse, SQLITE_U64_DIGITS};
    use crate::status::SQLITE_STATUS_MEMORY_USED;

    struct RejectGlobalAllocations {
        hard_limit: i64,
        soft_limit: i64,
    }

    impl RejectGlobalAllocations {
        fn new() -> Self {
            malloc_init().unwrap();
            let heap = global_heap();
            let soft_limit = heap.soft_heap_limit(-1);
            let hard_limit = heap.hard_heap_limit(1);
            Self {
                hard_limit,
                soft_limit,
            }
        }
    }

    impl Drop for RejectGlobalAllocations {
        fn drop(&mut self) {
            let heap = global_heap();
            heap.hard_heap_limit(self.hard_limit);
            heap.soft_heap_limit(self.soft_limit);
        }
    }

    fn format(format: &[u8], args: &[PrintfArg<'_>]) -> FormattedString {
        sqlite3_mprintf(format, args, &mut PrintfContext::default()).unwrap()
    }

    #[test]
    fn decimal_radix_ordinal_and_star_fields() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        use PrintfArg::{Integer as I, Unsigned as U};
        assert_eq!(
            &*format(
                b"%lld|%,.8d|%#08x|%#X|%#o|%.0x|%p|%r|%r|%r|%*.*d",
                &[
                    I(i64::MIN),
                    I(1234),
                    U(0xab),
                    U(0xab),
                    U(8),
                    U(0),
                    U(0xab),
                    I(-11),
                    I(22),
                    I(23),
                    I(-6),
                    I(-4),
                    I(7)
                ]
            ),
            b"-9223372036854775808|00,001,234|0x0000ab|0XAB|010|0|AB|-11th|22nd|23rd|0007  "
        );
        assert_eq!(
            &*format(b"%u %d %4294967298d", &[I(-1), I(i64::MAX), I(4)]),
            b"4294967295 -1  4"
        );
    }

    #[test]
    fn sql_and_json_escaping_use_distinct_rules() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        use PrintfArg::Text;
        assert_eq!(
            &*format(
                b"%q|%Q|%w|%#q|%#Q|%#Q",
                &[
                    Text(Some(b"O'B")),
                    Text(None),
                    Text(Some(b"a\"b")),
                    Text(Some(b"a\\\x1fb'")),
                    Text(Some(b"a\\\n'b")),
                    Text(Some(b"a\\b")),
                ]
            ),
            b"O''B|NULL|a\"\"b|a\\\\\\u001fb''|unistr('a\\\\\\u000a''b')|'a\\b'"
        );
        assert_eq!(
            &*format(
                b"%!6.1J|%j|%J|%j",
                &[
                    Text(Some(b"\xc3\xa9x")),
                    Text(Some(b"\"\\\n\x0b\t\0suffix")),
                    Text(None),
                    Text(None),
                ]
            ),
            b"   \"\xc3\xa9\"|\\\"\\\\\\n\\u000b\\t|null|"
        );
        assert_eq!(
            &*format(
                b"[%!4.1s][%.1s][%!5.3c]",
                &[
                    Text(Some(b"\xc3\xa9x")),
                    Text(Some(b"\xc3\xa9x")),
                    PrintfArg::Unsigned(0xd800)
                ]
            ),
            b"[   \xc3\xa9][\xc3][  \xed\xa0\x80\xed\xa0\x80\xed\xa0\x80]"
        );
    }

    #[test]
    fn accumulator_reserves_the_terminator_and_keeps_sticky_errors() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut acc = sqlite3_str_new(Some(5));
        assert_eq!(
            sqlite3_str_finish(Some(sqlite3_str_new(None))).unwrap(),
            None
        );
        sqlite3_str_appendall(&mut acc, Some(b"abc\0def")).unwrap();
        sqlite3_str_truncate(Some(&mut acc), -1);
        assert_eq!(sqlite3_str_length(Some(&acc)), 3);
        sqlite3_str_truncate(Some(&mut acc), 2);
        sqlite3_str_appendchar(&mut acc, 2, b'!').unwrap();
        assert_eq!(sqlite3_str_value(Some(&acc)), Some(b"ab!!".as_slice()));
        assert_eq!(
            sqlite3_str_append(&mut acc, b"xxxx").unwrap_err().code,
            ResultCode::TOOBIG
        );
        assert_eq!(sqlite3_str_value(Some(&acc)), None);
        sqlite3_str_reset(&mut acc);
        assert_eq!(sqlite3_str_errcode(Some(&acc)), ResultCode::TOOBIG);
        assert_eq!(
            sqlite3_str_finish(Some(acc)).unwrap_err().code,
            ResultCode::TOOBIG
        );
    }

    #[test]
    fn snprintf_truncates_in_place_but_stops_on_oversized_temporary() {
        let mut ctx = PrintfContext::default();
        let mut buf = [0xaa; 8];
        let count = Cell::new(-1);
        let args = [PrintfArg::Text(Some(b"12345678")), PrintfArg::Count(&count)];
        assert_eq!(
            sqlite3_snprintf(&mut buf, b"%s%n", &args, &mut ctx).unwrap(),
            7
        );
        assert_eq!(&buf, b"1234567\0");
        assert_eq!(count.get(), 7);

        count.set(-1);
        let args = [PrintfArg::Integer(3), PrintfArg::Count(&count)];
        assert_eq!(
            sqlite3_snprintf(&mut buf, b"abc%.38d%n", &args, &mut ctx).unwrap(),
            3
        );
        assert_eq!(&buf[..4], b"abc\0");
        assert_eq!(count.get(), -1);
        assert_eq!(sqlite3_snprintf(&mut [], b"%d", &[], &mut ctx).unwrap(), 0);
    }

    #[test]
    fn ownership_and_unknown_conversion_follow_sqlite() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let text = Cell::new(Some(format(
            b"abc%c%s",
            &[PrintfArg::Integer(0), PrintfArg::Text(Some(b"suffix"))],
        )));
        let count = Cell::new(-1);
        let args = [PrintfArg::OwnedText(&text), PrintfArg::Count(&count)];
        assert_eq!(&*format(b"%z!%n[%V] discarded", &args), b"abc![");
        assert_eq!(count.get(), 4);
        assert!(text.into_inner().is_none());
        assert_eq!(&*format(b"%s %", &[PrintfArg::Text(None)]), b" %");
        assert_eq!(
            sqlite3_mprintf(b"%d", &[], &mut PrintfContext::default())
                .unwrap_err()
                .code,
            ResultCode::MISUSE
        );
    }

    #[test]
    fn floating_uses_sqlite_rounding_requests_and_renders_special_values() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let decode = |n: f64, round, max| {
            let (bytes, point): (&[u8], _) = if n == 49.47 {
                assert_eq!((round, max), (17, 20));
                (b"4947", 2)
            } else if n == -0.00001 {
                assert_eq!((round, max), (-2, 16));
                (b"1", -4)
            } else {
                assert_eq!((n, round, max), (12345.0, -1, 16));
                (b"12345", 5)
            };
            let mut buffer = [0; SQLITE_U64_DIGITS + 1];
            buffer[..bytes.len()].copy_from_slice(bytes);
            FpDecode {
                decimal_point: point,
                negative: n < 0.0,
                special: FpSpecial::Finite,
                buffer,
                significant_digits: 0..bytes.len(),
            }
        };
        let mut ctx = PrintfContext {
            decode_float: Some(&decode),
            ..PrintfContext::default()
        };
        use PrintfArg::Real;
        assert_eq!(
            &*sqlite3_mprintf(
                b"%!.17g|%#.2f|%+#.2f|%,.1f|%+8f|%0g|%0G",
                &[
                    Real(49.47),
                    Real(-0.00001),
                    Real(-0.00001),
                    Real(12345.0),
                    Real(f64::INFINITY),
                    Real(f64::NAN),
                    Real(f64::NEG_INFINITY)
                ],
                &mut ctx
            )
            .unwrap(),
            b"49.47|0.00|-0.00|12,345.0|    +Inf|null|-9E+999"
        );
        let mut buf = [0; 5];
        sqlite3_snprintf(&mut buf, b"%010,.1f", &[Real(12345.0)], &mut ctx).unwrap();
        // A misplaced flag is an unknown conversion; SQLite stops rather than guessing.
        assert_eq!(buf[0], 0);
        sqlite3_snprintf(&mut buf, b"%,010.1f", &[Real(12345.0)], &mut ctx).unwrap();
        assert_eq!(&buf, b"0012\0");
    }

    #[test]
    fn fixed_float_fallback_keeps_the_unpadded_nul_and_the_padded_length() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let decode = |_: f64, _, _| {
            let mut buffer = [0; SQLITE_U64_DIGITS + 1];
            buffer[0] = b'1';
            FpDecode {
                decimal_point: 1,
                negative: false,
                special: FpSpecial::Finite,
                buffer,
                significant_digits: 0..1,
            }
        };
        let mut ctx = PrintfContext {
            decode_float: Some(&decode),
            ..PrintfContext::default()
        };
        let count = Cell::new(-1);
        let args = [PrintfArg::Real(1.0), PrintfArg::Count(&count)];
        let mut buf = [0xaa; 11];
        assert_eq!(
            sqlite3_snprintf(&mut buf, b"%10.1f%n", &args, &mut ctx).unwrap(),
            10
        );
        assert_eq!(&buf, b"   \0   1.0\0");
        assert_eq!(count.get(), 10);
        let mut buf = [0xaa; 12];
        sqlite3_snprintf(&mut buf, b"%-10.1f%n!", &args, &mut ctx).unwrap();
        assert_eq!(&buf, b"1.0\0      !\0");
        assert_eq!(count.get(), 10);
        let mut buf = [0xaa; 22];
        sqlite3_snprintf(&mut buf, b"%10.1f", &args, &mut ctx).unwrap();
        assert_eq!(&buf[..11], b"       1.0\0");
    }

    struct TestSqlValues;

    impl SqlPrintfValues for TestSqlValues {
        fn integer(&self, value: &Value) -> DbResult<i64> {
            match value {
                Value::Integer(n) => Ok(*n),
                _ => Err(bad_argument()),
            }
        }

        fn real(&self, value: &Value) -> DbResult<f64> {
            match value {
                Value::Real(n) => Ok(*n),
                _ => Err(bad_argument()),
            }
        }

        fn text<'a>(&self, value: &'a Value) -> DbResult<Option<Cow<'a, [u8]>>> {
            match value {
                Value::Text {
                    bytes,
                    encoding: Encoding::Utf8,
                } => Ok(Some(Cow::Borrowed(bytes))),
                _ => Err(bad_argument()),
            }
        }
    }

    #[test]
    fn sql_argument_list_uses_defaults_without_consuming_for_percent_n() {
        let values = [
            Value::Integer(i64::MAX),
            Value::Text {
                bytes: b"\xc3\xa9abc".to_vec(),
                encoding: Encoding::Utf8,
            },
        ];
        let mut args = PrintfArguments {
            args: &values,
            used: 0,
        };
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap, Arc::default());
        db.configure_lookaside(64, 2).unwrap();
        let mut allocator = db.allocator();
        let mut acc =
            sqlite3_str_accum_init_with_allocator(None, 128, SQLITE_PRINTF_SQLFUNC, &mut allocator);
        sqlite3_str_vappendf(
            &mut acc,
            b"%n%d|%.2c|%d|%Q",
            FormatArguments::Sql(&mut args, &TestSqlValues),
            &mut PrintfContext::default(),
        )
        .unwrap();
        assert_eq!(acc.text(), b"9223372036854775807|\xc3\xa9\xc3\xa9|0|NULL");
        assert_eq!(args.used, 2);
        let text = sqlite3_str_accum_finish(acc).unwrap().unwrap();
        assert_eq!(db.lookaside_status(false).0, 1);
        drop(text);
        assert_eq!(db.lookaside_status(false).0, 0);
    }

    #[test]
    fn sql_formatter_growth_obeys_hard_limits_and_marks_connection_oom() {
        let heap = Heap::new(true);
        heap.hard_heap_limit(32);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        let mut args = PrintfArguments { args: &[], used: 0 };
        let mut reports = Vec::new();
        {
            let mut allocator = db.allocator();
            let mut acc = sqlite3_str_accum_init_with_allocator(
                None,
                128,
                SQLITE_PRINTF_SQLFUNC,
                &mut allocator,
            );
            let mut report = |code| reports.push(code);
            let mut ctx = PrintfContext {
                report_error: Some(&mut report),
                ..PrintfContext::default()
            };
            assert_eq!(
                sqlite3_str_vappendf(
                    &mut acc,
                    b"ok%031d",
                    FormatArguments::Sql(&mut args, &TestSqlValues),
                    &mut ctx,
                )
                .unwrap_err()
                .code,
                ResultCode::NOMEM,
            );
            sqlite3_str_reset(&mut acc);
            assert_eq!(
                sqlite3_str_vappendf(
                    &mut acc,
                    b"x",
                    FormatArguments::Sql(&mut args, &TestSqlValues),
                    &mut ctx,
                )
                .unwrap_err()
                .code,
                ResultCode::NOMEM,
            );
            assert!(acc.text().is_empty());
        }
        assert_eq!(reports, [ResultCode::NOMEM]);
        assert!(db.malloc_failed());
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), 0);
    }

    #[test]
    fn plain_append_grows_connection_text_out_of_lookaside() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        db.configure_lookaside(64, 2).unwrap();
        let backing = heap.status().value(SQLITE_STATUS_MEMORY_USED);
        let mut allocator = db.allocator();
        let mut acc = sqlite3_str_accum_init_with_allocator(None, 256, 0, &mut allocator);
        sqlite3_str_appendf(
            &mut acc,
            b"%s",
            &[PrintfArg::Text(Some(b"prefix:"))],
            &mut PrintfContext::default(),
        )
        .unwrap();
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), backing);

        let suffix = [b'x'; 64];
        sqlite3_str_append(&mut acc, &suffix).unwrap();
        let text = sqlite3_str_accum_finish(acc).unwrap().unwrap();
        assert_eq!(&text[..7], b"prefix:");
        assert_eq!(&text[7..], &suffix);
        assert_eq!(text.storage()[text.len()], 0);
        assert_eq!(db.lookaside_status(false), (0, 1));
        assert!(heap.status().value(SQLITE_STATUS_MEMORY_USED) > backing);
        drop(text);
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), backing);
    }

    #[test]
    fn take_text_detaches_owned_base_without_allocating_or_clearing_errors() {
        let heap = Heap::new(true);
        heap.hard_heap_limit(1);
        let mut db = DbMemory::new(heap, Arc::default());
        let mut allocator = db.allocator();
        let mut acc = sqlite3_str_accum_init_with_allocator(
            Some(vec![b'x'; 8]),
            8,
            SQLITE_PRINTF_INTERNAL,
            &mut allocator,
        );
        acc.append(b"a\0b").unwrap();
        let text = acc.take_text().unwrap().unwrap();
        assert_eq!(&*text, b"a\0b");
        assert_eq!(&text.storage()[..4], b"a\0b\0");
        assert!(acc.take_text().unwrap().is_none());
        assert_eq!(acc.printf_flags(), SQLITE_PRINTF_INTERNAL);

        assert_eq!(
            acc.append(b"12345678").unwrap_err().code,
            ResultCode::TOOBIG
        );
        assert_eq!(acc.take_text().unwrap_err().code, ResultCode::TOOBIG);
        assert_eq!(&*text, b"a\0b");
    }

    #[test]
    fn connection_handle_formats_internal_tokens_in_lookaside() {
        let mut db = DbMemory::new(Heap::new(true), Arc::default());
        db.configure_lookaside(64, 2).unwrap();
        let sql = b"select bad";
        let token = Token {
            bytes: &sql[7..],
            offset: 7,
        };
        let mut offset = ErrorOffset::Searching;
        let text = sqlite3_vmprintf_for_connection(
            &db.memory(),
            128,
            b"near %T",
            &[PrintfArg::Token(Some(token))],
            &mut PrintfContext {
                sql: Some(sql),
                error_offset: Some(&mut offset),
                ..PrintfContext::default()
            },
        )
        .unwrap();
        assert_eq!(&*text, b"near bad");
        assert_eq!(text.storage()[text.len()], 0);
        assert_eq!(offset, ErrorOffset::Located(7));
        assert_eq!(db.lookaside_status(false).0, 1);
        drop(text);
        assert_eq!(db.lookaside_status(false).0, 0);
    }

    #[test]
    fn connection_handle_grows_output_within_the_formatter_and_heap_limits() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        db.configure_lookaside(128, 2).unwrap();
        let backing = heap.status().value(SQLITE_STATUS_MEMORY_USED);
        let memory = db.memory();
        let prefix = [b'a'; SQLITE_PRINT_BUF_SIZE];
        let suffix = [b'b'; 128];
        let args = [
            PrintfArg::Text(Some(&prefix)),
            PrintfArg::Text(Some(&suffix)),
        ];
        let mut context = PrintfContext::default();
        assert_eq!(
            sqlite3_vmprintf_for_connection(&memory, 128, b"%s%s", &args, &mut context)
                .unwrap_err()
                .code,
            ResultCode::TOOBIG
        );
        assert!(!memory.malloc_failed());
        assert_eq!(db.lookaside_status(false), (0, 1));

        let text =
            sqlite3_vmprintf_for_connection(&memory, 512, b"%s%s", &args, &mut context).unwrap();
        assert_eq!(&text[..prefix.len()], &prefix);
        assert_eq!(&text[prefix.len()..], &suffix);
        assert_eq!(text.storage()[text.len()], 0);
        assert_eq!(db.lookaside_status(false).0, 0);
        assert!(heap.status().value(SQLITE_STATUS_MEMORY_USED) > backing);
        drop(text);
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), backing);

        heap.hard_heap_limit(1);
        assert_eq!(
            sqlite3_vmprintf_for_connection(&memory, 512, b"%s%s", &args, &mut context)
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
        assert!(db.malloc_failed());
        assert_eq!(db.lookaside_status(false).0, 0);
        assert_eq!(heap.status().value(SQLITE_STATUS_MEMORY_USED), backing);
    }

    #[test]
    fn finish_materializes_connection_base_in_lookaside_under_heap_limit() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        malloc_init().unwrap();
        let mut db = DbMemory::default();
        db.configure_lookaside(64, 2).unwrap();
        let _limit = RejectGlobalAllocations::new();
        let mut standalone = sqlite3_str_accum_init(Some(vec![0; 16]), 128, 0);
        standalone.append(b"short").unwrap();
        assert_eq!(standalone.finish().unwrap_err().code, ResultCode::NOMEM);

        let mut allocator = db.allocator();
        let mut acc =
            sqlite3_str_accum_init_with_allocator(Some(vec![0; 16]), 128, 0, &mut allocator);
        acc.append(b"short").unwrap();
        assert!(!acc.is_malloced());
        let text = acc.finish().unwrap().bytes;
        assert_eq!(&*text, b"short");
        assert_eq!(text.storage()[text.len()], 0);
        assert_eq!(db.lookaside_status(false).0, 1);
        drop(text);
        assert_eq!(db.lookaside_status(false).0, 0);
    }

    #[test]
    fn scratch_oom_faults_connection_only_at_internal_mprintf_boundary() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let _limit = RejectGlobalAllocations::new();
        let interrupt = Arc::default();
        let mut db = DbMemory::new(Heap::new(true), Arc::clone(&interrupt));
        db.configure_lookaside(64, 2).unwrap();
        let quoted = [b'\''; SQLITE_PRINT_BUF_SIZE];
        let args = [PrintfArg::Text(Some(&quoted))];
        {
            let mut allocator = db.allocator();
            let mut acc = sqlite3_str_accum_init_with_allocator(None, 512, 0, &mut allocator);
            assert_eq!(
                sqlite3_str_appendf(&mut acc, b"prefix:%q", &args, &mut PrintfContext::default())
                    .unwrap_err()
                    .code,
                ResultCode::NOMEM
            );
            assert_eq!(acc.finish().unwrap_err().code, ResultCode::NOMEM);
        }
        assert!(!db.malloc_failed());
        assert_eq!(db.lookaside_status(false), (0, 1));
        let slot = db.allocator().db_malloc_raw(8).unwrap();
        assert_eq!(db.lookaside_status(false).0, 1);
        drop(slot);

        let mut allocator = db.allocator();
        let mut context = PrintfContext {
            allocator: Some(&mut allocator),
            ..PrintfContext::default()
        };
        assert_eq!(
            sqlite3_vmprintf_internal(512, b"%q", &args, &mut context)
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
        assert!(db.malloc_failed());

        db.allocator().oom_clear();
        db.set_vm_depth(1);
        let memory = db.memory();
        let mut reports = Vec::new();
        let mut report = |code| reports.push(code);
        let mut context = PrintfContext {
            report_error: Some(&mut report),
            ..PrintfContext::default()
        };
        assert_eq!(
            sqlite3_vmprintf_for_connection(&memory, 512, b"%q", &args, &mut context)
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
        assert_eq!(reports, [ResultCode::NOMEM]);
        assert!(memory.malloc_failed());
        assert!(interrupt.load());
        assert_eq!(
            sqlite3_vmprintf_for_connection(
                &memory,
                512,
                b"short",
                &[],
                &mut PrintfContext::default(),
            )
            .unwrap_err()
            .code,
            ResultCode::NOMEM
        );
    }

    #[test]
    fn internal_formats_preserve_token_offsets_and_source_names() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut db = DbMemory::new(Heap::new(true), Arc::default());
        let mut allocator = db.allocator();
        let table = SrcItem {
            name: Some(Box::from(b"table".as_slice())),
            alias: Some(Box::from(b"alias".as_slice())),
            binding: SourceBinding::Database(Box::from(b"db".as_slice())),
            ..SrcItem::default()
        };
        let mut join = Expr::new(ExprOp::Column, ExprOrigin::Join(CursorId(0)));
        join.literal = ExprLiteral::Token(Box::from(b"column".as_slice()));
        join.left = Some(Box::new(Expr::new(ExprOp::Column, ExprOrigin::Offset(12))));
        let input = b"select bad, column";
        let tok = Token {
            bytes: &input[7..10],
            offset: 7,
        };
        let mut offset = ErrorOffset::Searching;
        let mut ctx = PrintfContext {
            sql: Some(input),
            error_offset: Some(&mut offset),
            allocator: Some(&mut allocator),
            ..PrintfContext::default()
        };
        let args = [
            PrintfArg::Token(Some(tok)),
            PrintfArg::Source(&table),
            PrintfArg::Source(&table),
        ];
        assert_eq!(
            &*sqlite3_mprintf_internal(500, b"%T %S %!S", &args, &mut ctx).unwrap(),
            b"bad alias db.table"
        );
        assert_eq!(ctx.error_offset.as_deref(), Some(&ErrorOffset::Located(7)));
        assert_eq!(
            &*sqlite3_mprintf_internal(500, b"%#T", &[PrintfArg::Expr(Some(&join))], &mut ctx)
                .unwrap(),
            b"column"
        );
        assert_eq!(ctx.error_offset.as_deref(), Some(&ErrorOffset::Located(12)));
        *ctx.error_offset.as_deref_mut().unwrap() = ErrorOffset::Searching;
        let foreign = b"bad".to_vec();
        let args = [PrintfArg::Token(Some(Token {
            bytes: &foreign,
            ..tok
        }))];
        assert_eq!(
            &*sqlite3_mprintf_internal(500, b"%T", &args, &mut ctx).unwrap(),
            b"bad"
        );
        assert_eq!(ctx.error_offset.as_deref(), Some(&ErrorOffset::Searching));
        ctx.sql = Some(&input[1..]);
        sqlite3_mprintf_internal(500, b"%T", &[PrintfArg::Token(Some(tok))], &mut ctx).unwrap();
        assert_eq!(ctx.error_offset.as_deref(), Some(&ErrorOffset::Located(6)));

        let mut tokenless = Expr::new(ExprOp::Column, ExprOrigin::Offset(9));
        let args = [PrintfArg::Expr(Some(&tokenless))];
        assert!(sqlite3_mprintf_internal(500, b"%#T", &args, &mut ctx)
            .unwrap()
            .is_empty());
        assert_eq!(ctx.error_offset.as_deref(), Some(&ErrorOffset::Located(9)));
        tokenless.literal = ExprLiteral::Integer(123);
        tokenless.origin = ExprOrigin::Offset(10);
        let args = [PrintfArg::Expr(Some(&tokenless))];
        assert!(sqlite3_mprintf_internal(500, b"%#T", &args, &mut ctx)
            .unwrap()
            .is_empty());
        assert_eq!(ctx.error_offset.as_deref(), Some(&ErrorOffset::Located(9)));
        assert_eq!(&*format(b"public:%T tail", &[]), b"public:");
    }

    #[test]
    fn log_truncates_without_changing_code() {
        let events = Arc::new(std::sync::Mutex::new(Vec::new()));
        let sink: LogSink = Arc::new({
            let events = events.clone();
            move |code, bytes| events.lock().unwrap().push((code, bytes.to_vec()))
        });
        render_log_message(
            &sink,
            ResultCode::NOMEM,
            b"%s",
            &[PrintfArg::Text(Some(&[b'x'; SQLITE_MAX_LOG_MESSAGE]))],
            &mut PrintfContext::default(),
        )
        .unwrap();
        assert_eq!(
            *events.lock().unwrap(),
            [(ResultCode::NOMEM, vec![b'x'; SQLITE_MAX_LOG_MESSAGE - 1])]
        );
    }

    #[test]
    fn public_formatter_decodes_finite_values_without_an_override() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let formatted = sqlite3_mprintf(
            b"%.1f",
            &[PrintfArg::Real(1.0)],
            &mut PrintfContext::default(),
        )
        .unwrap();
        assert_eq!(&*formatted, b"1.0");
    }

    #[test]
    fn plain_and_formatted_overflow_notify_only_the_active_parser() {
        let mut db = DbMemory::new(Heap::new(true), Arc::default());
        let mut active = Parse::default();
        let mut outer = Parse::default();
        for formatted in [false, true] {
            let mut parsers = [&mut active, &mut outer];
            let mut allocator = db.allocator_with_parsers(&mut parsers);
            let mut acc = sqlite3_str_accum_init_with_allocator(None, 4, 0, &mut allocator);
            let error = if formatted {
                sqlite3_str_appendf(
                    &mut acc,
                    b"%05d",
                    &[PrintfArg::Integer(1)],
                    &mut PrintfContext::default(),
                )
            } else {
                sqlite3_str_append(&mut acc, b"12345")
            };
            assert_eq!(error.unwrap_err().code, ResultCode::TOOBIG);
            assert_eq!(
                sqlite3_str_append(&mut acc, b"x").unwrap_err().code,
                ResultCode::TOOBIG
            );
        }
        assert_eq!(active.errors, 2);
        assert_eq!(active.error.unwrap().code, ResultCode::TOOBIG);
        assert_eq!(outer.errors, 0);
        assert!(outer.error.is_none());
        assert!(!db.malloc_failed());
    }

    #[test]
    fn rcstr_resize_requires_unique_ownership_and_preserves_binary_payload() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let mut original = sqlite3_rc_str_new(3).unwrap();
        Arc::get_mut(&mut original).unwrap()[..3].copy_from_slice(b"a\0b");
        let shared = sqlite3_rc_str_ref(&original);
        assert_eq!(
            sqlite3_rc_str_resize(shared, 8).unwrap_err().code,
            ResultCode::MISUSE
        );
        let grown = sqlite3_rc_str_resize(original, 5).unwrap();
        assert_eq!(&**grown, b"a\0b\0\0\0");
        let shrunk = sqlite3_rc_str_resize(grown, 1).unwrap();
        assert_eq!(&**shrunk, b"a\0");
        sqlite3_rc_str_unref(shrunk);
    }
}
