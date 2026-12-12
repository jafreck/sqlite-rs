//! SQLite's byte, numeric, and diagnostic primitives.

use crate::global::{is_digit, is_quote, is_space, is_xdigit, to_lower, SQLITE3_CONFIG};
use crate::malloc::{Allocation, DbAllocator};
use crate::printf::{
    sqlite3_log, ErrorOffset, PrintfArg, PrintfContext, SQLITE_FP_PRECISION_LIMIT,
};
use crate::sqliteint::{
    Allocator, ByteCodec, Column, ColumnFlags, DbError, DbResult, Encoding, Expr, ExprFlags,
    ExprLiteral, ExprOp, FpDecode, FpSpecial, IntegerParse, InterruptFlag, LogEst, OpenState,
    Parse, ResultCode, Token, VariableNumber, VarintCodec, SQLITE_DIGIT_SEPARATOR,
    SQLITE_U64_DIGITS,
};
use std::borrow::Cow;

pub fn fault_sim(id: i32) -> ResultCode {
    let hook = SQLITE3_CONFIG
        .read()
        .expect("SQLite configuration lock")
        .fault_hook
        .clone();
    hook.map_or(ResultCode::OK, |hook| hook(id))
}

pub const fn is_nan(value: f64) -> bool {
    value.is_nan()
}

pub const fn is_overflow(value: f64) -> bool {
    !value.is_finite()
}

pub(crate) fn terminated(text: &[u8]) -> &[u8] {
    text.split(|&byte| byte == 0).next().unwrap_or_default()
}

pub fn strlen30(text: Option<&[u8]>) -> usize {
    text.map_or(0, |text| terminated(text).len() & 0x3fff_ffff)
}

pub fn column_type<'a>(column: &'a Column, fallback: &'a [u8]) -> &'a [u8] {
    if column.flags.contains(ColumnFlags::HAS_TYPE) {
        column
            .declared_type
            .as_deref()
            .expect("column has declared type")
    } else {
        column.standard_type.standard_name().unwrap_or(fallback)
    }
}

#[derive(Debug)]
pub struct ConnectionError {
    pub code: ResultCode,
    pub byte_offset: ErrorOffset,
    pub system_errno: i32,
    // The error-value slot, once created, persists even when its message is cleared.
    message: Option<Option<Cow<'static, [u8]>>>,
}

impl Default for ConnectionError {
    fn default() -> Self {
        Self {
            code: ResultCode::OK,
            byte_offset: ErrorOffset::Unknown,
            system_errno: 0,
            message: None,
        }
    }
}

impl ConnectionError {
    pub fn message(&self) -> Option<&[u8]> {
        self.message.as_ref().and_then(Option::as_deref)
    }
}

pub fn system_error(
    state: &mut ConnectionError,
    code: ResultCode,
    last_error: impl FnOnce() -> i32,
) {
    if code != ResultCode::IOERR_NOMEM
        && matches!(code.primary(), ResultCode::IOERR | ResultCode::CANTOPEN)
    {
        state.system_errno = last_error();
    }
}

fn error_finish(state: &mut ConnectionError, code: ResultCode, last_error: impl FnOnce() -> i32) {
    if let Some(message) = &mut state.message {
        *message = None;
    }
    system_error(state, code, last_error);
}

pub fn error(state: &mut ConnectionError, code: ResultCode, last_error: impl FnOnce() -> i32) {
    state.code = code;
    if code != ResultCode::OK || state.message.is_some() {
        error_finish(state, code, last_error);
    } else {
        state.byte_offset = ErrorOffset::Unknown;
    }
}

pub fn error_clear(state: &mut ConnectionError) {
    state.code = ResultCode::OK;
    state.byte_offset = ErrorOffset::Unknown;
    if let Some(message) = &mut state.message {
        *message = None;
    }
}

/// Capture the system error before formatting, which may itself perform host I/O.
pub fn error_with_msg(
    state: &mut ConnectionError,
    code: ResultCode,
    mut last_error: impl FnMut() -> i32,
    format: impl FnOnce(&mut ErrorOffset) -> DbResult<Option<Cow<'static, [u8]>>>,
) -> DbResult<()> {
    state.code = code;
    system_error(state, code, &mut last_error);
    match format(&mut state.byte_offset) {
        Ok(Some(message)) => state.message = Some(Some(message)),
        Ok(None) => error(state, code, last_error),
        Err(err) => {
            state.message = Some(None);
            return Err(err);
        }
    }
    Ok(())
}

fn set_parse_code(parse: &mut Parse<'_>, code: ResultCode) {
    parse.errors = parse.errors.wrapping_add(1);
    if let Some(error) = &mut parse.error {
        error.code = code;
    } else {
        parse.error = Some(DbError::new(code, ""));
    }
}

pub fn progress_check(
    parse: &mut Parse<'_>,
    interrupted: &InterruptFlag,
    progress: Option<(u32, &mut dyn FnMut() -> bool)>,
) -> DbResult<()> {
    if interrupted.load() {
        set_parse_code(parse, ResultCode::INTERRUPT);
    }
    let is_interrupted = |parse: &Parse<'_>| {
        parse
            .error
            .as_ref()
            .is_some_and(|err| err.code == ResultCode::INTERRUPT)
    };
    if let Some((threshold, callback)) = progress {
        if is_interrupted(parse) {
            parse.progress_steps = 0;
        } else {
            parse.progress_steps = parse.progress_steps.wrapping_add(1);
            if parse.progress_steps >= threshold {
                if callback() {
                    set_parse_code(parse, ResultCode::INTERRUPT);
                }
                parse.progress_steps = 0;
            }
        }
    }
    if is_interrupted(parse) {
        Err(DbError::new(ResultCode::INTERRUPT, "interrupted"))
    } else {
        Ok(())
    }
}

/// Format even suppressed errors: formatting can record an offset or encounter OOM.
pub fn error_msg(
    parse: &mut Parse<'_>,
    offset: &mut ErrorOffset,
    suppress: bool,
    malloc_failed: bool,
    format: impl FnOnce(&mut ErrorOffset) -> DbResult<Cow<'static, [u8]>>,
) -> DbResult<()> {
    *offset = ErrorOffset::Searching;
    let message = format(offset);
    if *offset == ErrorOffset::Searching {
        *offset = ErrorOffset::Unknown;
    }
    if suppress {
        if malloc_failed
            || message
                .as_ref()
                .is_err_and(|err| err.code == ResultCode::NOMEM)
        {
            set_parse_code(parse, ResultCode::NOMEM);
        }
        return message.map(|_| ());
    }
    parse.errors = parse.errors.wrapping_add(1);
    parse.tail.with = None;
    match message {
        Ok(message) => {
            parse.error = Some(DbError::from_bytes(ResultCode::ERROR, message));
            Ok(())
        }
        Err(err) => {
            parse.error = Some(DbError::new(ResultCode::ERROR, ""));
            Err(err)
        }
    }
}

pub fn error_to_parser(active: Option<&mut Parse<'_>>, code: ResultCode) -> ResultCode {
    if let Some(parse) = active {
        set_parse_code(parse, code);
    }
    code
}

fn dequote_bytes(text: &mut [u8]) -> DbResult<Option<usize>> {
    let Some(&open) = text.first().filter(|&&byte| is_quote(byte)) else {
        return Ok(None);
    };
    let quote = if open == b'[' { b']' } else { open };
    let mut read = 1;
    let mut end = None;
    while let Some(&byte) = text.get(read).filter(|&&byte| byte != 0) {
        if byte == quote {
            if text.get(read + 1) != Some(&quote) {
                end = Some(read);
                break;
            }
            read += 1;
        }
        read += 1;
    }
    let end = end.ok_or_else(|| DbError::new(ResultCode::ERROR, "unterminated quoted token"))?;
    let mut read = 1;
    let mut write = 0;
    while read < end {
        let byte = text[read];
        text[write] = byte;
        write += 1;
        read += if byte == quote { 2 } else { 1 };
    }
    text[write] = 0;
    Ok(Some(write))
}

pub fn dequote(text: &mut Vec<u8>) -> DbResult<()> {
    if let Some(len) = dequote_bytes(text)? {
        text.truncate(len);
    }
    Ok(())
}

pub fn dequote_expr(expr: &mut Expr) -> DbResult<()> {
    let ExprLiteral::Token(token) = &mut expr.literal else {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "expected quoted expression token",
        ));
    };
    let double = token.first() == Some(&b'"');
    if let Some(len) = dequote_bytes(token)? {
        let mut bytes = std::mem::take(token).into_vec();
        bytes.truncate(len);
        *token = bytes.into_boxed_slice();
        expr.flags.insert(ExprFlags::QUOTED);
        if double {
            expr.flags.insert(ExprFlags::DBL_QUOTED);
        }
    }
    Ok(())
}

/// Syntax supplies its token IDs and reports each invalid separator at the parser.
pub fn dequote_number(
    expr: &mut Expr,
    integer_token: u8,
    float_token: u8,
    mut unrecognized: impl FnMut(&[u8]),
) -> DbResult<()> {
    let ExprLiteral::Token(token) = &mut expr.literal else {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "expected quoted number token",
        ));
    };
    let mut text = std::mem::take(token).into_vec();
    let hex = text.starts_with(b"0x") || text.starts_with(b"0X");
    let digit = if hex { is_xdigit } else { is_digit };
    let mut floating = false;
    let mut write = 0;
    for read in 0..terminated(&text).len() {
        let byte = text[read];
        if byte == SQLITE_DIGIT_SEPARATOR {
            if read == 0
                || !digit(text[read - 1])
                || !digit(text.get(read + 1).copied().unwrap_or(0))
            {
                unrecognized(terminated(&text));
            }
        } else {
            text[write] = byte;
            write += 1;
            floating |= !hex && matches!(byte, b'e' | b'E' | b'.');
        }
    }
    text.truncate(write);
    expr.op = ExprOp::Token(if floating { float_token } else { integer_token });
    if !floating {
        if let Some(value) = get_int32(&text) {
            expr.literal = ExprLiteral::Integer(value as u32);
            expr.flags.insert(ExprFlags::INT_VALUE);
            return Ok(());
        }
    }
    *token = text.into_boxed_slice();
    Ok(())
}

pub fn dequote_token(token: &mut Token<'_>) {
    let len = token.bytes.len();
    if len >= 2
        && is_quote(token.bytes[0])
        && !token.bytes[1..len - 1].iter().copied().any(is_quote)
    {
        token.bytes = &token.bytes[1..len - 1];
        token.offset += 1;
    }
}

pub fn token_init(text: &[u8]) -> Token<'_> {
    Token {
        bytes: &text[..strlen30(Some(text))],
        offset: 0,
    }
}

pub fn str_i_cmp(lhs: &[u8], rhs: &[u8]) -> i32 {
    compare_bytes(lhs, rhs, usize::MAX)
}

fn compare_bytes(lhs: &[u8], rhs: &[u8], size: usize) -> i32 {
    for i in 0..size {
        let left = to_lower(lhs.get(i).copied().unwrap_or(0));
        let right = to_lower(rhs.get(i).copied().unwrap_or(0));
        if left == 0 || left != right {
            return i32::from(left) - i32::from(right);
        }
    }
    0
}

pub fn stricmp(lhs: Option<&[u8]>, rhs: Option<&[u8]>) -> i32 {
    strnicmp(lhs, rhs, usize::MAX)
}

pub fn strnicmp(lhs: Option<&[u8]>, rhs: Option<&[u8]>, size: usize) -> i32 {
    match (lhs, rhs) {
        (Some(lhs), Some(rhs)) => compare_bytes(lhs, rhs, size),
        (None, None) => 0,
        (None, _) => -1,
        (_, None) => 1,
    }
}

pub fn str_i_hash(text: Option<&[u8]>) -> u8 {
    terminated(text.unwrap_or_default())
        .iter()
        .fold(0u8, |hash, &byte| hash.wrapping_add(to_lower(byte)))
}

pub fn atoi64(text: &[u8], encoding: Encoding) -> IntegerParse {
    let (step, low) = match encoding {
        Encoding::Utf8 => (1, 0),
        Encoding::Utf16Le => (2, 0),
        Encoding::Utf16Be => (2, 1),
    };
    let mut non_numeric = false;
    let mut chars = text
        .chunks_exact(step)
        .map_while(|chunk| {
            if step == 2 && chunk[1 - low] != 0 {
                non_numeric = true;
                None
            } else {
                Some(chunk[low])
            }
        })
        .fuse()
        .peekable();
    while chars.next_if(|&byte| is_space(byte)).is_some() {}
    let negative = chars.next_if(|&byte| matches!(byte, b'-' | b'+')) == Some(b'-');
    let mut has_digits = false;
    while chars.next_if_eq(&b'0').is_some() {
        has_digits = true;
    }
    let mut value = 0u64;
    let mut digits = 0;
    while let Some(byte) = chars.next_if(|&byte| is_digit(byte)) {
        if digits == 19 {
            return IntegerParse::Overflow(if negative { i64::MIN } else { i64::MAX });
        }
        value = value * 10 + u64::from(byte - b'0');
        digits += 1;
    }
    let trailing = chars.any(|byte| !is_space(byte)) || non_numeric;
    let sign_limit = 1u64 << 63;
    if value > sign_limit {
        IntegerParse::Overflow(if negative { i64::MIN } else { i64::MAX })
    } else if value == sign_limit && !negative {
        IntegerParse::PositiveTwoTo63
    } else {
        let value = if negative {
            (value as i64).wrapping_neg()
        } else {
            value as i64
        };
        if !has_digits && digits == 0 {
            IntegerParse::NotInteger(0)
        } else if trailing {
            IntegerParse::TrailingText(value)
        } else {
            IntegerParse::Exact(value)
        }
    }
}

pub fn dec_or_hex_to_i64(text: &[u8]) -> IntegerParse {
    let text = terminated(text);
    if let Some(text) = text
        .strip_prefix(b"0x")
        .or_else(|| text.strip_prefix(b"0X"))
    {
        let text = without_leading_zeroes(text);
        let mut value = 0u64;
        let digits = text
            .iter()
            .map_while(|&byte| hex_to_int(byte))
            .fold(0, |digits, nibble| {
                value = (value << 4) | u64::from(nibble);
                digits + 1
            });
        if digits > 16 {
            IntegerParse::Overflow(value as i64)
        } else if digits != text.len() {
            IntegerParse::TrailingText(value as i64)
        } else {
            IntegerParse::Exact(value as i64)
        }
    } else {
        let span = text
            .iter()
            .take_while(|&&byte| matches!(byte, b'+' | b'-' | b' ' | b'\n' | b'\t' | b'0'..=b'9'))
            .count()
            & 0x3fff_ffff;
        atoi64(&text[..(span + 1).min(text.len())], Encoding::Utf8)
    }
}

fn without_leading_zeroes(text: &[u8]) -> &[u8] {
    let zeroes = text.iter().take_while(|&&byte| byte == b'0').count();
    &text[zeroes..]
}

pub fn get_int32(text: &[u8]) -> Option<i32> {
    let (negative, text) = if let Some(text) = text.strip_prefix(b"-") {
        (true, text)
    } else if let Some(text) = text.strip_prefix(b"+") {
        (false, text)
    } else if let Some(hex) = text
        .strip_prefix(b"0x")
        .or_else(|| text.strip_prefix(b"0X"))
        .filter(|hex| hex.first().is_some_and(|&byte| is_xdigit(byte)))
    {
        let mut value = 0i32;
        for nibble in without_leading_zeroes(hex)
            .iter()
            .map_while(|&byte| hex_to_int(byte))
        {
            value = value.checked_mul(16)?.checked_add(i32::from(nibble))?;
        }
        return Some(value);
    } else {
        (false, text)
    };
    if !text.first().is_some_and(|&byte| is_digit(byte)) {
        return None;
    }
    let mut value = 0i32;
    for &byte in without_leading_zeroes(text)
        .iter()
        .take_while(|&&byte| is_digit(byte))
    {
        let digit = i32::from(byte - b'0');
        value = value.checked_mul(10)?;
        value = if negative {
            value.checked_sub(digit)?
        } else {
            value.checked_add(digit)?
        };
    }
    Some(value)
}

pub fn atoi(text: &[u8]) -> i32 {
    get_int32(text).unwrap_or(0)
}

pub fn get_uint32(text: &[u8]) -> Option<u32> {
    let text = terminated(text);
    if text.is_empty() {
        return None;
    }
    text.iter().try_fold(0u32, |value, &byte| {
        if !is_digit(byte) {
            return None;
        }
        value.checked_mul(10)?.checked_add(u32::from(byte - b'0'))
    })
}

const fn digit_pairs() -> [u8; 200] {
    let mut pairs = [0; 200];
    let mut i = 0;
    while i < 100 {
        pairs[2 * i] = b'0' + (i / 10) as u8;
        pairs[2 * i + 1] = b'0' + (i % 10) as u8;
        i += 1;
    }
    pairs
}

const DIGIT_PAIRS: [u8; 200] = digit_pairs();

fn write_digits(mut value: u64, digits: &mut [u8; SQLITE_U64_DIGITS + 1]) -> usize {
    let mut start = SQLITE_U64_DIGITS;
    while value >= 10 {
        let pair = (value % 100) as usize * 2;
        digits[start - 2..start].copy_from_slice(&DIGIT_PAIRS[pair..pair + 2]);
        start -= 2;
        value /= 100;
    }
    if value != 0 || start == SQLITE_U64_DIGITS {
        start -= 1;
        digits[start] = b'0' + value as u8;
    }
    start
}

pub fn int64_to_text(value: i64, output: &mut [u8]) -> DbResult<usize> {
    let mut digits = [0; SQLITE_U64_DIGITS + 1];
    let mut start = write_digits(value.unsigned_abs(), &mut digits);
    if value < 0 {
        start -= 1;
        digits[start] = b'-';
    }
    let text = &digits[start..];
    output_for(output, text.len())?.copy_from_slice(text);
    Ok(text.len() - 1)
}

pub fn add_int64(value: &mut i64, rhs: i64) -> bool {
    checked_int64(value.checked_add(rhs), value)
}

pub fn sub_int64(value: &mut i64, rhs: i64) -> bool {
    checked_int64(value.checked_sub(rhs), value)
}

pub fn mul_int64(value: &mut i64, rhs: i64) -> bool {
    checked_int64(value.checked_mul(rhs), value)
}

fn checked_int64(result: Option<i64>, value: &mut i64) -> bool {
    if let Some(result) = result {
        *value = result;
        false
    } else {
        true
    }
}

pub const fn abs_int32(value: i32) -> i32 {
    value.saturating_abs()
}

pub fn log_est_add(lhs: LogEst, rhs: LogEst) -> LogEst {
    const CORRECTION: [i16; 32] = [
        10, 10, 9, 9, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2,
        2, 2,
    ];
    let correction = match lhs.abs_diff(rhs) {
        50.. => 0,
        32..=49 => 1,
        delta => CORRECTION[usize::from(delta)],
    };
    lhs.max(rhs).wrapping_add(correction)
}

pub fn log_est(value: u64) -> LogEst {
    const CORRECTION: [i16; 8] = [0, 2, 3, 5, 6, 7, 8, 9];
    if value < 2 {
        return 0;
    }
    let bits = value.ilog2() as i16;
    let normalized = if bits < 3 {
        value << (3 - bits)
    } else {
        value >> (bits - 3)
    };
    10 * bits + CORRECTION[(normalized & 7) as usize]
}

pub fn log_est_from_double(value: f64) -> LogEst {
    if value <= 1.0 {
        0
    } else if value <= 2_000_000_000.0 {
        log_est(value as u64)
    } else {
        ((value.to_bits() >> 52) as i16 - 1022) * 10
    }
}

pub fn log_est_to_int(value: LogEst) -> u64 {
    let mantissa = match (value % 10) as u64 {
        0 => 0,
        n @ 1..=4 => n - 1,
        n => n - 2,
    }
    .wrapping_add(8);
    match value / 10 {
        61.. => i64::MAX as u64,
        exponent @ 3..=60 => mantissa << (exponent - 3),
        exponent => mantissa.checked_shr((3 - exponent) as u32).unwrap_or(0),
    }
}

pub fn varint_len(value: u64) -> u8 {
    // The upstream length estimate counts seven bits per byte even at 2^63.
    ((64 - value.leading_zeros()).div_ceil(7) as u8).max(1)
}

pub fn put_varint(output: &mut [u8], mut value: u64) -> DbResult<u8> {
    let len = varint_len(value).min(9);
    let mut digits = output_for(output, usize::from(len))?;
    if len == 9 {
        digits[8] = value as u8;
        value >>= 8;
        digits = &mut digits[..8];
    } else {
        let (last, rest) = digits.split_last_mut().expect("nonempty varint");
        *last = (value & 0x7f) as u8;
        value >>= 7;
        digits = rest;
    }
    for byte in digits.iter_mut().rev() {
        *byte = (value & 0x7f) as u8 | 0x80;
        value >>= 7;
    }
    Ok(len)
}

pub fn get_varint(input: &[u8]) -> DbResult<(u64, u8)> {
    let mut value = 0;
    for (index, &byte) in input.iter().take(9).enumerate() {
        if index == 8 {
            return Ok(((value << 8) | u64::from(byte), 9));
        }
        value = (value << 7) | u64::from(byte & 0x7f);
        if byte < 0x80 {
            return Ok((value, index as u8 + 1));
        }
    }
    Err(DbError::new(ResultCode::CORRUPT, "truncated SQLite varint"))
}

pub fn get_varint32(input: &[u8]) -> DbResult<(u32, u8)> {
    get_varint(input).map(|(value, len)| (u32::try_from(value).unwrap_or(u32::MAX), len))
}

pub fn varint_value(input: &[u8]) -> DbResult<i64> {
    get_varint(input).map(|(value, _)| value as i64)
}

fn read_bytes<const N: usize>(input: &[u8]) -> DbResult<[u8; N]> {
    input
        .first_chunk()
        .copied()
        .ok_or_else(|| DbError::new(ResultCode::CORRUPT, "truncated big-endian integer"))
}

fn output_for(output: &mut [u8], len: usize) -> DbResult<&mut [u8]> {
    output
        .get_mut(..len)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "output buffer is too small"))
}

pub fn get_4byte(input: &[u8]) -> DbResult<u32> {
    read_bytes(input).map(u32::from_be_bytes)
}

pub fn get_8byte(input: &[u8]) -> DbResult<u64> {
    read_bytes(input).map(u64::from_be_bytes)
}

pub fn put_4byte(output: &mut [u8], value: u32) -> DbResult<()> {
    output_for(output, 4)?.copy_from_slice(&value.to_be_bytes());
    Ok(())
}

pub const fn bswap64(value: u64) -> u64 {
    value.swap_bytes()
}

#[derive(Debug, Default)]
pub struct SqliteByteCodec;

impl VarintCodec for SqliteByteCodec {
    fn read_varint32(&self, input: &[u8]) -> DbResult<(u32, u8)> {
        get_varint32(input)
    }
    fn write_varint(&self, output: &mut [u8], value: u64) -> DbResult<u8> {
        put_varint(output, value)
    }
}

impl ByteCodec for SqliteByteCodec {
    fn read_varint(&self, input: &[u8]) -> DbResult<(u64, u8)> {
        get_varint(input)
    }
    fn varint_value(&self, input: &[u8]) -> DbResult<i64> {
        varint_value(input)
    }
    fn varint_len(&self, value: u64) -> u8 {
        varint_len(value)
    }
    fn get_4byte(&self, input: &[u8]) -> DbResult<u32> {
        get_4byte(input)
    }
    fn get_8byte(&self, input: &[u8]) -> DbResult<u64> {
        get_8byte(input)
    }
    fn swap_64(&self, value: u64) -> u64 {
        bswap64(value)
    }
    fn put_4byte(&self, output: &mut [u8], value: u32) -> DbResult<()> {
        put_4byte(output, value)
    }
}

pub const fn hex_to_int(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'a'..=b'f' => Some(digit - b'a' + 10),
        b'A'..=b'F' => Some(digit - b'A' + 10),
        _ => None,
    }
}

/// An allocator-owned blob. The trailing NUL is not part of its byte-slice view.
#[derive(Debug)]
pub struct DecodedBlob {
    storage: Allocation,
    len: usize,
}

impl AsRef<[u8]> for DecodedBlob {
    fn as_ref(&self) -> &[u8] {
        &self.storage.as_ref()[..self.len]
    }
}

/// Decode the portion of a blob literal after the opening quote, including the final quote.
pub fn hex_to_blob(alloc: &mut DbAllocator<'_, '_, '_>, text: &[u8]) -> DbResult<DecodedBlob> {
    let invalid = || DbError::new(ResultCode::ERROR, "malformed blob literal");
    let (pairs, remainder) = text
        .strip_suffix(b"'")
        .ok_or_else(invalid)?
        .as_chunks::<2>();
    if !remainder.is_empty() {
        return Err(invalid());
    }
    let len = pairs.len();
    let mut storage = alloc.db_malloc_raw_nn(len + 1)?;
    let bytes = storage.as_mut();
    for (byte, pair) in bytes[..len].iter_mut().zip(pairs) {
        *byte = (hex_to_int(pair[0]).ok_or_else(invalid)? << 4)
            | hex_to_int(pair[1]).ok_or_else(invalid)?;
    }
    bytes[len] = 0;
    Ok(DecodedBlob { storage, len })
}

fn log_bad_connection(kind: &[u8]) {
    sqlite3_log(
        ResultCode::MISUSE,
        b"API call with %s database connection pointer",
        &[PrintfArg::Text(Some(kind))],
        &mut PrintfContext::default(),
    )
    .expect("fixed connection diagnostic fits in the log buffer");
}

pub fn safety_check_ok(state: Option<OpenState>) -> bool {
    match state {
        None => log_bad_connection(b"NULL"),
        Some(OpenState::Open) => return true,
        Some(state) if safety_check_sick_or_ok(state) => log_bad_connection(b"unopened"),
        Some(_) => {}
    }
    false
}

pub fn safety_check_sick_or_ok(state: OpenState) -> bool {
    if matches!(state, OpenState::Open | OpenState::Sick | OpenState::Busy) {
        true
    } else {
        log_bad_connection(b"invalid");
        false
    }
}

const VLIST_WORD: usize = size_of::<i32>();
const VLIST_HEADER: usize = 2 * VLIST_WORD;

#[derive(Debug, Default)]
pub struct VList {
    storage: Option<Allocation>,
    // The requested capacity, not the allocator's rounded block or slot size.
    capacity: usize,
    used: usize,
}

fn vlist_entry_size(name_len: usize) -> usize {
    // Two header words, plus the NUL-terminated name rounded up to whole words.
    (name_len / VLIST_WORD + 3) * VLIST_WORD
}

impl VList {
    fn entries(&self) -> impl Iterator<Item = (VariableNumber, &[u8])> {
        let mut entries = self.storage.as_ref().map_or(&[][..], |storage| {
            &storage.as_ref()[VLIST_HEADER..self.used]
        });
        std::iter::from_fn(move || {
            let (number, rest) = entries.split_first_chunk::<VLIST_WORD>()?;
            let (len, name) = rest.split_first_chunk::<VLIST_WORD>().expect("VList entry");
            let len = u32::from_ne_bytes(*len) as usize;
            entries = &entries[vlist_entry_size(len)..];
            Some((i32::from_ne_bytes(*number) as VariableNumber, &name[..len]))
        })
    }
}

pub fn vlist_add(
    alloc: &mut DbAllocator<'_, '_, '_>,
    names: &mut VList,
    name: &[u8],
    number: VariableNumber,
) -> DbResult<()> {
    let size = vlist_entry_size(name.len());
    let offset = names.used.max(VLIST_HEADER);
    let end = offset + size;
    if end > names.capacity {
        let base = if names.storage.is_none() {
            10 * VLIST_WORD
        } else {
            2 * names.capacity
        };
        let Some(capacity) = base.checked_add(size) else {
            alloc.oom_fault();
            return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
        };
        let storage = match names.storage.take() {
            None => alloc.db_malloc_raw_nn(capacity)?,
            Some(old) => match alloc.db_realloc(old, capacity) {
                Ok(storage) => storage,
                Err((error, old)) => {
                    names.storage = Some(old);
                    return Err(error);
                }
            },
        };
        names.storage = Some(storage);
        names.capacity = capacity;
    }
    let storage = names.storage.as_mut().expect("VList storage").as_mut();
    let (header, slot) = storage[offset..end].split_at_mut(VLIST_HEADER);
    header[..VLIST_WORD].copy_from_slice(&i32::from(number).to_ne_bytes());
    let len = u32::try_from(name.len()).expect("name fits the allocation");
    header[VLIST_WORD..].copy_from_slice(&len.to_ne_bytes());
    slot[..name.len()].copy_from_slice(name);
    slot[name.len()] = 0;
    names.used = end;
    Ok(())
}

pub fn vlist_num_to_name(names: &VList, number: VariableNumber) -> Option<&[u8]> {
    names
        .entries()
        .find_map(|(value, name)| (value == number).then(|| terminated(name)))
}

pub fn vlist_name_to_num(names: &VList, name: &[u8]) -> Option<VariableNumber> {
    names
        .entries()
        .find_map(|(key_number, key)| (key == name).then_some(key_number))
}

pub const SQLITE_USE_UINT128: bool = true;
const POWERSOF10_FIRST: i64 = -348;
const POWERSOF10_LAST: i64 = 347;

fn multiply128(a: u64, b: u64) -> (u64, u64) {
    let product = u128::from(a) * u128::from(b);
    ((product >> 64) as u64, product as u64)
}

fn multiply160(a: u64, low: u32, b: u64) -> (u64, u32) {
    let b = u128::from(b);
    let product = u128::from(a) * b + ((u128::from(low) * b) >> 32);
    ((product >> 64) as u64, (product >> 32) as u32)
}

fn pwr10to2(power: i32) -> i32 {
    (power * 108_853) >> 15
}

fn pwr2to10(power: i32) -> i32 {
    (power * 78_913) >> 18
}

const fn base_powers() -> [u64; 27] {
    let mut base = [0; 27];
    let mut power = 1u128;
    let mut i = 0;
    while i < base.len() {
        base[i] = ((power << power.leading_zeros()) >> 64) as u64;
        power *= 10;
        i += 1;
    }
    base
}

fn power_of_ten(power: i32) -> (u64, u32) {
    const BASE: [u64; 27] = base_powers();
    // Normalized 96-bit coefficients in steps of 27 powers, with 10^-1 at index 13.
    const SCALE: [(u64, u32); 26] = [
        (0x8049_a4ac_0c58_11ae, 0x205b_896d),
        (0xcf42_894a_5dce_35ea, 0x5206_4cad),
        (0xa76c_5823_38ed_2621, 0xaf2a_f2b8),
        (0x873e_4f75_e222_4e68, 0x5a77_44a7),
        (0xda7f_5bf5_9096_6848, 0xaf39_a475),
        (0xb080_392c_c434_9dec, 0xbd8d_794e),
        (0x8e93_8662_882a_f53e, 0x547e_b47b),
        (0xe658_29b3_046b_0afa, 0x0cb4_a5a3),
        (0xba12_1a46_50e4_ddeb, 0x92f3_4d62),
        (0x964e_858c_91ba_2655, 0x3a6a_07f9),
        (0xf2d5_6790_ab41_c2a2, 0xfae2_7299),
        (0xc428_d05a_a475_1e4c, 0xaa97_e14c),
        (0x9e74_d1b7_91e0_7e48, 0x775e_a265),
        (0xcccc_cccc_cccc_cccc, 0xcccc_cccc),
        (0xcecb_8f27_f420_0f3a, 0x0000_0000),
        (0xa70c_3c40_a64e_6c51, 0x9990_90b6),
        (0x86f0_ac99_b4e8_dafd, 0x69a0_28bb),
        (0xda01_ee64_1a70_8de9, 0xe80e_6f48),
        (0xb01a_e745_b101_e9e4, 0x5ec0_5dd0),
        (0x8e41_ade9_fbeb_c27d, 0x1458_8f14),
        (0xe5d3_ef28_2a24_2e81, 0x8f16_68c9),
        (0xb9a7_4a06_37ce_2ee1, 0x6d95_3e2c),
        (0x95f8_3d0a_1fb6_9cd9, 0x4abd_af10),
        (0xf24a_01a7_3cf2_dccf, 0xbc63_3b39),
        (0xc3b8_3581_09e8_4f07, 0x0a86_2f81),
        (0x9e19_db92_b4e3_1ba9, 0x6c07_a2c2),
    ];
    debug_assert!((POWERSOF10_FIRST..=POWERSOF10_LAST).contains(&i64::from(power)));
    if power == -1 {
        return SCALE[13];
    }
    if (0..27).contains(&power) {
        return (BASE[power as usize], 0);
    }
    let (hi, lo) = SCALE[(power.div_euclid(27) + 13) as usize];
    let remainder = power.rem_euclid(27) as usize;
    if remainder == 0 {
        return (hi, lo);
    }
    let (hi, lo) = multiply160(hi, lo, BASE[remainder]);
    if hi >> 63 == 0 {
        ((hi << 1) | u64::from(lo >> 31), (lo << 1) | 1)
    } else {
        (hi, lo)
    }
}

fn fp2_convert10(mantissa: u64, exponent: i32, digits: i32) -> (u64, i32) {
    debug_assert!((1..=18).contains(&digits));
    let power = digits - 1 - pwr2to10(exponent + 63);
    let (hi, _) = multiply128(mantissa, power_of_ten(power).0);
    let shift = -(exponent + pwr10to2(power) + 1);
    let decimal = if digits == 18 {
        let hi = hi >> (shift - 1);
        (hi + ((hi << 1) & 2)) >> 1
    } else {
        hi >> shift
    };
    (decimal, -power)
}

fn fp10_convert2(decimal: u64, power: i64) -> f64 {
    debug_assert_ne!(decimal, 0);
    if power < POWERSOF10_FIRST {
        return 0.0;
    }
    if power > POWERSOF10_LAST {
        return f64::INFINITY;
    }
    let power = power as i32;
    let leading = decimal.leading_zeros();
    let binary_power = pwr10to2(power);
    let mut exponent = 53 - (64 - leading as i32) - binary_power;
    if exponent >= 1130 {
        return 0.0;
    }
    exponent = exponent.min(1074);
    let shift = -(exponent - leading as i32 + binary_power + 3);
    let (mut high_power, mut low_power) = power_of_ten(power);
    if low_power != 0 {
        high_power += 1;
        low_power = !low_power;
    }
    let normalized = decimal << leading;
    let (mut high, low) = multiply128(normalized, high_power);
    let mut sticky = true;
    if high & ((1 << shift) - 1) == 0 {
        let middle = (low >> 32) as u32;
        let (correction, _) = multiply128(normalized, u64::from(low_power) << 32);
        let correction = (correction >> 32) as u32;
        sticky = middle.wrapping_sub(correction) > 1;
        high -= u64::from(middle < correction);
    }
    let mut unrounded = (high >> shift) | u64::from(sticky);
    if unrounded >= (1 << 55) - 2 {
        unrounded = (unrounded >> 1) | (unrounded & 1);
        exponent -= 1;
    }
    let mut bits = (unrounded + 1 + ((unrounded >> 2) & 1)) >> 2;
    if exponent <= -972 {
        return f64::INFINITY;
    }
    if bits & (1 << 52) != 0 {
        bits = (bits & !(1 << 52)) | (((1075 - exponent) as u64) << 52);
    }
    f64::from_bits(bits)
}

/// Parse the SQLite floating-point prefix and return its value and parse flags.
pub fn atof(input: &[u8]) -> (f64, i32) {
    const MANTISSA_LIMIT: u64 = (u64::MAX - 9) / 10;
    let input = terminated(input);
    let mut pos = input.iter().take_while(|&&byte| is_space(byte)).count();
    let negative = input.get(pos) == Some(&b'-');
    if matches!(input.get(pos), Some(b'-' | b'+')) {
        pos += 1;
    }
    let mut mantissa = 0u64;
    let mut power = 0i64;
    let mut flags = 0;
    while let Some(&byte) = input.get(pos).filter(|&&byte| is_digit(byte)) {
        mantissa = mantissa * 10 + u64::from(byte - b'0');
        pos += 1;
        flags = 1;
        if mantissa >= MANTISSA_LIMIT {
            flags = 9;
            while input.get(pos).is_some_and(|&byte| is_digit(byte)) {
                pos += 1;
                power += 1;
            }
            break;
        }
    }
    if input.get(pos) == Some(&b'.') {
        pos += 1;
        if flags == 0 && !input.get(pos).is_some_and(|&byte| is_digit(byte)) {
            return (0.0, 0);
        }
        flags |= 3;
        while let Some(&byte) = input.get(pos).filter(|&&byte| is_digit(byte)) {
            if mantissa < MANTISSA_LIMIT {
                mantissa = mantissa * 10 + u64::from(byte - b'0');
                power -= 1;
            } else {
                flags = 11;
            }
            pos += 1;
        }
    } else if flags == 0 {
        return if str_i_cmp(&input[pos..], b"Inf") == 0 {
            (
                if negative {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                },
                0x13,
            )
        } else {
            (0.0, 0)
        };
    }
    if matches!(input.get(pos), Some(b'e' | b'E')) {
        let mut next = pos + 1;
        let negative_exp = input.get(next) == Some(&b'-');
        if matches!(input.get(next), Some(b'-' | b'+')) {
            next += 1;
        }
        if input.get(next).is_some_and(|&byte| is_digit(byte)) {
            let mut exponent = 0u64;
            while let Some(&byte) = input.get(next).filter(|&&byte| is_digit(byte)) {
                exponent = exponent
                    .wrapping_mul(10)
                    .wrapping_add(u64::from(byte - b'0') + (exponent & (0xff << 32)));
                next += 1;
            }
            flags |= 2;
            let exponent = (exponent & ((1 << 48) - 1)) as i64;
            power += if negative_exp { -exponent } else { exponent };
            pos = next;
        }
    }
    let result = if mantissa == 0 {
        flags |= 4;
        0.0
    } else {
        fp10_convert2(mantissa, power)
    };
    if !input[pos..].iter().copied().all(is_space) {
        flags |= !0xf;
    }
    (if negative { -result } else { result }, flags)
}

fn decimal_digits(value: &[u8]) -> u64 {
    value
        .iter()
        .fold(0, |number, &digit| number * 10 + u64::from(digit - b'0'))
}

pub fn fp_decode(value: f64, mut round: i32, max_digits: i32) -> FpDecode {
    assert!(max_digits > 0 && round >= -SQLITE_FP_PRECISION_LIMIT);
    let negative = value < 0.0;
    let value = if negative { -value } else { value };
    let mut decoded = FpDecode {
        decimal_point: 0,
        negative,
        special: FpSpecial::Finite,
        buffer: [0; SQLITE_U64_DIGITS + 1],
        significant_digits: 0..0,
    };
    if value == 0.0 {
        decoded.decimal_point = 1;
        decoded.buffer[0] = b'0';
        decoded.significant_digits = 0..1;
        return decoded;
    }
    if is_overflow(value) {
        decoded.special = if is_nan(value) {
            FpSpecial::NaN
        } else {
            FpSpecial::Infinite
        };
        return decoded;
    }

    let bits = value.to_bits();
    let mut exponent = (bits >> 52) as i32;
    let mut mantissa = bits & ((1 << 52) - 1);
    if exponent == 0 {
        let leading = mantissa.leading_zeros();
        mantissa <<= leading;
        exponent = -1074 - leading as i32;
    } else {
        mantissa = (mantissa << 11) | (1 << 63);
        exponent -= 1086;
    }
    let digits = if round <= 0 || round >= 16 {
        18
    } else {
        round + 3
    };
    let (decimal, power) = fp2_convert10(mantissa, exponent, digits);
    let buf = &mut decoded.buffer;
    let mut start = write_digits(decimal, buf);
    let mut n = SQLITE_U64_DIGITS - start;
    decoded.decimal_point = n as i32 + power;
    if round <= 0 {
        round = decoded.decimal_point - round;
        if round == 0 && buf[start] >= b'5' {
            round = 1;
            start -= 1;
            buf[start] = b'0';
            n += 1;
            decoded.decimal_point += 1;
        }
    }
    if round > 0 && (round < n as i32 || n as i32 > max_digits) {
        round = round.min(max_digits);
        if round == 17 {
            // Match the printf round-trip shortening for runs of nines or zeroes.
            let digits = &buf[start..start + n];
            if digits[15] == b'9' && digits[14] == b'9' {
                let end = digits[..14]
                    .iter()
                    .rposition(|&byte| byte != b'9')
                    .map_or(0, |i| i + 1);
                let decimal = decimal_digits(&digits[..end]) + 1;
                if value == fp10_convert2(decimal, i64::from(power) + (n - end) as i64) {
                    round = end as i32 + 1;
                }
            } else if decoded.decimal_point >= n as i32 || &digits[13..16] == b"000" {
                let prefix = &digits[..13];
                let end = prefix
                    .iter()
                    .rposition(|&byte| byte != b'0')
                    .expect("nonzero mantissa")
                    + 1;
                if value
                    == fp10_convert2(
                        decimal_digits(&prefix[..end]),
                        i64::from(power) + (n - end) as i64,
                    )
                {
                    round = end as i32 + 1;
                }
            }
        }
        n = round as usize;
        if buf.get(start + n).is_some_and(|&byte| byte >= b'5') {
            let mut i = start + n;
            loop {
                i -= 1;
                if buf[i] < b'9' {
                    buf[i] += 1;
                    break;
                }
                buf[i] = b'0';
                if i == start {
                    start -= 1;
                    buf[start] = b'1';
                    n += 1;
                    decoded.decimal_point += 1;
                    break;
                }
            }
        }
    }
    while buf[start + n - 1] == b'0' {
        n -= 1;
    }
    decoded.significant_digits = start..start + n;
    decoded
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::malloc::{DbMemory, Heap, GLOBAL_HEAP_TEST};
    use crate::sqliteint::ExprOrigin;
    use crate::status::SQLITE_STATUS_MEMORY_USED;
    use std::cell::Cell;
    use std::sync::{Arc, Mutex};
    use std::thread;

    #[test]
    fn identifier_comparison_folds_only_ascii_and_stops_at_nul() {
        assert_eq!(str_i_cmp(b"CAf\xc9\0x", b"caf\xc9"), 0);
        assert_eq!(str_i_cmp(b"\xc9", b"\xe9"), -32);
        assert_eq!(strnicmp(Some(b"Abc"), Some(b"aBd"), 2), 0);
        assert_eq!(strnicmp(None, Some(b""), 0), -1);
        assert_eq!(str_i_hash(Some(b"A\xb0")), str_i_hash(Some(b"a\xb0\0skip")));
    }

    #[test]
    fn dequote_updates_spans_and_recovers_invalid_numeric_separators() {
        let mut quoted = b"[a]]b]".to_vec();
        dequote(&mut quoted).unwrap();
        assert_eq!(quoted, b"a]b");
        let mut simple = Token {
            bytes: b"\"abc\"",
            offset: 10,
        };
        dequote_token(&mut simple);
        assert_eq!(
            simple,
            Token {
                bytes: b"abc",
                offset: 11
            }
        );
        let mut escaped = token_init(b"\"a\"\"b\"\0suffix");
        dequote_token(&mut escaped);
        assert_eq!(escaped.bytes, b"\"a\"\"b\"");
        let mut expr = Expr::new(ExprOp::Token(3), ExprOrigin::Offset(0));
        expr.literal = ExprLiteral::Token(Box::from(escaped.bytes));
        dequote_expr(&mut expr).unwrap();
        assert!(expr
            .flags
            .contains(ExprFlags::QUOTED.union(ExprFlags::DBL_QUOTED)));
        assert!(matches!(&expr.literal, ExprLiteral::Token(bytes) if bytes.as_ref() == b"a\"b"));

        expr.literal = ExprLiteral::Token(Box::from(&b"0x7f_ff_ff_ff"[..]));
        dequote_number(&mut expr, 1, 2, |_| panic!("valid numeric separators")).unwrap();
        assert_eq!(expr.op, ExprOp::Token(1));
        assert!(matches!(expr.literal, ExprLiteral::Integer(2_147_483_647)));

        let mut expr = Expr::new(ExprOp::Token(3), ExprOrigin::Offset(0));
        expr.literal = ExprLiteral::Token(Box::from(&b"1_e+_2"[..]));
        let mut invalid = Vec::new();
        dequote_number(&mut expr, 1, 2, |token| invalid.push(token.to_vec())).unwrap();
        assert_eq!(invalid, [b"1_e+_2".to_vec(), b"1e++_2".to_vec()]);
        assert_eq!(expr.op, ExprOp::Token(2));
        assert!(matches!(&expr.literal, ExprLiteral::Token(bytes) if bytes.as_ref() == b"1e+2"));
    }

    #[test]
    fn integer_parsing_distinguishes_overflow_prefixes_and_encodings() {
        use IntegerParse::*;
        assert_eq!(
            atoi64(b"-9223372036854775808 ", Encoding::Utf8),
            Exact(i64::MIN)
        );
        assert_eq!(
            atoi64(b"9223372036854775808?", Encoding::Utf8),
            PositiveTwoTo63
        );
        assert_eq!(
            atoi64(b"-9223372036854775809", Encoding::Utf8),
            Overflow(i64::MIN)
        );
        assert_eq!(atoi64(b"00012\0", Encoding::Utf8), TrailingText(12));
        assert_eq!(atoi64(b"+ \t", Encoding::Utf8), NotInteger(0));
        assert_eq!(atoi64(b"1\0 \0x\x01", Encoding::Utf16Le), TrailingText(1));
        assert_eq!(atoi64(b"\x001\x002\xff", Encoding::Utf16Be), Exact(12));
        assert_eq!(dec_or_hex_to_i64(b"0x0ffffffffffffffff"), Exact(-1));
        assert_eq!(dec_or_hex_to_i64(b"0x10000000000000007"), Overflow(7));
        assert_eq!(dec_or_hex_to_i64(b"1\rtext"), Exact(1));
        assert_eq!(get_int32(b"-2147483648?"), Some(i32::MIN));
        assert_eq!(get_int32(b"0x80000000"), None);
        assert_eq!(get_int32(b"-0x1"), Some(0));
        assert_eq!(get_uint32(b"4294967295"), Some(u32::MAX));
        assert_eq!(get_uint32(b"4294967296"), None);
    }

    #[test]
    fn arithmetic_preserves_the_operand_on_overflow_and_formats_minimum() {
        let mut value = i64::MAX;
        assert!(add_int64(&mut value, 1));
        assert!(sub_int64(&mut value, i64::MIN));
        assert!(mul_int64(&mut value, -2));
        assert_eq!(value, i64::MAX);
        assert!(!sub_int64(&mut value, i64::MAX));
        assert_eq!(value, 0);
        assert_eq!(abs_int32(i32::MIN), i32::MAX);
        let mut text = [0; 21];
        assert_eq!(int64_to_text(i64::MIN, &mut text), Ok(20));
        assert_eq!(&text, b"-9223372036854775808\0");
    }

    #[test]
    fn float_parser_preserves_rounding_flags_and_ieee_boundaries() {
        assert_eq!(atof(b"1.2e+oops"), (1.2, -13));
        assert_eq!(atof(b"1e"), (1.0, -15));
        assert_eq!(atof(b"-.0e+20").0.to_bits(), (-0.0f64).to_bits());
        assert_eq!(atof(b"-.0e+20").1, 7);
        assert_eq!(atof(b" \t-InF"), (f64::NEG_INFINITY, 19));
        assert_eq!(atof(b"Inf "), (0.0, 0));
        assert_eq!(
            atof(b"3500000000000000.2500001"),
            (3_500_000_000_000_000.0, 11)
        );
        assert_eq!(atof(b"2.2250738585072014e-308").0, f64::MIN_POSITIVE);
        assert_eq!(atof(b"4.9406564584124654e-324").0.to_bits(), 1);
        assert_eq!(atof(b"2.4703282292062327e-324"), (0.0, 3));
        assert_eq!(atof(b"1.7976931348623157e308").0, f64::MAX);
        assert_eq!(atof(b"1.7976931348623159e308").0, f64::INFINITY);
    }

    #[test]
    fn float_decoder_shortens_round_trips_and_propagates_decimal_carry() {
        let round_trip = fp_decode(49.47, 17, 17);
        assert_eq!(
            (round_trip.digits(), round_trip.decimal_point),
            (&b"4947"[..], 2)
        );
        let carry = fp_decode(999.5, 0, 16);
        assert_eq!((carry.digits(), carry.decimal_point), (&b"1"[..], 4));
        let fixed = fp_decode(0.009, -2, 16);
        assert_eq!((fixed.digits(), fixed.decimal_point), (&b"1"[..], -1));
        let subnormal = fp_decode(f64::from_bits(1), 1, 16);
        assert_eq!(
            (subnormal.digits(), subnormal.decimal_point),
            (&b"5"[..], -323)
        );
        let special = fp_decode(f64::NEG_INFINITY, 17, 17);
        assert!(special.negative && matches!(special.special, FpSpecial::Infinite));
        assert!(!fp_decode(-0.0, 17, 17).negative);

        let mut output = [0; 32];
        let size = crate::printf::sqlite3_snprintf(
            &mut output,
            b"%!.17g",
            &[PrintfArg::Real(49.47)],
            &mut PrintfContext {
                decode_float: Some(&fp_decode),
                ..PrintfContext::default()
            },
        )
        .unwrap();
        assert_eq!(&output[..size], b"49.47");
    }

    #[test]
    fn sqlite_varint_and_big_endian_formats_reject_short_buffers() {
        let mut output = [0; 9];
        for (value, bytes) in [
            (0x7f, &b"\x7f"[..]),
            (0x80, b"\x81\x00"),
            (1 << 56, b"\x80\xc0\x80\x80\x80\x80\x80\x80\x00"),
            (u64::MAX, b"\xff\xff\xff\xff\xff\xff\xff\xff\xff"),
        ] {
            assert_eq!(put_varint(&mut output, value), Ok(bytes.len() as u8));
            assert_eq!(&output[..bytes.len()], bytes);
            assert_eq!(get_varint(bytes), Ok((value, bytes.len() as u8)));
        }
        assert_eq!(varint_len(u64::MAX), 10);
        assert_eq!(varint_value(&output), Ok(-1));
        assert_eq!(get_varint32(&output), Ok((u32::MAX, 9)));
        assert_eq!(
            get_varint(&output[..8]).unwrap_err().code,
            ResultCode::CORRUPT
        );
        assert_eq!(
            put_varint(&mut output[..8], u64::MAX).unwrap_err().code,
            ResultCode::TOOBIG
        );
        put_4byte(&mut output[1..], 0x789a_bcde).unwrap();
        assert_eq!(&output[1..5], b"\x78\x9a\xbc\xde");
        assert_eq!(get_4byte(&output[1..]), Ok(0x789a_bcde));
        assert_eq!(
            get_8byte(&output[..7]).unwrap_err().code,
            ResultCode::CORRUPT
        );
    }

    #[test]
    fn log_est_uses_sqlites_piecewise_approximation() {
        assert_eq!(log_est(0), 0);
        assert_eq!(log_est(3), 16);
        assert_eq!(log_est(1024), 100);
        assert_eq!(log_est_add(100, 69), 102);
        assert_eq!(log_est_add(100, 68), 101);
        assert_eq!(log_est_add(50, 100), 100);
        assert_eq!(log_est_from_double(2_147_483_648.0), 320);
        assert_eq!(log_est_to_int(46), 24);
        assert_eq!(log_est_to_int(610), i64::MAX as u64);
    }

    #[test]
    fn progress_cancellation_and_suppressed_diagnostics_preserve_parse_state() {
        let mut parse = Parse::default();
        let interrupted = InterruptFlag::default();
        {
            let mut cancel = || true;
            progress_check(&mut parse, &interrupted, Some((2, &mut cancel))).unwrap();
            assert_eq!(parse.progress_steps, 1);
            assert_eq!(
                progress_check(&mut parse, &interrupted, Some((2, &mut cancel)))
                    .unwrap_err()
                    .code,
                ResultCode::INTERRUPT
            );
        }
        assert_eq!((parse.errors, parse.progress_steps), (1, 0));
        interrupted.store(true);
        let mut unexpected = || panic!("interrupted parse must not invoke progress callback");
        assert!(progress_check(&mut parse, &interrupted, Some((1, &mut unexpected))).is_err());

        let mut offset = ErrorOffset::Unknown;
        let suppressed = error_msg(&mut parse, &mut offset, true, false, |offset| {
            *offset = ErrorOffset::Located(17);
            Ok(Cow::Borrowed(b"suppressed"))
        });
        assert_eq!(suppressed, Ok(()));
        assert_eq!(offset, ErrorOffset::Located(17));
        assert_eq!(parse.errors, 2);
        assert_eq!(parse.error.as_ref().unwrap().code, ResultCode::INTERRUPT);
        let err = error_msg(&mut parse, &mut offset, true, false, |_| {
            Err(DbError::new(ResultCode::NOMEM, "fault"))
        })
        .unwrap_err();
        assert_eq!((parse.errors, offset), (3, ErrorOffset::Unknown));
        assert_eq!(parse.error.unwrap().code, err.code);
    }

    #[test]
    fn connection_error_clear_and_errno_depend_on_state_and_extended_code() {
        let mut state = ConnectionError {
            byte_offset: ErrorOffset::Located(4),
            ..ConnectionError::default()
        };
        error(&mut state, ResultCode::OK, || panic!());
        assert_eq!(state.byte_offset, ErrorOffset::Unknown);
        let calls = Cell::new(0);
        error_with_msg(
            &mut state,
            ResultCode(266),
            || {
                calls.set(calls.get() + 1);
                calls.get()
            },
            |_| {
                assert_eq!(calls.get(), 1);
                Ok(None)
            },
        )
        .unwrap();
        assert_eq!((state.code, state.system_errno), (ResultCode(266), 2));
        error_with_msg(
            &mut state,
            ResultCode::IOERR_NOMEM,
            || panic!(),
            |offset| {
                *offset = ErrorOffset::Located(8);
                Ok(Some(Cow::Borrowed(b"fault")))
            },
        )
        .unwrap();
        assert_eq!(state.message(), Some(&b"fault"[..]));
        error(&mut state, ResultCode::OK, || panic!());
        assert_eq!(state.message(), None);
        assert_eq!(state.byte_offset, ErrorOffset::Located(8));
        error_clear(&mut state);
        assert_eq!(state.byte_offset, ErrorOffset::Unknown);
        assert_eq!(state.system_errno, 2);
    }

    #[test]
    fn connection_safety_distinguishes_unopened_and_invalid_handles() {
        let _heap = GLOBAL_HEAP_TEST.lock().unwrap();
        let owner = thread::current().id();
        let messages = Arc::new(Mutex::new(Vec::new()));
        let log: crate::sqliteint::LogSink = Arc::new({
            let messages = messages.clone();
            move |code, message| {
                if thread::current().id() == owner {
                    messages.lock().unwrap().push((code, message.to_vec()));
                }
            }
        });
        let old = SQLITE3_CONFIG.write().unwrap().log.replace(log);
        let allowed = [
            safety_check_ok(Some(OpenState::Open)),
            safety_check_sick_or_ok(OpenState::Sick),
            safety_check_ok(Some(OpenState::Busy)),
            safety_check_ok(Some(OpenState::Zombie)),
            safety_check_ok(None),
        ];
        SQLITE3_CONFIG.write().unwrap().log = old;
        assert_eq!(allowed, [true, true, false, false, false]);
        assert_eq!(
            *messages.lock().unwrap(),
            [
                (
                    ResultCode::MISUSE,
                    b"API call with unopened database connection pointer".to_vec()
                ),
                (
                    ResultCode::MISUSE,
                    b"API call with invalid database connection pointer".to_vec()
                ),
                (
                    ResultCode::MISUSE,
                    b"API call with NULL database connection pointer".to_vec()
                ),
            ]
        );
    }

    #[test]
    fn variable_names_are_exact_and_first_name_wins_for_a_number() {
        let mut db = DbMemory::new(Heap::new(true), Arc::default());
        let mut names = VList::default();
        vlist_add(&mut db.allocator(), &mut names, b":One", 1).unwrap();
        vlist_add(&mut db.allocator(), &mut names, b"?1", 1).unwrap();
        assert_eq!(vlist_num_to_name(&names, 1), Some(&b":One"[..]));
        assert_eq!(vlist_name_to_num(&names, b":one"), None);
        assert_eq!(vlist_name_to_num(&names, b"?1"), Some(1));
    }

    #[test]
    fn variable_names_preserve_existing_entries_when_growth_is_denied() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        let mut names = VList::default();
        heap.hard_heap_limit(1);
        assert_eq!(
            vlist_add(&mut db.allocator(), &mut names, b":a", 1)
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
        assert!(db.malloc_failed());
        assert_eq!(vlist_name_to_num(&names, b":a"), None);

        heap.hard_heap_limit(0);
        db.allocator().oom_clear();
        vlist_add(&mut db.allocator(), &mut names, b":a", 1).unwrap();
        let used = || heap.status().value(SQLITE_STATUS_MEMORY_USED);
        let initial = used();
        heap.hard_heap_limit(initial);
        vlist_add(&mut db.allocator(), &mut names, b":b", 2).unwrap();
        vlist_add(&mut db.allocator(), &mut names, b":c", 3).unwrap();
        assert_eq!(
            vlist_add(&mut db.allocator(), &mut names, b":d", 4)
                .unwrap_err()
                .code,
            ResultCode::NOMEM
        );
        assert!(db.malloc_failed());
        assert_eq!(used(), initial);
        assert_eq!(vlist_name_to_num(&names, b":a"), Some(1));
        assert_eq!(vlist_num_to_name(&names, 2), Some(&b":b"[..]));
        assert_eq!(vlist_name_to_num(&names, b":c"), Some(3));
        assert_eq!(vlist_name_to_num(&names, b":d"), None);

        heap.hard_heap_limit(0);
        db.allocator().oom_clear();
        vlist_add(&mut db.allocator(), &mut names, b":d", 4).unwrap();
        assert_eq!(vlist_num_to_name(&names, 1), Some(&b":a"[..]));
        assert_eq!(vlist_name_to_num(&names, b":d"), Some(4));
        drop(names);
        assert_eq!(used(), 0);
    }

    #[test]
    fn blob_literals_keep_their_connection_allocation_alive() {
        let mut db = DbMemory::new(Heap::new(true), Arc::default());
        db.configure_lookaside(16, 1).unwrap();
        let blob = hex_to_blob(&mut db.allocator(), b"00DeFf'").unwrap();
        assert_eq!(blob.as_ref(), [0x00, 0xde, 0xff]);
        assert_eq!(&blob.storage.as_ref()[..4], [0x00, 0xde, 0xff, 0x00]);
        assert_eq!(db.lookaside_status(false).0, 1);
        drop(blob);
        assert_eq!(db.lookaside_status(false).0, 0);
        assert!(hex_to_blob(&mut db.allocator(), b"'")
            .unwrap()
            .as_ref()
            .is_empty());
        assert!(hex_to_blob(&mut db.allocator(), b"ab0'").is_err());
        assert!(hex_to_blob(&mut db.allocator(), b"zz'").is_err());
    }

    #[test]
    fn blob_literal_allocation_failure_sets_sticky_oom() {
        let heap = Heap::new(true);
        let mut db = DbMemory::new(heap.clone(), Arc::default());
        db.configure_lookaside(0, 0).unwrap();
        heap.hard_heap_limit(1);
        assert_eq!(
            hex_to_blob(&mut db.allocator(), b"1234'").unwrap_err().code,
            ResultCode::NOMEM
        );
        assert!(db.malloc_failed());
        heap.hard_heap_limit(0);
        assert_eq!(
            hex_to_blob(&mut db.allocator(), b"1234'").unwrap_err().code,
            ResultCode::NOMEM
        );
    }
}
