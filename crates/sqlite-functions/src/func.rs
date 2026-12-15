//! Scalar, aggregate, and window functions from SQLite's built-in registry.

#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::VecDeque;
use std::sync::Arc;

use core::ctime::compile_options;
use core::malloc::global_heap;
use core::printf::{
    sqlite3_log, sqlite3_mprintf, sqlite3_str_accum_enlarge_if_needed, sqlite3_str_append,
    sqlite3_str_appendf, AccumulatorAllocator, PrintfArg,
};
use core::sqliteint::{
    skip_utf8, BuiltinFunction, DbError, DbResult, Encoding, FuncDef, FuncDefHash, FunctionContext,
    FunctionEncoding, FunctionFinal, FunctionImplementation, FunctionRegistry, FunctionResolution,
    FunctionStep, FunctionValue, InlineFunction, IntegerParse, ResolvedCollation, ResultCode,
    StrAccum, Value, WindowCallbacks, SQLITE_FUNC_ANYORDER, SQLITE_FUNC_BYTELEN, SQLITE_FUNC_CASE,
    SQLITE_FUNC_COUNT, SQLITE_FUNC_LENGTH, SQLITE_FUNC_LIKE, SQLITE_FUNC_MINMAX,
    SQLITE_FUNC_TYPEOF, SQLITE_FUNC_UNLIKELY, SQLITE_FUNC_UNSAFE, SQLITE_SELFORDER1,
    SQLITE_SUBTYPE,
};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use core::utf::{append_one_utf8_character, utf8_char_len, utf8_read};
use core::util::{atof, atoi64, is_overflow};
use core::vdbemem::{real_same_as_int, Mem, ValueSettings};

use crate::date::sqlite3_register_date_time_functions;
use crate::json::part_02::{sqlite3_register_json_functions, JsonCodec};

pub const SQLITE_VERSION: &str = core::sqlite_cfg::PACKAGE_VERSION;
pub const SQLITE_SOURCE_ID: &str =
    "2026-12-05 01:22:47 504dde79e1d56638d99b3970a0f91ce224ab8d1968f70729b62730e9bc273a1b";

type Args<'a> = [FunctionValue<'a>];
type Context<'a> = dyn FunctionContext + 'a;
type ScalarFn = fn(&mut Context<'_>, &Args<'_>) -> DbResult<()>;
type FinalFn = fn(&mut Context<'_>) -> DbResult<()>;

fn sql_error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn too_big() -> DbError {
    DbError::new(ResultCode::TOOBIG, "string or blob too big")
}

fn report(ctx: &mut Context<'_>, result: DbResult<()>) {
    if let Err(error) = result {
        if error.code.primary() == ResultCode::NOMEM {
            ctx.set_error_nomem();
        } else {
            ctx.set_error(error);
        }
    }
}

fn text_result(ctx: &mut Context<'_>, bytes: Vec<u8>) {
    ctx.set_result(Value::Text {
        bytes,
        encoding: Encoding::Utf8,
    });
}

fn text_slice(ctx: &mut Context<'_>, bytes: &[u8]) {
    ctx.set_result_transient(bytes, Some(Encoding::Utf8));
}

fn integer_result(ctx: &mut Context<'_>, value: i64) {
    ctx.set_result(Value::Integer(value));
}

fn real_result(ctx: &mut Context<'_>, value: f64) {
    ctx.set_result(if value.is_nan() {
        Value::Null
    } else {
        Value::Real(value)
    });
}

fn c_bytes(bytes: &[u8]) -> &[u8] {
    bytes.split(|&byte| byte == 0).next().unwrap_or_default()
}

fn allocate(size: usize) -> DbResult<Vec<u8>> {
    if size > SQLITE_MAX_ALLOCATION_SIZE {
        return Err(DbError::new(
            ResultCode::NOMEM,
            "allocation exceeds SQLite's allocation limit",
        ));
    }
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(size)?;
    Ok(bytes)
}

fn check_length(limit: usize, size: usize) -> DbResult<()> {
    if size > limit {
        Err(too_big())
    } else {
        Ok(())
    }
}

fn context_malloc(ctx: &Context<'_>, size: usize) -> DbResult<Vec<u8>> {
    check_length(ctx.result_length_limit(), size)?;
    allocate(size)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum StorageClass {
    Null,
    Integer,
    IntReal,
    Real,
    Text,
    Blob,
}

fn storage_class(arg: FunctionValue<'_>) -> DbResult<StorageClass> {
    use StorageClass::*;
    if arg.is_null() {
        return Ok(Null);
    }
    if arg.is_text() {
        return Ok(Text);
    }
    if arg.borrowed_blob().is_some() {
        return Ok(Blob);
    }
    Ok(match arg.copy_cell()?.into_value()? {
        Value::Null | Value::NoChange => Null,
        Value::Integer(_) => Integer,
        Value::IntReal(_) => IntReal,
        Value::Real(_) => Real,
        Value::Text { .. } => Text,
        Value::Blob(_) | Value::ZeroBlob(_) | Value::BlobWithZeros { .. } => Blob,
    })
}

fn blob_bytes(arg: FunctionValue<'_>, class: StorageClass) -> DbResult<Cow<'_, [u8]>> {
    if let Some(bytes) = arg.borrowed_blob() {
        return Ok(Cow::Borrowed(bytes));
    }
    let mut mem = arg.copy_cell()?;
    if class == StorageClass::Blob {
        mem.expand_blob()?;
        if let Value::Blob(bytes) = mem.into_value()? {
            return Ok(Cow::Owned(bytes));
        }
        return Err(DbError::new(
            ResultCode::INTERNAL,
            "expected a materialized BLOB",
        ));
    }
    let encoding = if class == StorageClass::Text {
        mem.encoding()
    } else {
        Encoding::Utf8
    };
    let bytes = mem.value_text(encoding)?.unwrap_or_default();
    let mut result = allocate(bytes.len())?;
    result.extend_from_slice(bytes);
    Ok(Cow::Owned(result))
}

#[derive(Clone, Copy)]
enum Numeric {
    Integer(i64),
    Real(f64),
}

impl Numeric {
    fn real(self) -> f64 {
        match self {
            Self::Integer(value) => value as f64,
            Self::Real(value) => value,
        }
    }
}

fn numeric_type(arg: FunctionValue<'_>) -> DbResult<Option<Numeric>> {
    Ok(match storage_class(arg)? {
        StorageClass::Integer => Some(Numeric::Integer(arg.int_value())),
        StorageClass::IntReal | StorageClass::Real => {
            Some(Numeric::Real(arg.copy_cell()?.real_value()?))
        }
        StorageClass::Text => {
            let mut cell = arg.copy_cell()?;
            let (real, rc) = cell.real_value_rc()?;
            if rc <= 0 || rc & 0x10 != 0 {
                return Ok(None);
            }
            if rc & 2 == 0 {
                let nearest = real as i64;
                if real_same_as_int(real, nearest) {
                    return Ok(Some(Numeric::Integer(nearest)));
                }
                let encoding = cell.encoding();
                let bytes = cell.value_text(encoding)?.unwrap_or_default();
                if let IntegerParse::Exact(integer) = atoi64(bytes, encoding) {
                    return Ok(Some(Numeric::Integer(integer)));
                }
            }
            Some(Numeric::Real(real))
        }
        StorageClass::Null | StorageClass::Blob => None,
    })
}

fn typeof_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    text_slice(
        ctx,
        match storage_class(args[0])? {
            StorageClass::Null => b"null",
            StorageClass::Integer => b"integer",
            StorageClass::IntReal | StorageClass::Real => b"real",
            StorageClass::Text => b"text",
            StorageClass::Blob => b"blob",
        },
    );
    Ok(())
}

fn subtype_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    integer_result(ctx, i64::from(args[0].subtype().unwrap_or(0)));
    Ok(())
}

fn text_char_width(bytes: &[u8]) -> usize {
    if bytes[0].is_ascii() {
        1
    } else {
        1 + bytes[1..]
            .iter()
            .take_while(|&&byte| byte & 0xc0 == 0x80)
            .count()
    }
}

fn length_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let mut cell = args[0].copy_cell()?;
    let length = if args[0].is_null() {
        return Ok(());
    } else if args[0].is_text() {
        let mut bytes = c_bytes(cell.value_text(Encoding::Utf8)?.unwrap_or_default());
        let mut length = 0;
        while !bytes.is_empty() {
            bytes = &bytes[text_char_width(bytes)..];
            length += 1;
        }
        length
    } else {
        cell.value_bytes(Encoding::Utf8)?
    };
    integer_result(ctx, length as i64);
    Ok(())
}

fn bytelength_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let class = storage_class(args[0])?;
    if class == StorageClass::Null {
        return Ok(());
    }
    let mut cell = args[0].copy_cell()?;
    let encoding = if class == StorageClass::Text {
        cell.encoding()
    } else {
        Encoding::Utf8
    };
    let mut length = cell.value_bytes(encoding)? as i64;
    if matches!(
        class,
        StorageClass::Integer | StorageClass::IntReal | StorageClass::Real
    ) && ctx.connection_encoding() != Encoding::Utf8
    {
        length *= 2;
    }
    integer_result(ctx, length);
    Ok(())
}

fn abs_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let arg = args[0];
    match storage_class(arg)? {
        StorageClass::Null => {}
        StorageClass::Integer => integer_result(
            ctx,
            arg.int_value()
                .checked_abs()
                .ok_or_else(|| sql_error("integer overflow"))?,
        ),
        _ => real_result(ctx, arg.copy_cell()?.real_value()?.abs()),
    }
    Ok(())
}

fn instr_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let [haystack, needle] = [args[0], args[1]];
    if haystack.is_null() || needle.is_null() {
        return Ok(());
    }
    let mut haystack_cell = haystack.copy_cell()?;
    haystack_cell.value_bytes(Encoding::Utf8)?;
    let mut needle_cell = needle.copy_cell()?;
    if needle_cell.value_bytes(Encoding::Utf8)? == 0 {
        integer_result(ctx, 1);
        return Ok(());
    }
    let position = if storage_class(haystack)? == StorageClass::Blob
        && storage_class(needle)? == StorageClass::Blob
    {
        let haystack = blob_bytes(haystack, StorageClass::Blob)?;
        let needle = blob_bytes(needle, StorageClass::Blob)?;
        haystack
            .windows(needle.len())
            .position(|bytes| bytes == &*needle)
    } else {
        let mut haystack = haystack_cell
            .value_text(Encoding::Utf8)?
            .unwrap_or_default();
        let needle = needle_cell.value_text(Encoding::Utf8)?.unwrap_or_default();
        let mut pos = 0;
        loop {
            if haystack.starts_with(needle) {
                break Some(pos);
            }
            if haystack.len() <= needle.len() {
                break None;
            }
            let width = 1 + haystack[1..]
                .iter()
                .take_while(|&&byte| byte & 0xc0 == 0x80)
                .count();
            haystack = &haystack[width..];
            pos += 1;
        }
    };
    integer_result(ctx, position.map_or(0, |pos| pos as i64 + 1));
    Ok(())
}

fn printf_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    if let Some((format, values)) = args.split_first() {
        let mut format = format.copy_cell()?;
        if let Some(bytes) = format.value_text(Encoding::Utf8)? {
            let result = ctx.format_sql(bytes, values)?;
            text_result(ctx, result);
        }
    }
    Ok(())
}

fn contains_nul_or_non_ascii(word: u64) -> bool {
    ((word | word.wrapping_sub(0x0101_0101_0101_0101)) & 0x8080_8080_8080_8080) != 0
}

fn skip_text_chars(mut bytes: &[u8], mut count: i64) -> &[u8] {
    while count >= 8 {
        let Some((word, rest)) = bytes.split_first_chunk::<8>() else {
            break;
        };
        if contains_nul_or_non_ascii(u64::from_ne_bytes(*word)) {
            break;
        }
        count -= 8;
        bytes = rest;
    }
    while count > 0 && !bytes.is_empty() {
        count -= 1;
        bytes = &bytes[text_char_width(bytes)..];
    }
    bytes
}

fn substr_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let mut start = args[1].int_value();
    let is_blob = storage_class(args[0])? == StorageClass::Blob;
    let mut cell;
    let blob;
    let bytes = if is_blob {
        blob = blob_bytes(args[0], StorageClass::Blob)?;
        &*blob
    } else {
        cell = args[0].copy_cell()?;
        let Some(bytes) = cell.value_text(Encoding::Utf8)? else {
            return Ok(());
        };
        c_bytes(bytes)
    };
    if args[1..].iter().any(|arg| arg.is_null()) {
        return Ok(());
    }
    let mut length = args.get(2).map_or(i64::MAX, |arg| arg.int_value());
    if start < 0 {
        start += if is_blob {
            bytes.len()
        } else {
            utf8_char_len(bytes, None)
        } as i64;
        if start < 0 {
            if length < 0 {
                length = 0;
            } else if args.len() == 3 {
                length = (length + start).max(0);
            }
            start = 0;
        }
    } else if start > 0 {
        start -= 1;
    } else if length > 0 {
        length -= 1;
    }
    if length < 0 {
        length = -length.max(-start);
        start -= length;
    }
    if is_blob {
        let start = start.min(bytes.len() as i64) as usize;
        let end = start + length.min((bytes.len() - start) as i64) as usize;
        ctx.set_result_transient(&bytes[start..end], None);
    } else {
        let suffix = skip_text_chars(bytes, start);
        text_slice(
            ctx,
            &suffix[..suffix.len() - skip_text_chars(suffix, length).len()],
        );
    }
    Ok(())
}

fn round_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    if args.iter().any(|arg| arg.is_null()) {
        return Ok(());
    }
    let mut value = args[0].copy_cell()?.real_value()?;
    if value.abs() <= 4_503_599_627_370_496.0 {
        let precision = args.get(1).map_or(0, |arg| arg.int_value().clamp(0, 30));
        let formatted = sqlite3_mprintf(
            b"%#!.*f",
            &[PrintfArg::Integer(precision), PrintfArg::Real(value)],
            &mut Default::default(),
        )?;
        value = atof(&formatted).0;
    }
    real_result(ctx, value);
    Ok(())
}

fn change_case(ctx: &mut Context<'_>, args: &Args<'_>, upper: bool) -> DbResult<()> {
    let mut cell = args[0].copy_cell()?;
    if let Some(bytes) = cell.value_text(Encoding::Utf8)? {
        let mut result = context_malloc(ctx, bytes.len().checked_add(1).ok_or_else(too_big)?)?;
        result.extend_from_slice(bytes);
        if upper {
            result.make_ascii_uppercase();
        } else {
            result.make_ascii_lowercase();
        }
        text_result(ctx, result);
    }
    Ok(())
}

fn random_func(ctx: &mut Context<'_>, _: &Args<'_>) -> DbResult<()> {
    let mut bytes = [0; 8];
    ctx.random_bytes(&mut bytes)?;
    let random = i64::from_ne_bytes(bytes);
    integer_result(
        ctx,
        if random < 0 {
            -(random & i64::MAX)
        } else {
            random
        },
    );
    Ok(())
}

fn random_blob(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let size = usize::try_from(args[0].int_value().max(1)).map_err(|_| too_big())?;
    let mut bytes = context_malloc(ctx, size)?;
    bytes.resize(size, 0);
    ctx.random_bytes(&mut bytes)?;
    ctx.set_result(Value::Blob(bytes));
    Ok(())
}

fn load_extension(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    load_extension_with(args, ctx.extension_loading_allowed(), |file, entry| {
        ctx.load_extension(file, entry)
    })
}

pub fn load_extension_with(
    args: &[FunctionValue<'_>],
    allowed: bool,
    load: impl FnOnce(&[u8], Option<&[u8]>) -> DbResult<()>,
) -> DbResult<()> {
    let mut file = args[0].copy_cell()?;
    let file = file.value_text(Encoding::Utf8)?;
    if !allowed {
        return Err(sql_error("not authorized"));
    }
    let mut entry_cell = args.get(1).map(|arg| arg.copy_cell()).transpose()?;
    let entry = match &mut entry_cell {
        Some(cell) => cell.value_text(Encoding::Utf8)?.map(c_bytes),
        None => None,
    };
    if let Some(file) = file {
        load(c_bytes(file), entry)?;
    }
    Ok(())
}

fn errlog_func(_: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let mut cell = args[1].copy_cell()?;
    sqlite3_log(
        ResultCode(args[0].int_value() as i32),
        b"%s",
        &[PrintfArg::Text(cell.value_text(Encoding::Utf8)?)],
        &mut Default::default(),
    )
}

fn compileoption_used_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let mut cell = args[0].copy_cell()?;
    if let Some(name) = cell.value_text(Encoding::Utf8)?.map(c_bytes) {
        let name = if name
            .get(..7)
            .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"SQLITE_"))
        {
            &name[7..]
        } else {
            name
        };
        let found = compile_options().iter().any(|option| {
            let option = option.as_bytes();
            option
                .get(..name.len())
                .is_some_and(|prefix| prefix.eq_ignore_ascii_case(name))
                && option.get(name.len()).is_none_or(|byte| {
                    !(byte.is_ascii_alphanumeric()
                        || matches!(byte, b'_' | b'$')
                        || !byte.is_ascii())
                })
        });
        integer_result(ctx, i64::from(found));
    }
    Ok(())
}

fn compileoption_get_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    if let Some(option) = usize::try_from(args[0].int_value())
        .ok()
        .and_then(|n| compile_options().get(n))
    {
        text_slice(ctx, option.as_bytes());
    }
    Ok(())
}

const HEXDIGITS: &[u8; 16] = b"0123456789ABCDEF";

fn hex_pair(byte: u8) -> [u8; 2] {
    [
        HEXDIGITS[(byte >> 4) as usize],
        HEXDIGITS[(byte & 15) as usize],
    ]
}

/// Write a value as an SQL literal into an empty string accumulator.
pub fn sqlite3_quote_value(
    acc: &mut StrAccum<impl AccumulatorAllocator>,
    value: FunctionValue<'_>,
    escape: bool,
) -> DbResult<()> {
    let class = storage_class(value)?;
    let printf = |acc: &mut StrAccum<_>, fmt: &[u8], arg| {
        sqlite3_str_appendf(acc, fmt, &[arg], &mut Default::default())
    };
    match class {
        StorageClass::Null => sqlite3_str_append(acc, b"NULL"),
        StorageClass::Integer => printf(acc, b"%lld", PrintfArg::Integer(value.int_value())),
        StorageClass::IntReal | StorageClass::Real => printf(
            acc,
            b"%!0.17g",
            PrintfArg::Real(value.copy_cell()?.real_value()?),
        ),
        StorageClass::Text => {
            let mut cell = value.copy_cell()?;
            let text = cell.value_text(Encoding::Utf8)?;
            printf(
                acc,
                if escape { b"%#Q" } else { b"%Q" },
                PrintfArg::Text(text),
            )
        }
        StorageClass::Blob => {
            let bytes = blob_bytes(value, class)?;
            // SQLite reserves one extra byte beyond the literal and its terminator.
            let reserve = bytes
                .len()
                .checked_mul(2)
                .and_then(|n| n.checked_add(4))
                .ok_or_else(too_big)?;
            let code = sqlite3_str_accum_enlarge_if_needed(acc, reserve);
            if code != ResultCode::OK {
                return Err(if code == ResultCode::TOOBIG {
                    too_big()
                } else {
                    DbError::new(code, "could not allocate SQL literal")
                });
            }
            sqlite3_str_append(acc, b"X'")?;
            let mut hex = [0; 128];
            for chunk in bytes.chunks(hex.len() / 2) {
                for (pair, &byte) in hex.as_chunks_mut::<2>().0.iter_mut().zip(chunk) {
                    *pair = hex_pair(byte);
                }
                sqlite3_str_append(acc, &hex[..chunk.len() * 2])?;
            }
            sqlite3_str_append(acc, b"'")
        }
    }
}

fn quote_func(ctx: &mut Context<'_>, args: &Args<'_>, escape: bool) -> DbResult<()> {
    let mut acc = StrAccum::new(
        u32::try_from(ctx.result_length_limit()).unwrap_or(u32::MAX),
        0,
    );
    sqlite3_quote_value(&mut acc, args[0], escape)?;
    text_slice(ctx, &acc.finish()?.bytes);
    Ok(())
}

fn hex_digit(byte: u8) -> Option<u32> {
    match byte {
        b'0'..=b'9' => Some(u32::from(byte - b'0')),
        b'a'..=b'f' => Some(u32::from(byte - b'a') + 10),
        b'A'..=b'F' => Some(u32::from(byte - b'A') + 10),
        _ => None,
    }
}

fn is_n_hex(bytes: &[u8], count: usize) -> Option<u32> {
    bytes
        .get(..count)?
        .iter()
        .try_fold(0, |value, &byte| Some((value << 4) | hex_digit(byte)?))
}

fn unistr_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let mut cell = args[0].copy_cell()?;
    let Some(mut input) = cell.value_text(Encoding::Utf8)? else {
        return Ok(());
    };
    let mut result = allocate(input.len().checked_add(1).ok_or_else(too_big)?)?;
    let invalid_escape = || sql_error("invalid Unicode escape");
    while let Some(offset) = input
        .iter()
        .position(|&byte| byte == b'\\' || byte == 0)
        .filter(|&offset| input[offset] == b'\\')
    {
        result.extend_from_slice(&input[..offset]);
        input = &input[offset + 1..];
        let (digits, count) = match input.first() {
            Some(b'\\') => {
                result.push(b'\\');
                input = &input[1..];
                continue;
            }
            Some(b'+') => (&input[1..], 6),
            Some(b'u') => (&input[1..], 4),
            Some(b'U') => (&input[1..], 8),
            Some(_) => (input, 4),
            None => return Err(invalid_escape()),
        };
        let codepoint = is_n_hex(digits, count).ok_or_else(invalid_escape)?;
        let mut encoded = [0; 4];
        let len = append_one_utf8_character(&mut encoded, codepoint);
        result.extend_from_slice(&encoded[..len]);
        input = &digits[count..];
    }
    result.extend_from_slice(input);
    text_result(ctx, result);
    Ok(())
}

fn unicode_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let mut cell = args[0].copy_cell()?;
    if let Some(mut bytes) = cell.value_text(Encoding::Utf8)?.map(c_bytes) {
        if let Some(codepoint) = utf8_read(&mut bytes) {
            integer_result(ctx, i64::from(codepoint as i32));
        }
    }
    Ok(())
}

fn char_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let capacity = args
        .len()
        .checked_mul(4)
        .and_then(|n| n.checked_add(1))
        .ok_or_else(too_big)?;
    let mut result = allocate(capacity)?;
    for arg in args {
        let value = arg.int_value();
        let codepoint = if (0..=0x10ffff).contains(&value) {
            value as u32
        } else {
            0xfffd
        };
        let mut bytes = [0; 4];
        let size = append_one_utf8_character(&mut bytes, codepoint);
        result.extend_from_slice(&bytes[..size]);
    }
    text_result(ctx, result);
    Ok(())
}

fn hex_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let bytes = blob_bytes(args[0], storage_class(args[0])?)?;
    let size = bytes
        .len()
        .checked_mul(2)
        .and_then(|n| n.checked_add(1))
        .ok_or_else(too_big)?;
    let mut result = context_malloc(ctx, size)?;
    for &byte in bytes.iter() {
        result.extend_from_slice(&hex_pair(byte));
    }
    text_result(ctx, result);
    Ok(())
}

fn str_contains_char(mut bytes: &[u8], value: u32) -> bool {
    while let Some(codepoint) = utf8_read(&mut bytes) {
        if codepoint == value {
            return true;
        }
    }
    false
}

fn unhex_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let mut input_cell = args[0].copy_cell()?;
    let input = input_cell.value_text(Encoding::Utf8)?;
    let mut pass_cell;
    let pass = if let Some(arg) = args.get(1) {
        pass_cell = arg.copy_cell()?;
        let Some(pass) = pass_cell.value_text(Encoding::Utf8)? else {
            return Ok(());
        };
        pass
    } else {
        b""
    };
    let Some(input) = input else {
        return Ok(());
    };
    let mut result = context_malloc(ctx, input.len() / 2 + 1)?;
    let mut bytes = c_bytes(input);
    while let Some(&byte) = bytes.first() {
        if hex_digit(byte).is_some() {
            let Some(pair) = is_n_hex(bytes, 2) else {
                return Ok(());
            };
            result.push(pair as u8);
            bytes = &bytes[2..];
        } else if !utf8_read(&mut bytes).is_some_and(|codepoint| str_contains_char(pass, codepoint))
        {
            return Ok(());
        }
    }
    ctx.set_result(Value::Blob(result));
    Ok(())
}

fn zeroblob_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let size = args[0].int_value().max(0) as u64;
    if size > ctx.result_length_limit() as u64 {
        return Err(too_big());
    }
    ctx.set_result(Value::ZeroBlob(size));
    Ok(())
}

fn replace_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let mut input = args[0].copy_cell()?;
    let Some(input) = input.value_text(Encoding::Utf8)? else {
        return Ok(());
    };
    let mut pattern = args[1].copy_cell()?;
    let Some(pattern) = pattern.value_text(Encoding::Utf8)? else {
        return Ok(());
    };
    if pattern.first().is_none_or(|&byte| byte == 0) {
        text_slice(ctx, input);
        return Ok(());
    }
    let mut replacement = args[2].copy_cell()?;
    let Some(replacement) = replacement.value_text(Encoding::Utf8)? else {
        return Ok(());
    };
    let mut result = context_malloc(ctx, input.len().checked_add(1).ok_or_else(too_big)?)?;
    let mut predicted_size = input.len();
    let mut offset = 0;
    while offset < input.len() {
        if input[offset..].starts_with(pattern) {
            if replacement.len() > pattern.len() {
                predicted_size = predicted_size
                    .checked_add(replacement.len() - pattern.len())
                    .ok_or_else(too_big)?;
                check_length(ctx.result_length_limit(), predicted_size)?;
                if result.capacity() < predicted_size {
                    result.try_reserve(predicted_size - result.len())?;
                }
            }
            result.extend_from_slice(replacement);
            offset += pattern.len();
        } else {
            result.push(input[offset]);
            offset += 1;
        }
    }
    text_result(ctx, result);
    Ok(())
}

fn trim_func(ctx: &mut Context<'_>, args: &Args<'_>, left: bool, right: bool) -> DbResult<()> {
    let mut input = args[0].copy_cell()?;
    let Some(mut input) = input.value_text(Encoding::Utf8)? else {
        return Ok(());
    };
    let mut cell;
    let chars;
    let set = if let Some(arg) = args.get(1) {
        cell = arg.copy_cell()?;
        let Some(mut set) = cell.value_text(Encoding::Utf8)?.map(c_bytes) else {
            return Ok(());
        };
        let count = utf8_char_len(set, None);
        let mut slots = Vec::new();
        let size = count
            .checked_mul(size_of::<usize>() + size_of::<u32>())
            .ok_or_else(too_big)?;
        check_length(ctx.result_length_limit(), size)?;
        slots.try_reserve_exact(count)?;
        while !set.is_empty() {
            let (character, tail) = set.split_at(skip_utf8(set));
            slots.push(character);
            set = tail;
        }
        chars = slots;
        chars.as_slice()
    } else {
        &[b" ".as_slice()]
    };
    if left {
        while let Some(prefix) = set.iter().find(|prefix| input.starts_with(prefix)) {
            input = &input[prefix.len()..];
        }
    }
    if right {
        while let Some(suffix) = set.iter().find(|suffix| input.ends_with(suffix)) {
            input = &input[..input.len() - suffix.len()];
        }
    }
    text_slice(ctx, input);
    Ok(())
}

fn concat_func_core(ctx: &mut Context<'_>, args: &Args<'_>, separator: &[u8]) -> DbResult<()> {
    let mut cells = Vec::new();
    cells.try_reserve_exact(args.len())?;
    let mut size = 0usize;
    for arg in args.iter().filter(|arg| !arg.is_null()) {
        let mut cell = arg.copy_cell()?;
        let length = cell.value_bytes(Encoding::Utf8)?;
        if !cells.is_empty() {
            size = size.checked_add(separator.len()).ok_or_else(too_big)?;
        }
        size = size.checked_add(length).ok_or_else(too_big)?;
        cells.push(cell);
    }
    check_length(ctx.result_length_limit(), size)?;
    let mut result = allocate(size.checked_add(1).ok_or_else(too_big)?)?;
    for (index, cell) in cells.iter_mut().enumerate() {
        let bytes = cell.value_text(Encoding::Utf8)?.unwrap_or_default();
        if index != 0 {
            result.extend_from_slice(separator);
        }
        result.extend_from_slice(bytes);
    }
    text_result(ctx, result);
    Ok(())
}

fn concat_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    concat_func_core(ctx, args, b"")
}

fn concatws_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let mut separator = args[0].copy_cell()?;
    if let Some(bytes) = separator.value_text(Encoding::Utf8)? {
        concat_func_core(ctx, &args[1..], bytes)?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct CompareInfo {
    match_all: u8,
    match_one: u8,
    match_set: u8,
    no_case: bool,
}

impl CompareInfo {
    fn flags(self) -> u32 {
        SQLITE_FUNC_LIKE | if self.no_case { 0 } else { SQLITE_FUNC_CASE }
    }
}

const GLOB_INFO: CompareInfo = CompareInfo {
    match_all: b'*',
    match_one: b'?',
    match_set: b'[',
    no_case: false,
};
const LIKE_INFO_NORM: CompareInfo = CompareInfo {
    match_all: b'%',
    match_one: b'_',
    match_set: 0,
    no_case: true,
};
const LIKE_INFO_ALT: CompareInfo = CompareInfo {
    no_case: false,
    ..LIKE_INFO_NORM
};

const SQLITE_MATCH: i32 = 0;
const SQLITE_NOMATCH: i32 = 1;
const SQLITE_NOWILDCARDMATCH: i32 = 2;

fn read_char(bytes: &mut &[u8]) -> u32 {
    utf8_read(bytes).unwrap_or(0)
}

enum SearchAnchor {
    Literal(u32),
    Set,
}

struct WildcardSearch<'a, 'b> {
    pattern: &'a [u8],
    remaining: &'b [u8],
    anchor: SearchAnchor,
}

impl<'a, 'b> WildcardSearch<'a, 'b> {
    fn next(&mut self, no_case: bool) -> Option<(&'a [u8], &'b [u8])> {
        match self.anchor {
            SearchAnchor::Set => {
                if self.remaining.is_empty() {
                    return None;
                }
                let candidate = self.remaining;
                self.remaining = &candidate[skip_utf8(candidate)..];
                Some((self.pattern, candidate))
            }
            SearchAnchor::Literal(value) => {
                if value < 0x80 {
                    let value = value as u8;
                    let index = self.remaining.iter().position(|&byte| {
                        byte == value || (no_case && byte.eq_ignore_ascii_case(&value))
                    })?;
                    self.remaining = &self.remaining[index + 1..];
                    return Some((self.pattern, self.remaining));
                }
                while let Some(codepoint) = utf8_read(&mut self.remaining) {
                    if codepoint == value {
                        return Some((self.pattern, self.remaining));
                    }
                }
                None
            }
        }
    }
}

fn match_set(pattern: &mut &[u8], input: u32) -> bool {
    let mut codepoint = read_char(pattern);
    let invert = codepoint == u32::from(b'^');
    if invert {
        codepoint = read_char(pattern);
    }
    let mut seen = false;
    if codepoint == u32::from(b']') {
        seen = codepoint == input;
        codepoint = read_char(pattern);
    }
    let mut prior = 0;
    while codepoint != 0 && codepoint != u32::from(b']') {
        if codepoint == u32::from(b'-')
            && prior != 0
            && pattern.first().is_some_and(|&byte| byte != b']')
        {
            codepoint = read_char(pattern);
            seen |= (prior..=codepoint).contains(&input);
            prior = 0;
        } else {
            seen |= codepoint == input;
            prior = codepoint;
        }
        codepoint = read_char(pattern);
    }
    codepoint != 0 && (seen != invert)
}

fn pattern_compare(pattern: &[u8], string: &[u8], info: CompareInfo, escape: u32) -> i32 {
    let mut pattern = c_bytes(pattern);
    let mut string = c_bytes(string);
    let mut search = None::<WildcardSearch<'_, '_>>;
    let one = u32::from(info.match_one);
    let all = u32::from(info.match_all);
    'candidate: loop {
        loop {
            let mut codepoint = read_char(&mut pattern);
            if codepoint == 0 {
                if string.is_empty() {
                    return SQLITE_MATCH;
                }
                break;
            }
            if codepoint == all {
                let mut before;
                loop {
                    before = pattern;
                    codepoint = read_char(&mut pattern);
                    if codepoint == 0 {
                        return SQLITE_MATCH;
                    }
                    if codepoint == all {
                        continue;
                    }
                    if codepoint != one {
                        break;
                    }
                    if read_char(&mut string) == 0 {
                        return SQLITE_NOWILDCARDMATCH;
                    }
                }
                let anchor = if codepoint == escape && info.match_set != 0 {
                    pattern = before;
                    SearchAnchor::Set
                } else {
                    if codepoint == escape {
                        codepoint = read_char(&mut pattern);
                        if codepoint == 0 {
                            return SQLITE_NOWILDCARDMATCH;
                        }
                    }
                    SearchAnchor::Literal(codepoint)
                };
                // A deeper '*' can only return MATCH or NOWILDCARDMATCH, so
                // reaching it commits the earlier wildcard's search.
                search = Some(WildcardSearch {
                    pattern,
                    remaining: string,
                    anchor,
                });
                break;
            }
            let escaped = codepoint == escape;
            if escaped {
                if info.match_set == 0 {
                    codepoint = read_char(&mut pattern);
                    if codepoint == 0 {
                        break;
                    }
                } else {
                    let input = read_char(&mut string);
                    if input != 0 && match_set(&mut pattern, input) {
                        continue;
                    }
                    break;
                }
            }
            let input = read_char(&mut string);
            if codepoint == input
                || (info.no_case
                    && codepoint < 0x80
                    && input < 0x80
                    && (codepoint as u8).eq_ignore_ascii_case(&(input as u8)))
                || (codepoint == one && !escaped && input != 0)
            {
                continue;
            }
            break;
        }
        if let Some(search) = &mut search {
            if let Some((next_pattern, next_string)) = search.next(info.no_case) {
                pattern = next_pattern;
                string = next_string;
                continue 'candidate;
            }
            return SQLITE_NOWILDCARDMATCH;
        }
        return SQLITE_NOMATCH;
    }
}

/// SQLite glob comparison, including its nonzero mismatch classes.
pub fn sqlite3_strglob(pattern: Option<&[u8]>, string: Option<&[u8]>) -> i32 {
    match (pattern, string) {
        (Some(pattern), Some(string)) => {
            pattern_compare(pattern, string, GLOB_INFO, u32::from(b'['))
        }
        (None, None) => SQLITE_MATCH,
        _ => SQLITE_NOMATCH,
    }
}

/// SQLite LIKE comparison, independent of a connection's case-sensitive LIKE override.
pub fn sqlite3_strlike(pattern: Option<&[u8]>, string: Option<&[u8]>, escape: u32) -> i32 {
    match (pattern, string) {
        (Some(pattern), Some(string)) => pattern_compare(pattern, string, LIKE_INFO_NORM, escape),
        (None, None) => SQLITE_MATCH,
        _ => SQLITE_NOMATCH,
    }
}

fn like_func(ctx: &mut Context<'_>, args: &Args<'_>, mut info: CompareInfo) -> DbResult<()> {
    let mut pattern = args[0].copy_cell()?;
    if pattern.value_bytes(Encoding::Utf8)? > ctx.like_pattern_length_limit() {
        return Err(sql_error("LIKE or GLOB pattern too complex"));
    }
    let mut escape = u32::from(info.match_set);
    if let Some(arg) = args.get(2) {
        let mut cell = arg.copy_cell()?;
        let Some(mut text) = cell.value_text(Encoding::Utf8)? else {
            return Ok(());
        };
        if utf8_char_len(text, None) != 1 {
            return Err(sql_error("ESCAPE expression must be a single character"));
        }
        escape = read_char(&mut text);
        if escape == u32::from(info.match_all) {
            info.match_all = 0;
        }
        if escape == u32::from(info.match_one) {
            info.match_one = 0;
        }
    }
    let mut string = args[1].copy_cell()?;
    if let (Some(pattern), Some(string)) = (
        pattern.value_text(Encoding::Utf8)?,
        string.value_text(Encoding::Utf8)?,
    ) {
        integer_result(
            ctx,
            i64::from(pattern_compare(pattern, string, info, escape) == SQLITE_MATCH),
        );
    }
    Ok(())
}

fn sqlite3_get_func_coll_seq<'a>(ctx: &'a Context<'_>) -> Option<ResolvedCollation<'a>> {
    ctx.collation()
}

fn sqlite3_skip_accumulator_load(ctx: &mut Context<'_>) {
    ctx.skip_accumulator_load();
}

fn int_float_compare(integer: i64, real: f64) -> Ordering {
    const END: f64 = 9_223_372_036_854_775_808.0;
    if real < -END {
        Ordering::Greater
    } else if real >= END {
        Ordering::Less
    } else {
        integer
            .cmp(&(real as i64))
            .then_with(|| float_compare(integer as f64, real))
    }
}

fn float_compare(left: f64, right: f64) -> Ordering {
    left.partial_cmp(&right).unwrap_or(Ordering::Equal)
}

struct BlobParts<'a> {
    prefix: Cow<'a, [u8]>,
    zeros: u64,
}

impl<'a> BlobParts<'a> {
    fn new(value: FunctionValue<'a>) -> DbResult<Self> {
        if let Some(prefix) = value.borrowed_blob() {
            return Ok(Self {
                prefix: Cow::Borrowed(prefix),
                zeros: 0,
            });
        }
        let (prefix, zeros) = match value.copy_cell()?.into_value()? {
            Value::BlobWithZeros { prefix, tail } => (prefix, tail),
            Value::ZeroBlob(tail) => (Vec::new(), tail),
            _ => return Err(DbError::new(ResultCode::INTERNAL, "expected a BLOB")),
        };
        Ok(Self {
            prefix: Cow::Owned(prefix),
            zeros,
        })
    }

    fn cmp(&self, other: &Self) -> Ordering {
        let common = self.prefix.len().min(other.prefix.len());
        let left_len = self.prefix.len() as u128 + u128::from(self.zeros);
        let right_len = other.prefix.len() as u128 + u128::from(other.zeros);
        self.prefix[..common]
            .cmp(&other.prefix[..common])
            .then_with(|| {
                let nonzero_suffix = |bytes: &[u8], other_len: u128| {
                    let end = bytes
                        .len()
                        .min(usize::try_from(other_len).unwrap_or(usize::MAX));
                    bytes[common..end].iter().any(|&byte| byte != 0)
                };
                if nonzero_suffix(&self.prefix, right_len) {
                    Ordering::Greater
                } else if nonzero_suffix(&other.prefix, left_len) {
                    Ordering::Less
                } else {
                    left_len.cmp(&right_len)
                }
            })
    }
}

fn compare_values(
    ctx: &Context<'_>,
    left: FunctionValue<'_>,
    right: FunctionValue<'_>,
) -> DbResult<Ordering> {
    use StorageClass::*;
    let class_left = storage_class(left)?;
    let class_right = storage_class(right)?;
    Ok(match (class_left, class_right) {
        (Integer | IntReal, Integer | IntReal) => left.int_value().cmp(&right.int_value()),
        (Integer | IntReal, Real) => {
            int_float_compare(left.int_value(), right.copy_cell()?.real_value()?)
        }
        (Real, Integer | IntReal) => {
            int_float_compare(right.int_value(), left.copy_cell()?.real_value()?).reverse()
        }
        (Real, Real) => float_compare(
            left.copy_cell()?.real_value()?,
            right.copy_cell()?.real_value()?,
        ),
        (Text, Text) => {
            let mut left = left.copy_cell()?;
            let mut right = right.copy_cell()?;
            let coll = sqlite3_get_func_coll_seq(ctx);
            let encoding = coll.map_or_else(|| ctx.connection_encoding(), |coll| coll.encoding);
            let left = left.value_text(encoding)?.unwrap_or_default();
            let right = right.value_text(encoding)?.unwrap_or_default();
            match coll {
                Some(coll) => (coll.compare)(left, right),
                None => left.cmp(right),
            }
        }
        (Blob, Blob) => BlobParts::new(left)?.cmp(&BlobParts::new(right)?),
        _ => class_left.cmp(&class_right),
    })
}

fn minmax_func(ctx: &mut Context<'_>, args: &Args<'_>, max: bool) -> DbResult<()> {
    let mut best = args[0];
    if best.is_null() {
        return Ok(());
    }
    for &arg in &args[1..] {
        if arg.is_null() {
            return Ok(());
        }
        let order = compare_values(ctx, best, arg)?;
        if if max { order.is_lt() } else { !order.is_lt() } {
            best = arg;
        }
    }
    ctx.set_result_value(best);
    Ok(())
}

fn nullif_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    if compare_values(ctx, args[0], args[1])? != Ordering::Equal {
        ctx.set_result_value(args[0]);
    }
    Ok(())
}

fn bad_state() -> DbError {
    DbError::new(ResultCode::MISUSE, "invalid built-in aggregate state")
}

fn aggregate_mut<'a, T: Default + Send + 'static>(ctx: &'a mut Context<'_>) -> DbResult<&'a mut T> {
    ctx.aggregate_state()
        .get_or_insert_with(|| Box::<T>::default())
        .downcast_mut()
        .ok_or_else(bad_state)
}

fn aggregate_existing<'a, T: Send + 'static>(
    ctx: &'a mut Context<'_>,
) -> DbResult<Option<&'a mut T>> {
    ctx.aggregate_state()
        .as_mut()
        .map(|state| state.downcast_mut().ok_or_else(bad_state))
        .transpose()
}

#[derive(Default)]
struct SumCtx {
    r_sum: f64,
    r_err: f64,
    i_sum: i64,
    count: i64,
    approx: bool,
    overflow: bool,
}

impl SumCtx {
    fn kahan_babuska_neumaier_step(&mut self, value: f64) {
        let previous = self.r_sum;
        let sum = previous + value;
        self.r_err += if previous.abs() > value.abs() {
            (previous - sum) + value
        } else {
            (value - sum) + previous
        };
        self.r_sum = sum;
    }

    fn kahan_babuska_neumaier_step_int64(&mut self, value: i64) {
        if value.unsigned_abs() >= (1 << 52) {
            let small = value % 16_384;
            self.kahan_babuska_neumaier_step((value - small) as f64);
            self.kahan_babuska_neumaier_step(small as f64);
        } else {
            self.kahan_babuska_neumaier_step(value as f64);
        }
    }

    fn kahan_babuska_neumaier_init(&mut self) {
        let small = if self.i_sum.unsigned_abs() >= (1 << 52) {
            self.i_sum % 16_384
        } else {
            0
        };
        self.r_sum = (self.i_sum - small) as f64;
        self.r_err = small as f64;
        self.approx = true;
    }

    fn recover_from_overflow(&mut self) {
        let distance = (self.r_sum + self.r_err - self.i_sum as f64) / 18_446_744_073_709_551_616.0;
        if -0.5 < distance && distance < 0.5 {
            self.approx = false;
            self.overflow = false;
        }
    }

    fn real(&self) -> f64 {
        if !self.approx {
            self.i_sum as f64
        } else if is_overflow(self.r_err) {
            self.r_sum
        } else {
            self.r_sum + self.r_err
        }
    }
}

fn sum_argument(value: FunctionValue<'_>) -> DbResult<Option<Numeric>> {
    if value.is_null() {
        Ok(None)
    } else {
        Ok(Some(match numeric_type(value)? {
            Some(value) => value,
            None => Numeric::Real(value.copy_cell()?.real_value()?),
        }))
    }
}

fn sum_step(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let sum = aggregate_mut::<SumCtx>(ctx)?;
    let Some(value) = sum_argument(args[0])? else {
        return Ok(());
    };
    sum.count += 1;
    match value {
        Numeric::Integer(value) => {
            if !sum.approx {
                if let Some(exact) = sum.i_sum.checked_add(value) {
                    sum.i_sum = exact;
                    return Ok(());
                }
                sum.overflow = true;
                sum.kahan_babuska_neumaier_init();
            }
            sum.kahan_babuska_neumaier_step_int64(value);
            if sum.overflow {
                sum.i_sum = sum.i_sum.wrapping_add(value);
            }
        }
        Numeric::Real(value) => {
            if !sum.approx {
                sum.kahan_babuska_neumaier_init();
            }
            sum.overflow = false;
            sum.kahan_babuska_neumaier_step(value);
        }
    }
    Ok(())
}

fn sum_inverse(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let sum = aggregate_mut::<SumCtx>(ctx)?;
    let Some(value) = sum_argument(args[0])? else {
        return Ok(());
    };
    sum.count -= 1;
    if !sum.approx {
        let Numeric::Integer(value) = value else {
            return Err(bad_state());
        };
        if let Some(exact) = sum.i_sum.checked_sub(value) {
            sum.i_sum = exact;
            return Ok(());
        }
        sum.overflow = true;
        sum.kahan_babuska_neumaier_init();
    }
    match value {
        Numeric::Integer(value) => {
            if value == i64::MIN {
                sum.kahan_babuska_neumaier_step_int64(i64::MAX);
                sum.kahan_babuska_neumaier_step_int64(1);
            } else {
                sum.kahan_babuska_neumaier_step_int64(-value);
            }
            if sum.overflow {
                sum.i_sum = sum.i_sum.wrapping_sub(value);
                sum.recover_from_overflow();
            }
        }
        Numeric::Real(value) => sum.kahan_babuska_neumaier_step(-value),
    }
    Ok(())
}

fn sum_finalize(ctx: &mut Context<'_>) -> DbResult<()> {
    if let Some(sum) = aggregate_existing::<SumCtx>(ctx)?.filter(|sum| sum.count > 0) {
        if sum.overflow {
            return Err(sql_error("integer overflow"));
        }
        if sum.approx {
            let value = sum.real();
            real_result(ctx, value);
        } else {
            let value = sum.i_sum;
            integer_result(ctx, value);
        }
    }
    Ok(())
}

fn avg_finalize(ctx: &mut Context<'_>) -> DbResult<()> {
    if let Some(sum) = aggregate_existing::<SumCtx>(ctx)?.filter(|sum| sum.count > 0) {
        let value = sum.real() / sum.count as f64;
        real_result(ctx, value);
    }
    Ok(())
}

fn total_finalize(ctx: &mut Context<'_>) -> DbResult<()> {
    let value = aggregate_existing::<SumCtx>(ctx)?.map_or(0.0, |sum| sum.real());
    real_result(ctx, value);
    Ok(())
}

#[derive(Default)]
struct CountCtx(i64);

fn count_step(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let count = aggregate_mut::<CountCtx>(ctx)?;
    if args.first().is_none_or(|arg| !arg.is_null()) {
        count.0 += 1;
    }
    Ok(())
}

fn count_inverse(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let count = aggregate_mut::<CountCtx>(ctx)?;
    if args.first().is_none_or(|arg| !arg.is_null()) {
        count.0 -= 1;
    }
    Ok(())
}

fn count_finalize(ctx: &mut Context<'_>) -> DbResult<()> {
    let count = aggregate_existing::<CountCtx>(ctx)?.map_or(0, |count| count.0);
    integer_result(ctx, count);
    Ok(())
}

#[derive(Default)]
struct MinMaxCtx(Option<Mem<'static>>);

fn minmax_step(ctx: &mut Context<'_>, args: &Args<'_>, max: bool) -> DbResult<()> {
    let arg = args[0];
    let mut best = aggregate_mut::<MinMaxCtx>(ctx)?.0.take();
    let advance = if arg.is_null() {
        Ok(false)
    } else if let Some(best) = best.as_ref() {
        compare_values(ctx, best.callback_value(), arg).map(|ord| {
            if max {
                ord.is_lt()
            } else {
                ord.is_gt()
            }
        })
    } else {
        Ok(true)
    };
    if matches!(advance, Ok(true)) {
        let mut candidate = Mem::new(ValueSettings::default());
        let result = arg.copy_cell().and_then(|cell| candidate.copy_from(&cell));
        if result.is_ok() {
            best = Some(candidate);
        }
        aggregate_mut::<MinMaxCtx>(ctx)?.0 = best;
        result?;
    } else {
        let had_best = best.is_some();
        aggregate_mut::<MinMaxCtx>(ctx)?.0 = best;
        if !advance? && had_best {
            sqlite3_skip_accumulator_load(ctx);
        }
    }
    Ok(())
}

fn minmax_value_finalize(ctx: &mut Context<'_>, finalize: bool) -> DbResult<()> {
    let Some(state) = aggregate_existing::<MinMaxCtx>(ctx)? else {
        return Ok(());
    };
    if let Some(best) = state.0.take() {
        ctx.set_result_value(best.callback_value());
        if !finalize {
            aggregate_mut::<MinMaxCtx>(ctx)?.0 = Some(best);
        }
    }
    Ok(())
}

#[derive(Default)]
struct GroupConcatCtx {
    text: Vec<u8>,
    allocation: usize,
    error: Option<DbError>,
    count: usize,
    first_separator_len: usize,
    separator_lengths: Option<VecDeque<usize>>,
}

impl GroupConcatCtx {
    fn append(&mut self, bytes: &[u8], limit: usize) -> DbResult<()> {
        let used = self.text.len();
        let end = used.checked_add(bytes.len()).ok_or_else(too_big)?;
        if end >= self.allocation {
            let needed = end.checked_add(1).ok_or_else(too_big)?;
            check_length(limit, needed)?;
            let requested = needed
                .checked_add(used)
                .filter(|&size| size <= limit)
                .unwrap_or(needed);
            let allocation = global_heap().roundup(requested);
            let allocation = if cfg!(target_os = "macos") {
                // The scalable allocator rounds tiny and small requests in
                // different classes; larger requests are at least page sized.
                let quantum = match allocation {
                    0..=1008 => 16,
                    1009..=32768 => 512,
                    _ if cfg!(target_arch = "aarch64") => 16384,
                    _ => 4096,
                };
                allocation
                    .checked_next_multiple_of(quantum)
                    .ok_or_else(too_big)?
            } else {
                allocation
            };
            if allocation < needed {
                return Err(DbError::new(
                    ResultCode::NOMEM,
                    "invalid accumulator allocation size",
                ));
            }
            self.text.try_reserve_exact(allocation - used)?;
            self.allocation = allocation;
        }
        self.text.extend_from_slice(bytes);
        Ok(())
    }

    fn add_separator(&mut self, length: usize) -> DbResult<()> {
        if let Some(lengths) = &mut self.separator_lengths {
            lengths.try_reserve(1)?;
            lengths.push_back(length);
        } else if length != self.first_separator_len {
            let mut lengths = VecDeque::new();
            lengths.try_reserve(self.count)?;
            lengths.resize(self.count - 1, self.first_separator_len);
            lengths.push_back(length);
            self.separator_lengths = Some(lengths);
        }
        Ok(())
    }
}

fn group_concat_step(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    if args[0].is_null() {
        return Ok(());
    }
    let limit = ctx.result_length_limit();
    let state = aggregate_mut::<GroupConcatCtx>(ctx)?;
    let mut cell = args[0].copy_cell()?;
    let value = cell.value_text(Encoding::Utf8)?.unwrap_or_default();
    let mut separate_cell;
    let separator = if let Some(arg) = args.get(1) {
        separate_cell = arg.copy_cell()?;
        if state.count == 0 {
            state.first_separator_len = separate_cell.value_bytes(Encoding::Utf8)?;
            b""
        } else {
            separate_cell
                .value_text(Encoding::Utf8)?
                .unwrap_or_default()
        }
    } else {
        if state.count == 0 {
            state.first_separator_len = 1;
        }
        b","
    };
    if state.error.is_none() {
        let result = (|| {
            if state.count > 0 {
                state.append(separator, limit)?;
                state.add_separator(separator.len())?;
            }
            state.append(value, limit)
        })();
        if let Err(error) = result {
            state.error = Some(error);
            state.text = Vec::new();
        }
    }
    state.count += 1;
    Ok(())
}

fn group_concat_inverse(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    if args[0].is_null() {
        return Ok(());
    }
    let mut cell = args[0].copy_cell()?;
    let length = cell.value_text(Encoding::Utf8)?.map_or(0, <[u8]>::len);
    let state = aggregate_existing::<GroupConcatCtx>(ctx)?.ok_or_else(bad_state)?;
    state.count = state.count.checked_sub(1).ok_or_else(bad_state)?;
    let separator = if let Some(lengths) = &mut state.separator_lengths {
        lengths.pop_front().unwrap_or(0)
    } else {
        state.first_separator_len
    };
    let removed = length.saturating_add(separator).min(state.text.len());
    state.text.copy_within(removed.., 0);
    state.text.truncate(state.text.len() - removed);
    if state.count == 0 {
        state.separator_lengths = None;
    }
    Ok(())
}

fn group_concat_finalize(ctx: &mut Context<'_>) -> DbResult<()> {
    if let Some(state) = aggregate_existing::<GroupConcatCtx>(ctx)? {
        if let Some(error) = state.error.take() {
            return Err(error);
        }
        let bytes = std::mem::take(&mut state.text);
        check_length(ctx.result_length_limit(), bytes.len())?;
        text_result(ctx, bytes);
    }
    Ok(())
}

fn group_concat_value(ctx: &mut Context<'_>) -> DbResult<()> {
    let limit = ctx.result_length_limit();
    if let Some(state) = aggregate_existing::<GroupConcatCtx>(ctx)?.filter(|state| state.count > 0)
    {
        if let Some(error) = &state.error {
            return Err(error.clone());
        }
        check_length(limit, state.text.len())?;
        if state.text.is_empty() {
            state.text = Vec::new();
            state.allocation = 0;
        }
        let mut text = allocate(state.text.len())?;
        text.extend_from_slice(&state.text);
        text_result(ctx, text);
    }
    Ok(())
}

fn ceiling_func(ctx: &mut Context<'_>, args: &Args<'_>, rounding: fn(f64) -> f64) -> DbResult<()> {
    match numeric_type(args[0])? {
        Some(Numeric::Integer(value)) => integer_result(ctx, value),
        Some(Numeric::Real(value)) => real_result(ctx, rounding(value)),
        None => {}
    }
    Ok(())
}

fn log_func(ctx: &mut Context<'_>, args: &Args<'_>, unary: fn(f64) -> f64) -> DbResult<()> {
    let Some(first) = numeric_type(args[0])?
        .map(Numeric::real)
        .filter(|&value| value > 0.0)
    else {
        return Ok(());
    };
    let result = if let Some(second) = args.get(1) {
        let Some(second) = numeric_type(*second)?
            .map(Numeric::real)
            .filter(|&value| value > 0.0)
        else {
            return Ok(());
        };
        let denominator = first.ln();
        if denominator == 0.0 {
            return Ok(());
        }
        second.ln() / denominator
    } else {
        unary(first)
    };
    real_result(ctx, result);
    Ok(())
}

fn deg_to_rad(value: f64) -> f64 {
    value * (std::f64::consts::PI / 180.0)
}

fn rad_to_deg(value: f64) -> f64 {
    value * (180.0 / std::f64::consts::PI)
}

fn math1_func(ctx: &mut Context<'_>, args: &Args<'_>, operation: fn(f64) -> f64) -> DbResult<()> {
    if let Some(value) = numeric_type(args[0])? {
        real_result(ctx, operation(value.real()));
    }
    Ok(())
}

fn math2_func(
    ctx: &mut Context<'_>,
    args: &Args<'_>,
    operation: fn(f64, f64) -> f64,
) -> DbResult<()> {
    if let Some(left) = numeric_type(args[0])? {
        if let Some(right) = numeric_type(args[1])? {
            real_result(ctx, operation(left.real(), right.real()));
        }
    }
    Ok(())
}

fn pi_func(ctx: &mut Context<'_>, _: &Args<'_>) -> DbResult<()> {
    real_result(ctx, std::f64::consts::PI);
    Ok(())
}

fn sign_func(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    if let Some(value) = numeric_type(args[0])?.map(Numeric::real) {
        integer_result(ctx, i64::from(value > 0.0) - i64::from(value < 0.0));
    }
    Ok(())
}

#[derive(Default)]
struct Percentile {
    values: Vec<f64>,
    sorted: bool,
    keep_sorted: bool,
    fraction: Option<f64>,
}

#[derive(Clone, Copy)]
enum PercentileKind {
    Median,
    Percentile,
    Continuous,
    Discrete,
}

impl PercentileKind {
    fn name(self) -> &'static str {
        match self {
            Self::Median => "median",
            Self::Percentile => "percentile",
            Self::Continuous => "percentile_cont",
            Self::Discrete => "percentile_disc",
        }
    }

    fn max_fraction(self) -> f64 {
        if matches!(self, Self::Percentile) {
            100.0
        } else {
            1.0
        }
    }
}

fn percent_same_value(left: f64, right: f64) -> bool {
    (-0.001..=0.001).contains(&(left - right))
}

fn percent_error(kind: PercentileKind, reason: PercentileError) -> DbError {
    let name = kind.name();
    let message = match reason {
        PercentileError::FractionRange => format!(
            "the fraction argument to {name}() is not between 0.0 and {:.1}",
            kind.max_fraction()
        ),
        PercentileError::FractionChanged => {
            format!("the fraction argument to {name}() is not the same for all input rows")
        }
        PercentileError::NonNumeric => format!("input to {name}() is not numeric"),
        PercentileError::Infinite => format!("Inf input to {name}()"),
    };
    DbError::new(ResultCode::ERROR, message)
}

enum PercentileError {
    FractionRange,
    FractionChanged,
    NonNumeric,
    Infinite,
}

fn percent_binary_search(values: &[f64], key: f64) -> Result<usize, usize> {
    let (mut start, mut end) = (0, values.len());
    while start < end {
        let middle = start + (end - start - 1) / 2;
        if values[middle] < key {
            start = middle + 1;
        } else if values[middle] > key {
            end = middle;
        } else {
            return Ok(middle);
        }
    }
    Err(start)
}

fn percent_step(ctx: &mut Context<'_>, args: &Args<'_>, kind: PercentileKind) -> DbResult<()> {
    let fraction = if let Some(arg) = args.get(1) {
        numeric_type(*arg)?
            .map(|value| value.real() / kind.max_fraction())
            .filter(|fraction| (0.0..=1.0).contains(fraction))
            .ok_or_else(|| percent_error(kind, PercentileError::FractionRange))?
    } else {
        0.5
    };
    let state = aggregate_mut::<Percentile>(ctx)?;
    if let Some(previous) = state.fraction {
        if !percent_same_value(previous, fraction) {
            return Err(percent_error(kind, PercentileError::FractionChanged));
        }
    } else {
        state.fraction = Some(fraction);
    }
    let value = match storage_class(args[0])? {
        StorageClass::Null => return Ok(()),
        StorageClass::Integer | StorageClass::IntReal | StorageClass::Real => {
            args[0].copy_cell()?.real_value()?
        }
        _ => return Err(percent_error(kind, PercentileError::NonNumeric)),
    };
    if is_overflow(value) {
        return Err(percent_error(kind, PercentileError::Infinite));
    }
    let count = state.values.len();
    if count == state.values.capacity() {
        let allocation = count.saturating_mul(2).saturating_add(250);
        let result = if allocation > SQLITE_MAX_ALLOCATION_SIZE / size_of::<f64>() {
            Err(DbError::new(
                ResultCode::NOMEM,
                "percentile allocation failed",
            ))
        } else {
            state
                .values
                .try_reserve_exact(allocation - count)
                .map_err(DbError::from)
        };
        if let Err(error) = result {
            *state = Percentile::default();
            return Err(error);
        }
    }
    if count == 0 {
        state.sorted = true;
        state.values.push(value);
    } else if !state.sorted || value >= state.values[count - 1] {
        state.values.push(value);
    } else if state.keep_sorted {
        let index = percent_binary_search(&state.values, value).unwrap_or_else(|index| index);
        state.values.insert(index, value);
    } else {
        state.values.push(value);
        state.sorted = false;
    }
    Ok(())
}

// The final aggregate needs only two adjacent ranks. A window needs a fully
// sorted array for later binary searches, and the smaller partition recurses.
fn percent_sort(mut values: &mut [f64], mut rank: Option<usize>) {
    while values.len() > 1 {
        let last = values.len() - 1;
        if values[0] > values[last] {
            values.swap(0, last);
        }
        if last == 1 {
            return;
        }
        let middle = values.len() / 2;
        if values[0] > values[middle] {
            values.swap(0, middle);
        } else if values[middle] > values[last] {
            values.swap(middle, last);
        }
        if last == 2 {
            return;
        }
        let pivot = values[middle];
        let (mut low, mut index, mut high) = (1, 1, last);
        while index < high {
            if values[index] < pivot {
                if index > low {
                    values.swap(index, low);
                }
                low += 1;
                index += 1;
            } else if values[index] > pivot {
                high -= 1;
                while high > index && values[high] > pivot {
                    high -= 1;
                }
                values.swap(index, high);
            } else {
                index += 1;
            }
        }
        let (left, rest) = values.split_at_mut(low);
        let right = &mut rest[high - low..];
        if let Some(required) = rank {
            if required < low {
                values = left;
            } else {
                values = right;
                rank = Some(required.saturating_sub(high));
            }
        } else if low > middle {
            percent_sort(right, None);
            values = left;
        } else {
            percent_sort(left, None);
            values = right;
        }
    }
}

fn percent_inverse(ctx: &mut Context<'_>, args: &Args<'_>) -> DbResult<()> {
    let state = aggregate_mut::<Percentile>(ctx)?;
    let arg = args[0];
    if !matches!(
        storage_class(arg)?,
        StorageClass::Integer | StorageClass::IntReal | StorageClass::Real
    ) {
        return Ok(());
    }
    let value = arg.copy_cell()?.real_value()?;
    if is_overflow(value) {
        return Ok(());
    }
    if !state.sorted {
        percent_sort(&mut state.values, None);
        state.sorted = true;
    }
    state.keep_sorted = true;
    if let Ok(index) = percent_binary_search(&state.values, value) {
        state.values.remove(index);
    }
    Ok(())
}

fn percent_compute(ctx: &mut Context<'_>, kind: PercentileKind, finalize: bool) -> DbResult<()> {
    let Some(state) = aggregate_existing::<Percentile>(ctx)? else {
        return Ok(());
    };
    if state.values.capacity() == 0 {
        return Ok(());
    }
    let result = if let Some(last_index) = state.values.len().checked_sub(1) {
        let target = state.fraction.ok_or_else(bad_state)? * last_index as f64;
        let lower = target as usize;
        if !state.sorted {
            percent_sort(&mut state.values, finalize.then_some(lower));
            state.sorted = true;
        }
        let low = state.values[lower];
        let weight = target - lower as f64;
        if matches!(kind, PercentileKind::Discrete) || weight == 0.0 || lower == last_index {
            Some(low)
        } else {
            Some((1.0 - weight) * low + weight * state.values[lower + 1])
        }
    } else {
        None
    };
    if finalize {
        *state = Percentile::default();
    } else {
        state.keep_sorted = true;
    }
    if let Some(value) = result {
        real_result(ctx, value);
    }
    Ok(())
}

fn step_callback(
    body: impl Fn(&mut Context<'_>, &Args<'_>) -> DbResult<()> + Send + Sync + 'static,
) -> FunctionStep {
    Arc::new(move |ctx, args| {
        let result = body(ctx, args);
        report(ctx, result);
    })
}

fn final_callback(
    body: impl Fn(&mut Context<'_>) -> DbResult<()> + Send + Sync + 'static,
) -> FunctionFinal {
    Arc::new(move |ctx| {
        let result = body(ctx);
        report(ctx, result);
    })
}

fn scalar(
    name: &str,
    arity: i16,
    flavor: BuiltinFunction,
    body: impl Fn(&mut Context<'_>, &Args<'_>) -> DbResult<()> + Send + Sync + 'static,
) -> FuncDef {
    FuncDef::builtin(
        Arc::from(name.as_bytes()),
        arity,
        flavor,
        FunctionImplementation::Scalar(step_callback(body)),
    )
}

fn aggregate(
    name: &str,
    arity: i16,
    flavor: BuiltinFunction,
    step: FunctionStep,
    finalize: FunctionFinal,
    value: FunctionFinal,
    inverse: FunctionStep,
) -> FuncDef {
    FuncDef::builtin(
        Arc::from(name.as_bytes()),
        arity,
        flavor,
        FunctionImplementation::Aggregate {
            step,
            finalize,
            window: Some(WindowCallbacks { value, inverse }),
        },
    )
}

fn constant(needs_collation: bool, extra_flags: u32) -> BuiltinFunction {
    BuiltinFunction::Constant {
        needs_collation,
        extra_flags,
    }
}

fn like_definition(name: &str, arity: i16, info: CompareInfo) -> FuncDef {
    scalar(
        name,
        arity,
        BuiltinFunction::Like {
            flags: info.flags(),
        },
        move |ctx, args| like_func(ctx, args, info),
    )
}

/// Register the connection-local MATCH fallback used by virtual table overloads.
pub fn sqlite3_register_per_connection_builtin_functions(
    registry: &mut FunctionRegistry,
    builtins: &FuncDefHash,
) -> DbResult<()> {
    if matches!(
        registry.find_function(builtins, b"MATCH", 2, Encoding::Utf8, false),
        FunctionResolution::Callable(_)
    ) {
        return Ok(());
    }
    let definition = FuncDef {
        name: Arc::from(b"match".as_slice()),
        arity: 2,
        encoding: Encoding::Utf8,
        flags: 0,
        implementation: FunctionImplementation::Scalar(step_callback(|_, _| {
            Err(sql_error(
                "unable to use function MATCH in the requested context",
            ))
        })),
        destructor: None,
    };
    registry.create_func(
        builtins,
        definition,
        FunctionEncoding::One(Encoding::Utf8),
        false,
        false,
        || {},
    )
}

/// Replace both LIKE arities on one connection without mutating the shared table.
pub fn sqlite3_register_like_functions(
    registry: &mut FunctionRegistry,
    builtins: &FuncDefHash,
    case_sensitive: bool,
    active_statements: bool,
    prefer_builtin: bool,
    mut expire_statements: impl FnMut(),
) -> DbResult<()> {
    let info = if case_sensitive {
        LIKE_INFO_ALT
    } else {
        LIKE_INFO_NORM
    };
    for arity in [2, 3] {
        let mut def = like_definition("like", arity, info);
        def.flags = info.flags();
        registry.create_builtin_override(
            builtins,
            def,
            FunctionEncoding::One(Encoding::Utf8),
            active_statements,
            prefer_builtin,
            &mut expire_statements,
        )?;
    }
    Ok(())
}

/// LIKE/GLOB planner metadata derived from the resolved function, not its spelling
/// alone. For arity three, `escape_literal` must be the literal's dequoted bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LikeOptimization {
    pub wildcards: [u8; 4],
    pub no_case: bool,
}

pub fn sqlite3_is_like_function(
    definition: &FuncDef,
    escape_literal: Option<&[u8]>,
) -> Option<LikeOptimization> {
    if definition.flags & SQLITE_FUNC_LIKE == 0 {
        return None;
    }
    let info = if definition.name.eq_ignore_ascii_case(b"glob") {
        GLOB_INFO
    } else {
        LIKE_INFO_NORM
    };
    let escape = match definition.arity {
        2 => 0,
        3 => match escape_literal? {
            &[byte] if byte != 0 && byte != info.match_all && byte != info.match_one => byte,
            _ => return None,
        },
        _ => return None,
    };
    Some(LikeOptimization {
        wildcards: [info.match_all, info.match_one, info.match_set, escape],
        no_case: definition.flags & SQLITE_FUNC_CASE == 0,
    })
}

fn register_scalar_functions(registry: &mut FuncDefHash) -> DbResult<()> {
    use BuiltinFunction::{Date, Direct, Math, Volatile};
    let plain = constant(false, 0);
    let collating = constant(true, 0);
    let volatile = Volatile {
        needs_collation: false,
    };
    let scalars: &[(&str, i16, BuiltinFunction, ScalarFn)] = &[
        (
            "typeof",
            1,
            constant(false, SQLITE_FUNC_TYPEOF),
            typeof_func,
        ),
        (
            "subtype",
            1,
            constant(false, SQLITE_FUNC_TYPEOF | SQLITE_SUBTYPE),
            subtype_func,
        ),
        (
            "length",
            1,
            constant(false, SQLITE_FUNC_LENGTH),
            length_func,
        ),
        (
            "octet_length",
            1,
            constant(false, SQLITE_FUNC_BYTELEN),
            bytelength_func,
        ),
        ("instr", 2, plain, instr_func),
        ("printf", -1, plain, printf_func),
        ("format", -1, plain, printf_func),
        ("unicode", 1, plain, unicode_func),
        ("char", -1, plain, char_func),
        ("abs", 1, plain, abs_func),
        ("hex", 1, plain, hex_func),
        ("concat", -3, plain, concat_func),
        ("concat_ws", -4, plain, concatws_func),
        ("random", 0, volatile, random_func),
        ("randomblob", 1, volatile, random_blob),
        ("nullif", 2, collating, nullif_func),
        ("sqlite_version", 0, Date, |ctx, _| {
            text_slice(ctx, SQLITE_VERSION.as_bytes());
            Ok(())
        }),
        ("sqlite_source_id", 0, Date, |ctx, _| {
            text_slice(ctx, SQLITE_SOURCE_ID.as_bytes());
            Ok(())
        }),
        ("sqlite_compileoption_get", 1, Date, compileoption_get_func),
        (
            "sqlite_compileoption_used",
            1,
            Date,
            compileoption_used_func,
        ),
        ("sqlite_log", 2, Direct, errlog_func),
        ("unistr", 1, plain, unistr_func),
        ("quote", 1, plain, |ctx, args| quote_func(ctx, args, false)),
        ("unistr_quote", 1, plain, |ctx, args| {
            quote_func(ctx, args, true)
        }),
        ("last_insert_rowid", 0, volatile, |ctx, _| {
            let value = ctx.last_insert_rowid()?;
            integer_result(ctx, value);
            Ok(())
        }),
        ("changes", 0, volatile, |ctx, _| {
            let value = ctx.changes()?;
            integer_result(ctx, value);
            Ok(())
        }),
        ("total_changes", 0, volatile, |ctx, _| {
            let value = ctx.total_changes()?;
            integer_result(ctx, value);
            Ok(())
        }),
        ("replace", 3, plain, replace_func),
        ("zeroblob", 1, plain, zeroblob_func),
        ("pi", 0, Math, pi_func),
        ("sign", 1, plain, sign_func),
    ];
    for &(name, arity, flavor, body) in scalars {
        registry.insert(scalar(name, arity, flavor, body))?;
    }
    let overloads: &[(&str, BuiltinFunction, ScalarFn)] = &[
        ("load_extension", Direct, load_extension),
        ("round", plain, round_func),
        ("unhex", plain, unhex_func),
    ];
    for &(name, flavor, body) in overloads {
        for arity in [1, 2] {
            registry.insert(scalar(name, arity, flavor, body))?;
        }
    }
    for name in ["substr", "substring"] {
        for arity in [2, 3] {
            registry.insert(scalar(name, arity, plain, substr_func))?;
        }
    }
    for (name, left, right) in [
        ("ltrim", true, false),
        ("rtrim", false, true),
        ("trim", true, true),
    ] {
        for arity in [1, 2] {
            registry.insert(scalar(name, arity, plain, move |ctx, args| {
                trim_func(ctx, args, left, right)
            }))?;
        }
    }
    for (name, upper) in [("upper", true), ("lower", false)] {
        registry.insert(scalar(name, 1, plain, move |ctx, args| {
            change_case(ctx, args, upper)
        }))?;
    }
    for (name, max) in [("min", false), ("max", true)] {
        registry.insert(scalar(name, -3, collating, move |ctx, args| {
            minmax_func(ctx, args, max)
        }))?;
    }
    registry.insert(like_definition("glob", 2, GLOB_INFO))?;
    registry.insert(like_definition("like", 2, LIKE_INFO_NORM))?;
    registry.insert(like_definition("like", 3, LIKE_INFO_NORM))?;

    type Unary = fn(f64) -> f64;
    type Binary = fn(f64, f64) -> f64;
    for (name, rounding) in [
        ("ceil", f64::ceil as Unary),
        ("ceiling", f64::ceil),
        ("floor", f64::floor),
        ("trunc", f64::trunc),
    ] {
        registry.insert(scalar(name, 1, Math, move |ctx, args| {
            ceiling_func(ctx, args, rounding)
        }))?;
    }
    for (name, arity, log) in [
        ("ln", 1, f64::ln as Unary),
        ("log", 1, f64::log10),
        ("log10", 1, f64::log10),
        ("log2", 1, f64::log2),
        ("log", 2, f64::ln),
    ] {
        registry.insert(scalar(name, arity, plain, move |ctx, args| {
            log_func(ctx, args, log)
        }))?;
    }
    for (name, operation) in [
        ("exp", f64::exp as Unary),
        ("acos", f64::acos),
        ("asin", f64::asin),
        ("atan", f64::atan),
        ("cos", f64::cos),
        ("sin", f64::sin),
        ("tan", f64::tan),
        ("cosh", f64::cosh),
        ("sinh", f64::sinh),
        ("tanh", f64::tanh),
        ("acosh", f64::acosh),
        ("asinh", f64::asinh),
        ("atanh", f64::atanh),
        ("sqrt", f64::sqrt),
        ("radians", deg_to_rad),
        ("degrees", rad_to_deg),
    ] {
        registry.insert(scalar(name, 1, Math, move |ctx, args| {
            math1_func(ctx, args, operation)
        }))?;
    }
    for (name, operation) in [
        ("pow", f64::powf as Binary),
        ("power", f64::powf),
        ("mod", |a, b| a % b),
        ("atan2", f64::atan2),
    ] {
        registry.insert(scalar(name, 2, Math, move |ctx, args| {
            math2_func(ctx, args, operation)
        }))?;
    }
    Ok(())
}

fn register_aggregate_functions(registry: &mut FuncDefHash) -> DbResult<()> {
    let plain = |flags| BuiltinFunction::Aggregate {
        needs_collation: false,
        flags,
    };
    for (name, max) in [("min", false), ("max", true)] {
        registry.insert(aggregate(
            name,
            1,
            BuiltinFunction::Aggregate {
                needs_collation: true,
                flags: SQLITE_FUNC_MINMAX | SQLITE_FUNC_ANYORDER,
            },
            step_callback(move |ctx, args| minmax_step(ctx, args, max)),
            final_callback(|ctx| minmax_value_finalize(ctx, true)),
            final_callback(|ctx| minmax_value_finalize(ctx, false)),
            // Sliding frames use the compiler's indexed MIN/MAX path, not xInverse.
            step_callback(|_, _| {
                Err(DbError::new(
                    ResultCode::MISUSE,
                    "min/max inverse requires an indexed window",
                ))
            }),
        ))?;
    }
    let sums: &[(&str, FinalFn)] = &[
        ("sum", sum_finalize),
        ("total", total_finalize),
        ("avg", avg_finalize),
    ];
    for &(name, finalize) in sums {
        let finalize = final_callback(finalize);
        registry.insert(aggregate(
            name,
            1,
            plain(0),
            step_callback(sum_step),
            finalize.clone(),
            finalize,
            step_callback(sum_inverse),
        ))?;
    }
    for (arity, flags) in [
        (0, SQLITE_FUNC_COUNT | SQLITE_FUNC_ANYORDER),
        (1, SQLITE_FUNC_ANYORDER),
    ] {
        let finalize = final_callback(count_finalize);
        registry.insert(aggregate(
            "count",
            arity,
            plain(flags),
            step_callback(count_step),
            finalize.clone(),
            finalize,
            step_callback(count_inverse),
        ))?;
    }
    for (name, arity) in [("group_concat", 1), ("group_concat", 2), ("string_agg", 2)] {
        registry.insert(aggregate(
            name,
            arity,
            plain(0),
            step_callback(group_concat_step),
            final_callback(group_concat_finalize),
            final_callback(group_concat_value),
            step_callback(group_concat_inverse),
        ))?;
    }
    for (kind, arity) in [
        (PercentileKind::Median, 1),
        (PercentileKind::Percentile, 2),
        (PercentileKind::Continuous, 2),
        (PercentileKind::Discrete, 2),
    ] {
        registry.insert(aggregate(
            kind.name(),
            arity,
            // WAGGREGATE stores the public INNOCUOUS bit without flipping it.
            plain(SQLITE_SELFORDER1 | SQLITE_FUNC_UNSAFE),
            step_callback(move |ctx, args| percent_step(ctx, args, kind)),
            final_callback(move |ctx| percent_compute(ctx, kind, true)),
            final_callback(move |ctx| percent_compute(ctx, kind, false)),
            step_callback(percent_inverse),
        ))?;
    }
    Ok(())
}

fn register_inline_functions(registry: &mut FuncDefHash) -> DbResult<()> {
    use InlineFunction::*;
    for (name, arity, opcode, test, flags) in [
        ("implies_nonnull_row", 2, ImpliesNonnullRow, true, 0),
        ("expr_compare", 2, ExprCompare, true, 0),
        ("expr_implies_expr", 2, ExprImpliesExpr, true, 0),
        ("affinity", 1, Affinity, true, 0),
        ("unlikely", 1, Unlikely, false, SQLITE_FUNC_UNLIKELY),
        ("likelihood", 2, Unlikely, false, SQLITE_FUNC_UNLIKELY),
        ("likely", 1, Unlikely, false, SQLITE_FUNC_UNLIKELY),
        ("ifnull", 2, Coalesce, false, 0),
        ("coalesce", -4, Coalesce, false, 0),
        ("iif", -4, Iif, false, 0),
        ("if", -4, Iif, false, 0),
    ] {
        registry.insert(FuncDef::builtin(
            Arc::from(name.as_bytes()),
            arity,
            BuiltinFunction::Inline { test, flags },
            FunctionImplementation::Inline(opcode),
        ))?;
    }
    Ok(())
}

/// Populate the native built-in function table. The compiler/engine supplies
/// its own ALTER TABLE and specialized window function registrations.
pub fn sqlite3_register_builtin_functions(
    registry: &mut FuncDefHash,
    json_codec: Arc<dyn JsonCodec>,
) -> DbResult<()> {
    sqlite3_register_date_time_functions(registry)?;
    sqlite3_register_json_functions(registry, json_codec)?;
    register_scalar_functions(registry)?;
    register_aggregate_functions(registry)?;
    register_inline_functions(registry)
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{FuncDestructor, SQLITE_FUNC_CONSTANT, SQLITE_FUNC_DIRECT};
    use core::vdbemem::{FunctionHost, ScalarInvocation};
    use std::any::Any;

    fn builtins() -> FuncDefHash {
        let mut builtins = FuncDefHash::default();
        register_scalar_functions(&mut builtins).unwrap();
        register_aggregate_functions(&mut builtins).unwrap();
        register_inline_functions(&mut builtins).unwrap();
        builtins
    }

    fn resolve<'a>(
        builtins: &'a FuncDefHash,
        connection: &'a FunctionRegistry,
        name: &str,
        arity: i16,
    ) -> &'a FuncDef {
        connection
            .find_function(builtins, name.as_bytes(), arity, Encoding::Utf8, false)
            .callable()
            .unwrap()
    }

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    fn cells(values: &[Value]) -> Vec<Mem<'static>> {
        values
            .iter()
            .cloned()
            .map(|value| Mem::from_value(value, ValueSettings::default()))
            .collect()
    }

    fn callback_args<'a>(cells: &'a [Mem<'_>]) -> Vec<FunctionValue<'a>> {
        cells.iter().map(Mem::callback_value).collect()
    }

    fn invoke(builtins: &FuncDefHash, name: &str, values: &[Value]) -> DbResult<Value> {
        let registry = FunctionRegistry::default();
        let function = resolve(builtins, &registry, name, values.len() as i16);
        let mut out = Mem::new(ValueSettings::default());
        out.call_scalar(function, &callback_args(&cells(values)), None)?;
        out.into_value()
    }

    #[test]
    fn lengths_search_and_slices_distinguish_text_from_blob_and_nul() {
        let builtins = builtins();
        let int = Value::Integer;
        let text_value = text(b"a\xc3\xa9\0z");
        let blob = Value::Blob(b"a\xc3\xa9\0z".to_vec());
        assert_eq!(
            invoke(&builtins, "length", std::slice::from_ref(&text_value)).unwrap(),
            int(2)
        );
        assert_eq!(
            invoke(&builtins, "octet_length", std::slice::from_ref(&text_value)).unwrap(),
            int(5)
        );
        assert_eq!(
            invoke(&builtins, "instr", &[text_value.clone(), text(b"z")]).unwrap(),
            int(4)
        );
        assert_eq!(
            invoke(&builtins, "instr", &[blob.clone(), Value::Blob(vec![b'z'])]).unwrap(),
            int(5)
        );
        assert_eq!(
            invoke(&builtins, "substring", &[text_value, int(0), int(2)]).unwrap(),
            text(b"a")
        );
        assert_eq!(
            invoke(&builtins, "substr", &[blob, int(-1), int(-2)]).unwrap(),
            Value::Blob(vec![0xa9, 0])
        );
        assert_eq!(
            invoke(&builtins, "substr", &[text(b"abc"), int(i64::MIN), int(2)]).unwrap(),
            text(b"")
        );
        assert_eq!(
            invoke(&builtins, "length", &[Value::ZeroBlob(100_000_000)]).unwrap(),
            int(100_000_000)
        );

        let connection = FunctionRegistry::default();
        let octets = resolve(&builtins, &connection, "octet_length", 1);
        let mut out = Mem::with_connection_encoding(ValueSettings::default(), Encoding::Utf16Le);
        out.call_scalar(octets, &callback_args(&cells(&[int(123)])), None)
            .unwrap();
        assert_eq!(out.int_value(), 6);
        let utf16 = Value::Text {
            bytes: b"a\0\0\0b\0".to_vec(),
            encoding: Encoding::Utf16Le,
        };
        assert_eq!(invoke(&builtins, "octet_length", &[utf16]).unwrap(), int(6));
    }

    #[test]
    fn formatting_quoting_and_escapes_preserve_sqlite_bytes() {
        let builtins = builtins();
        assert_eq!(
            invoke(
                &builtins,
                "format",
                &[
                    text(b"%04d:%Q:%!s"),
                    Value::Integer(3),
                    text(b"O'Reilly"),
                    text(b"\xff")
                ]
            )
            .unwrap(),
            text(b"0003:'O''Reilly':\xff")
        );
        assert_eq!(
            invoke(&builtins, "quote", &[text(b"x'y\0z")]).unwrap(),
            text(b"'x''y'")
        );
        assert_eq!(
            invoke(&builtins, "quote", &[Value::ZeroBlob(2)]).unwrap(),
            text(b"X'0000'")
        );
        assert_eq!(
            invoke(&builtins, "quote", &[Value::Real(f64::INFINITY)]).unwrap(),
            text(b"9.0e+999")
        );
        assert_eq!(
            invoke(&builtins, "unistr_quote", &[text(b"\x01\\'")]).unwrap(),
            text(br"unistr('\u0001\\''')")
        );
        assert_eq!(
            invoke(
                &builtins,
                "unistr",
                &[text(br"\0041\u0000\+000042\U0001F600\\")]
            )
            .unwrap(),
            text(b"A\0B\xf0\x9f\x98\x80\\")
        );
        let error = invoke(&builtins, "unistr", &[text(br"\u00")]).unwrap_err();
        assert_eq!(error.message_bytes(), b"invalid Unicode escape");
        assert_eq!(
            invoke(
                &builtins,
                "char",
                &[Value::Null, Value::Integer(0xd800), Value::Integer(-1)]
            )
            .unwrap(),
            text(b"\0\xed\xa0\x80\xef\xbf\xbd")
        );
        assert_eq!(invoke(&builtins, "hex", &[Value::Null]).unwrap(), text(b""));
    }

    #[test]
    fn unicode_sign_extends_permissively_decoded_text() {
        let builtins = builtins();
        assert_eq!(
            invoke(&builtins, "unicode", &[text(b"\xf0\x9f\x98\x80")]).unwrap(),
            Value::Integer(0x1f600)
        );
        assert_eq!(
            invoke(&builtins, "unicode", &[text(b"\xdf\xbf\xbf\xbf\xbf\xbf")]).unwrap(),
            Value::Integer(-1)
        );
    }

    #[test]
    fn blob_quoting_charges_extra_byte_against_length_limit() {
        let builtins = builtins();
        let conn = FunctionRegistry::default();
        let blob = cells(&[Value::Blob(vec![0xab; 64])]);
        let args = callback_args(&blob);
        let expected = text(format!("X'{}'", "AB".repeat(64)).as_bytes());
        for name in ["quote", "unistr_quote"] {
            let function = resolve(&builtins, &conn, name, 1);
            let mut out = Mem::new(ValueSettings {
                length_limit: 132,
                ..Default::default()
            });
            let error = out.call_scalar(function, &args, None).unwrap_err();
            assert_eq!(error.code, ResultCode::TOOBIG, "{name}");

            let mut out = Mem::new(ValueSettings {
                length_limit: 133,
                ..Default::default()
            });
            out.call_scalar(function, &args, None).unwrap();
            assert_eq!(out.into_value().unwrap(), expected, "{name}");
        }
    }

    #[test]
    fn text_composition_and_length_errors() {
        let builtins = builtins();
        assert_eq!(
            invoke(
                &builtins,
                "concat_ws",
                &[text(b"\0:"), text(b"A"), Value::Null, text(b""), text(b"B")]
            )
            .unwrap(),
            text(b"A\0:\0:B")
        );
        assert_eq!(
            invoke(
                &builtins,
                "replace",
                &[text(b"a\0a"), text(b"a"), text(b"zz")]
            )
            .unwrap(),
            text(b"zz\0zz")
        );
        assert_eq!(
            invoke(
                &builtins,
                "replace",
                &[text(b"a"), text(b"\0x"), Value::Null]
            )
            .unwrap(),
            text(b"a")
        );
        assert_eq!(
            invoke(
                &builtins,
                "trim",
                &[text(b"\xc3\xa9~a~\xc3\xa9"), text(b"~\xc3\xa9")]
            )
            .unwrap(),
            text(b"a")
        );
        assert_eq!(
            invoke(
                &builtins,
                "unhex",
                &[text(b"AB\xc3\xa9CD"), text(b"\xc3\xa9")]
            )
            .unwrap(),
            Value::Blob(vec![0xab, 0xcd])
        );
        assert_eq!(
            invoke(&builtins, "unhex", &[text(b"A BCD"), text(b" ")]).unwrap(),
            Value::Null
        );
        let conn = FunctionRegistry::default();
        let mut out = Mem::new(ValueSettings {
            length_limit: 3,
            ..Default::default()
        });
        let upper = resolve(&builtins, &conn, "upper", 1);
        let error = out
            .call_scalar(upper, &callback_args(&cells(&[text(b"abc")])), None)
            .unwrap_err();
        assert_eq!(error.code, ResultCode::TOOBIG);
        let concat = resolve(&builtins, &conn, "concat", 1);
        out.call_scalar(concat, &callback_args(&cells(&[text(b"abc")])), None)
            .unwrap();
        assert_eq!(out.into_value().unwrap(), text(b"abc"));
    }

    #[test]
    fn native_matching_reports_mismatch_classes_and_sql_escape_rules() {
        let glob = |pattern: &[u8], input: &[u8]| sqlite3_strglob(Some(pattern), Some(input));
        assert_eq!(glob(b"*[^]a-c]?", b"abZx"), 0);
        assert_eq!(glob(b"[z-a]", b"b"), 1);
        assert_eq!(glob(b"*x[y", b"xzxxx"), 2);
        assert_eq!(glob(b"*a*b", b"axxbxx"), 2);
        assert_eq!(glob(b"\xc3\xa9?", b"\xc3\xa9\xe2\x82\xac\0x"), 0);
        assert_eq!(sqlite3_strlike(None, None, 0), 0);
        assert_eq!(sqlite3_strlike(Some(b"_"), Some(b""), 0), 1);
        let mut deep = b"*a".repeat(20_000);
        deep.push(b'*');
        assert_eq!(glob(&deep, &vec![b'a'; 20_000]), 0);
        let builtins = builtins();
        assert_eq!(
            invoke(&builtins, "like", &[text(b"%%"), text(b"%"), text(b"%")]).unwrap(),
            Value::Integer(1)
        );
        assert_eq!(
            invoke(&builtins, "like", &[text(b"_%"), text(b"_abc"), text(b"_")]).unwrap(),
            Value::Integer(0)
        );
        assert_eq!(
            invoke(
                &builtins,
                "like",
                &[text(b"\xc3\xa9_"), text(b"_"), text(b"\xc3\xa9")]
            )
            .unwrap(),
            Value::Integer(1)
        );
        assert_eq!(
            invoke(&builtins, "like", &[text(b"a"), Value::Blob(vec![b'A'])]).unwrap(),
            Value::Integer(1)
        );
        assert_eq!(
            invoke(&builtins, "like", &[Value::Null, Value::Null, text(b"xx")])
                .unwrap_err()
                .message_bytes(),
            b"ESCAPE expression must be a single character"
        );
    }

    #[test]
    fn registration_preserves_arity_flags_and_connection_overrides() {
        let builtins = builtins();
        let mut conn = FunctionRegistry::default();
        let global_conn = FunctionRegistry::default();
        let global = resolve(&builtins, &global_conn, "like", 3);
        assert_eq!(
            sqlite3_is_like_function(global, Some(b"!")),
            Some(LikeOptimization {
                wildcards: [b'%', b'_', 0, b'!'],
                no_case: true
            })
        );
        assert!(sqlite3_is_like_function(global, Some(b"%")).is_none());
        assert!(sqlite3_is_like_function(global, Some(b"\xc3\xa9")).is_none());
        assert!(sqlite3_is_like_function(global, None).is_none());
        assert_eq!(
            resolve(&builtins, &conn, "load_extension", 1).flags & SQLITE_FUNC_DIRECT,
            SQLITE_FUNC_DIRECT
        );
        assert!(matches!(
            resolve(&builtins, &conn, "iif", 2).implementation,
            FunctionImplementation::Inline(InlineFunction::Iif)
        ));
        assert!(matches!(
            conn.find_function(&builtins, b"concat", 0, Encoding::Utf8, false),
            FunctionResolution::Missing
        ));
        assert!(matches!(
            resolve(&builtins, &conn, "min", 2).implementation,
            FunctionImplementation::Scalar(_)
        ));

        let mut expired = 0;
        assert_eq!(
            sqlite3_register_like_functions(&mut conn, &builtins, true, true, false, || expired +=
                1)
            .unwrap_err()
            .code,
            ResultCode::BUSY
        );
        assert_eq!(expired, 0);
        sqlite3_register_like_functions(&mut conn, &builtins, true, false, false, || expired += 1)
            .unwrap();
        assert_eq!(expired, 2);
        let overridden = resolve(&builtins, &conn, "like", 3);
        assert_eq!(overridden.flags & SQLITE_FUNC_CONSTANT, 0);
        assert!(
            !sqlite3_is_like_function(overridden, Some(b"\\"))
                .unwrap()
                .no_case
        );
        assert!(
            sqlite3_is_like_function(global, Some(b"\\"))
                .unwrap()
                .no_case
        );
        let mut out = Mem::new(ValueSettings::default());
        let input = cells(&[text(b"a"), text(b"A"), text(b"\\")]);
        out.call_scalar(overridden, &callback_args(&input), None)
            .unwrap();
        assert_eq!(out.int_value(), 0);
        out.call_scalar(global, &callback_args(&input), None)
            .unwrap();
        assert_eq!(out.int_value(), 1);

        sqlite3_register_per_connection_builtin_functions(&mut conn, &builtins).unwrap();
        sqlite3_register_per_connection_builtin_functions(&mut conn, &builtins).unwrap();
        let fallback = resolve(&builtins, &conn, "match", 2);
        assert_eq!(
            out.call_scalar(fallback, &callback_args(&input[..2]), None)
                .unwrap_err()
                .message_bytes(),
            b"unable to use function MATCH in the requested context"
        );
    }

    #[test]
    fn match_registration_restores_disabled_fallback() {
        let builtins = builtins();
        let mut conn = FunctionRegistry::default();
        sqlite3_register_per_connection_builtin_functions(&mut conn, &builtins).unwrap();
        conn.create_func(
            &builtins,
            FuncDef::disabled(Arc::from(b"match".as_slice()), 2, Encoding::Utf8),
            FunctionEncoding::One(Encoding::Utf8),
            false,
            false,
            || {},
        )
        .unwrap();
        assert!(matches!(
            conn.find_function(&builtins, b"MATCH", 2, Encoding::Utf8, false),
            FunctionResolution::Disabled(_)
        ));

        sqlite3_register_per_connection_builtin_functions(&mut conn, &builtins).unwrap();
        let fallback = resolve(&builtins, &conn, "MATCH", 2);
        let mut out = Mem::new(ValueSettings::default());
        let input = cells(&[text(b"a"), text(b"b")]);
        let error = out
            .call_scalar(fallback, &callback_args(&input), None)
            .unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"unable to use function MATCH in the requested context"
        );
    }

    #[derive(Default)]
    struct Host {
        allow_extension: bool,
        loaded: Option<(Vec<u8>, Option<Vec<u8>>)>,
    }

    impl FunctionHost for Host {
        fn like_pattern_length_limit(&self) -> usize {
            3
        }

        fn random_bytes(&mut self, output: &mut [u8]) -> DbResult<()> {
            if output.len() == 8 {
                output.copy_from_slice(&i64::MIN.to_ne_bytes());
            } else {
                output.fill(0x63);
            }
            Ok(())
        }

        fn last_insert_rowid(&self) -> DbResult<i64> {
            Ok(i64::MAX)
        }
        fn changes(&self) -> DbResult<i64> {
            Ok(3)
        }
        fn total_changes(&self) -> DbResult<i64> {
            Ok(4_294_967_296)
        }
        fn extension_loading_allowed(&self) -> bool {
            self.allow_extension
        }

        fn load_extension(&mut self, path: &[u8], entry: Option<&[u8]>) -> DbResult<()> {
            self.loaded = Some((path.to_vec(), entry.map(<[u8]>::to_vec)));
            Ok(())
        }
    }

    #[test]
    fn connection_sensitive_callbacks_delegate_to_live_host() {
        let builtins = builtins();
        let registry = FunctionRegistry::default();
        let mut host = Host::default();
        let call = |host: &mut Host, name: &str, values: &[Value]| {
            let function = resolve(&builtins, &registry, name, values.len() as i16);
            let mut out = Mem::new(ValueSettings::default());
            out.call_scalar_with_host(
                function,
                &callback_args(&cells(values)),
                None,
                ScalarInvocation::default(),
                host,
            )?;
            out.into_value()
        };
        assert_eq!(call(&mut host, "random", &[]).unwrap(), Value::Integer(0));
        assert_eq!(
            call(&mut host, "randomblob", &[Value::Integer(-1)]).unwrap(),
            Value::Blob(vec![0x63])
        );
        assert_eq!(
            call(&mut host, "last_insert_rowid", &[]).unwrap(),
            Value::Integer(i64::MAX)
        );
        assert_eq!(
            call(&mut host, "total_changes", &[]).unwrap(),
            Value::Integer(4_294_967_296)
        );
        assert_eq!(
            call(&mut host, "like", &[text(b"a\0xx"), Value::Null])
                .unwrap_err()
                .message_bytes(),
            b"LIKE or GLOB pattern too complex"
        );
        let arguments = [text(b"extension\0ignored"), text(b"entry\0ignored")];
        assert_eq!(
            call(&mut host, "load_extension", &arguments)
                .unwrap_err()
                .message_bytes(),
            b"not authorized"
        );
        assert!(host.loaded.is_none());
        host.allow_extension = true;
        assert_eq!(
            call(&mut host, "load_extension", &arguments).unwrap(),
            Value::Null
        );
        assert_eq!(
            host.loaded,
            Some((b"extension".to_vec(), Some(b"entry".to_vec())))
        );
    }

    #[test]
    fn numeric_functions_use_sqlite_conversion_and_domain_rules() {
        let builtins = builtins();
        assert_eq!(
            invoke(&builtins, "ceil", &[text(b"4")]).unwrap(),
            Value::Integer(4)
        );
        assert_eq!(
            invoke(&builtins, "ceil", &[text(b"4.0")]).unwrap(),
            Value::Real(4.0)
        );
        assert_eq!(
            invoke(&builtins, "sign", &[Value::Blob(b"2".to_vec())]).unwrap(),
            Value::Null
        );
        assert_eq!(
            invoke(&builtins, "abs", &[text(b"-6x")]).unwrap(),
            Value::Real(6.0)
        );
        assert_eq!(
            invoke(&builtins, "abs", &[Value::Integer(i64::MIN)])
                .unwrap_err()
                .message_bytes(),
            b"integer overflow"
        );
        assert_eq!(
            invoke(&builtins, "round", &[Value::Real(-2.5)]).unwrap(),
            Value::Real(-3.0)
        );
        assert_eq!(
            invoke(&builtins, "log", &[Value::Integer(1), Value::Integer(100)]).unwrap(),
            Value::Null
        );
        assert_eq!(
            invoke(&builtins, "sqrt", &[Value::Integer(-1)]).unwrap(),
            Value::Null
        );
        assert_eq!(
            invoke(&builtins, "mod", &[Value::Integer(-7), Value::Integer(4)]).unwrap(),
            Value::Real(-3.0)
        );
        for (name, value, expected) in [
            (
                "asinh",
                -1e300_f64,
                -(1e300_f64.ln() + std::f64::consts::LN_2),
            ),
            ("acosh", 1e300, 1e300_f64.ln() + std::f64::consts::LN_2),
            ("atanh", 1e-300, 1e-300),
        ] {
            let Value::Real(result) = invoke(&builtins, name, &[Value::Real(value)]).unwrap()
            else {
                panic!("expected finite {name} result")
            };
            assert!(
                (result / expected - 1.0).abs() < 1e-14,
                "{name}({value}) = {result}"
            );
        }
        assert_eq!(
            invoke(
                &builtins,
                "sqlite_compileoption_used",
                &[text(b"sqlite_enable_percentile")]
            )
            .unwrap(),
            Value::Integer(1)
        );
        assert_eq!(
            invoke(
                &builtins,
                "sqlite_compileoption_used",
                &[text(b"ENABLE_PERCENT")]
            )
            .unwrap(),
            Value::Integer(0)
        );
    }

    #[derive(Default)]
    struct WindowContext {
        state: Option<Box<dyn Any + Send>>,
        output: Option<Value>,
        error: Option<DbError>,
        length_limit: Option<usize>,
    }

    impl FunctionContext for WindowContext {
        fn result_length_limit(&self) -> usize {
            self.length_limit
                .unwrap_or(core::sqlitelimit::SQLITE_MAX_LENGTH as usize)
        }

        fn set_result(&mut self, value: Value) {
            self.output = Some(value);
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
            _: Box<dyn Any + Send + Sync>,
            _: &[u8],
            _: Option<FuncDestructor>,
        ) {
            panic!("unexpected pointer result");
        }
        fn set_result_subtype(&mut self, _: u8) {
            panic!("unexpected subtype");
        }
        fn argument_subtype(&self, _: usize) -> Option<u8> {
            None
        }
        fn set_error(&mut self, error: DbError) {
            self.error = Some(error);
        }
        fn set_error_nomem(&mut self) {
            self.error = Some(DbError::new(ResultCode::NOMEM, "out of memory"));
        }
        fn aggregate_state(&mut self) -> &mut Option<Box<dyn Any + Send>> {
            &mut self.state
        }
        fn collation(&self) -> Option<ResolvedCollation<'_>> {
            None
        }
    }

    impl WindowContext {
        fn run(&mut self, callback: &FunctionStep, args: &[Value]) -> DbResult<()> {
            callback(self, &callback_args(&cells(args)));
            self.error.take().map_or(Ok(()), Err)
        }

        fn read(&mut self, callback: &FunctionFinal) -> DbResult<Value> {
            self.output = None;
            callback(self);
            self.error
                .take()
                .map_or_else(|| Ok(self.output.take().unwrap_or(Value::Null)), Err)
        }
    }

    #[test]
    fn group_concat_length_limit_applies_differently_to_growth_and_publication() {
        let builtins = builtins();
        let def = builtins
            .overloads(b"group_concat")
            .find(|def| def.arity == 1)
            .unwrap();
        let (step, finalize, window) = callbacks(def);
        let full = [b'x'; 65];
        let mut with_comma = full;
        with_comma[64] = b',';
        for compute in [finalize, &window.value] {
            for (limit, rows, expected) in [
                (65, &[&full[..64], b""][..], Ok(text(&with_comma))),
                (65, &[&full[..]][..], Err(ResultCode::TOOBIG)),
                (65, &[&full[..64], b"y"][..], Err(ResultCode::TOOBIG)),
                (65, &[b"x", &full[..63]][..], Err(ResultCode::TOOBIG)),
                (
                    100,
                    &[&full[..64], &full[..35]][..],
                    Err(ResultCode::TOOBIG),
                ),
                (
                    128,
                    &[&full[..64], &full[..63]][..],
                    Err(ResultCode::TOOBIG),
                ),
            ] {
                let mut ctx = WindowContext {
                    length_limit: Some(limit),
                    ..WindowContext::default()
                };
                for row in rows {
                    ctx.run(step, &[text(row)]).unwrap();
                }
                assert_eq!(ctx.read(compute).map_err(|err| err.code), expected);
            }
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn group_concat_uses_darwin_small_allocation_capacity_before_checking_growth() {
        let builtins = builtins();
        let def = builtins
            .overloads(b"group_concat")
            .find(|def| def.arity == 1)
            .unwrap();
        let (step, finalize, window) = callbacks(def);
        let mut expected = vec![b'x'; 1024];
        expected.push(b',');
        expected.extend_from_slice(&[b'y'; 15]);
        for compute in [finalize, &window.value] {
            let mut ctx = WindowContext {
                length_limit: Some(expected.len()),
                ..WindowContext::default()
            };
            ctx.run(step, &[text(&expected[..1024])]).unwrap();
            ctx.run(step, &[text(&expected[1025..])]).unwrap();
            assert_eq!(ctx.read(compute).unwrap(), text(&expected));
        }
    }

    #[test]
    fn group_concat_empty_window_value_releases_accumulator_capacity() {
        let builtins = builtins();
        let registry = FunctionRegistry::default();
        let (step, _, window) = callbacks(resolve(&builtins, &registry, "group_concat", 1));
        let mut ctx = WindowContext {
            length_limit: Some(65),
            ..WindowContext::default()
        };
        let full = [text(&[b'x'; 64])];
        ctx.run(step, &full).unwrap();
        ctx.run(step, &[text(b"")]).unwrap();
        ctx.run(&window.inverse, &full).unwrap();
        assert_eq!(ctx.read(&window.value).unwrap(), text(b""));
        ctx.run(step, &full).unwrap();
        assert_eq!(
            ctx.read(&window.value).unwrap_err().code,
            ResultCode::TOOBIG
        );
    }

    fn callbacks(function: &FuncDef) -> (&FunctionStep, &FunctionFinal, &WindowCallbacks) {
        let FunctionImplementation::Aggregate {
            step,
            finalize,
            window: Some(window),
        } = &function.implementation
        else {
            panic!("expected window callbacks")
        };
        (step, finalize, window)
    }

    #[test]
    fn count_distinguishes_star_from_null_values_and_inverts_only_counted_rows() {
        let builtins = builtins();
        let registry = FunctionRegistry::default();
        let (step, finalize, window) = callbacks(resolve(&builtins, &registry, "count", 0));
        let mut ctx = WindowContext::default();
        assert_eq!(ctx.read(finalize).unwrap(), Value::Integer(0));
        ctx.run(step, &[]).unwrap();
        ctx.run(step, &[]).unwrap();
        ctx.run(&window.inverse, &[]).unwrap();
        assert_eq!(ctx.read(finalize).unwrap(), Value::Integer(1));

        let (step, finalize, window) = callbacks(resolve(&builtins, &registry, "count", 1));
        let mut ctx = WindowContext::default();
        ctx.run(step, &[Value::Null]).unwrap();
        ctx.run(step, &[text(b"")]).unwrap();
        ctx.run(&window.inverse, &[Value::Null]).unwrap();
        assert_eq!(ctx.read(finalize).unwrap(), Value::Integer(1));
    }

    #[test]
    fn sum_retains_precision_and_recovers_from_transient_window_overflow() {
        let builtins = builtins();
        let conn = FunctionRegistry::default();
        let (step, finalize, window) = callbacks(resolve(&builtins, &conn, "sum", 1));
        let mut ctx = WindowContext::default();
        assert_eq!(ctx.read(finalize).unwrap(), Value::Null);
        for value in [
            Value::Real(1e16),
            Value::Integer(1),
            Value::Real(-1e16),
            Value::Null,
        ] {
            ctx.run(step, &[value]).unwrap();
        }
        assert_eq!(ctx.read(finalize).unwrap(), Value::Real(1.0));
        let mut ctx = WindowContext::default();
        ctx.run(step, &[Value::Integer(i64::MAX)]).unwrap();
        ctx.run(step, &[Value::Integer(1)]).unwrap();
        assert_eq!(
            ctx.read(&window.value).unwrap_err().message_bytes(),
            b"integer overflow"
        );
        ctx.run(&window.inverse, &[Value::Integer(i64::MAX)])
            .unwrap();
        assert_eq!(ctx.read(&window.value).unwrap(), Value::Integer(1));
        ctx.run(step, &[text(b"2.0")]).unwrap();
        assert_eq!(ctx.read(finalize).unwrap(), Value::Real(3.0));
        let mut ctx = WindowContext::default();
        for value in [f64::INFINITY, f64::NEG_INFINITY] {
            ctx.run(step, &[Value::Real(value)]).unwrap();
        }
        assert_eq!(ctx.read(finalize).unwrap(), Value::Null);
    }

    #[test]
    fn min_max_collation_selects_ties_and_preserves_the_aggregate_skip_signal() {
        let builtins = builtins();
        let registry = FunctionRegistry::default();
        let compare = |a: &[u8], b: &[u8]| {
            a.iter()
                .map(u8::to_ascii_lowercase)
                .cmp(b.iter().map(u8::to_ascii_lowercase))
        };
        let collation = ResolvedCollation {
            name: b"NOCASE",
            encoding: Encoding::Utf8,
            aligned: false,
            compare: &compare,
        };
        let mut out = Mem::new(ValueSettings::default());
        let mut input = cells(&[text(b"A"), text(b"a"), Value::Null]);
        input[0].set_subtype(Some(1));
        input[1].set_subtype(Some(2));
        let args = callback_args(&input);
        out.call_scalar(
            resolve(&builtins, &registry, "min", 2),
            &args[..2],
            Some(collation),
        )
        .unwrap();
        assert_eq!(out.subtype(), Some(2));
        out.call_scalar(
            resolve(&builtins, &registry, "max", 2),
            &args[..2],
            Some(collation),
        )
        .unwrap();
        assert_eq!(out.subtype(), Some(1));
        out.call_scalar(
            resolve(&builtins, &registry, "nullif", 2),
            &args[..2],
            Some(collation),
        )
        .unwrap();
        assert!(out.is_null());
        assert_eq!(
            invoke(
                &builtins,
                "max",
                &[
                    Value::Real(9_007_199_254_740_992.0),
                    Value::IntReal(9_007_199_254_740_993)
                ]
            )
            .unwrap(),
            Value::IntReal(9_007_199_254_740_993)
        );
        let min = resolve(&builtins, &registry, "min", 1);
        for (index, skip) in [(2, false), (0, false), (1, true), (2, true)] {
            let step = out.call_aggregate_step(min, &args[index..=index], Some(collation), None);
            step.result.unwrap();
            assert_eq!(step.skip_accumulator_load, skip);
        }
        let mut window_value = Mem::new(ValueSettings::default());
        out.agg_value(&mut window_value, min).unwrap();
        assert_eq!(window_value.subtype(), Some(1));
        out.finalize(min).unwrap();
        assert_eq!(out.into_value().unwrap(), text(b"A"));
    }

    #[test]
    fn group_concat_window_removes_the_original_following_separator() {
        let builtins = builtins();
        let registry = FunctionRegistry::default();
        let (step, finalize, window) = callbacks(resolve(&builtins, &registry, "string_agg", 2));
        let mut ctx = WindowContext::default();
        for (value, separator) in [
            (text(b"A"), text(b"ignored")),
            (Value::Null, text(b"skipped")),
            (text(b"B"), text(b"::")),
            (text(b"C"), Value::Null),
        ] {
            ctx.run(step, &[value, separator]).unwrap();
        }
        assert_eq!(ctx.read(&window.value).unwrap(), text(b"A::BC"));
        ctx.run(&window.inverse, &[text(b"A"), text(b"ignored")])
            .unwrap();
        assert_eq!(ctx.read(&window.value).unwrap(), text(b"BC"));
        ctx.run(&window.inverse, &[text(b"B"), text(b"::")])
            .unwrap();
        ctx.run(&window.inverse, &[text(b"C"), Value::Null])
            .unwrap();
        assert_eq!(ctx.read(&window.value).unwrap(), Value::Null);
        ctx.run(step, &[text(b""), text(b"unused")]).unwrap();
        assert_eq!(ctx.read(&window.value).unwrap(), text(b""));
        ctx.run(step, &[text(b"Z"), text(b"!")]).unwrap();
        assert_eq!(ctx.read(finalize).unwrap(), text(b"!Z"));
    }

    #[test]
    fn percentile_interpolates_or_selects_lower_rank_and_updates_windows() {
        let builtins = builtins();
        let registry = FunctionRegistry::default();
        for (name, expected) in [("percentile", 15.0), ("percentile_disc", 10.0)] {
            let (step, finalize, _) = callbacks(resolve(&builtins, &registry, name, 2));
            let mut ctx = WindowContext::default();
            let fraction = if name == "percentile" { 50.0 } else { 0.5 };
            for value in [20, 30, 0, 10, 20, 5] {
                ctx.run(step, &[Value::Integer(value), Value::Real(fraction)])
                    .unwrap();
            }
            assert_eq!(ctx.read(finalize).unwrap(), Value::Real(expected));
        }
        let (step, _, window) = callbacks(resolve(&builtins, &registry, "median", 1));
        let mut ctx = WindowContext::default();
        for value in [9, 2, 2, 4] {
            ctx.run(step, &[Value::Integer(value)]).unwrap();
        }
        assert_eq!(ctx.read(&window.value).unwrap(), Value::Real(3.0));
        ctx.run(&window.inverse, &[Value::Integer(2)]).unwrap();
        ctx.run(step, &[Value::Integer(1)]).unwrap();
        assert_eq!(ctx.read(&window.value).unwrap(), Value::Real(3.0));
        assert_eq!(
            ctx.run(step, &[Value::Real(f64::INFINITY)])
                .unwrap_err()
                .message_bytes(),
            b"Inf input to median()"
        );
        assert_eq!(
            ctx.run(step, &[text(b"1")]).unwrap_err().message_bytes(),
            b"input to median() is not numeric"
        );

        let (step, _, _) = callbacks(resolve(&builtins, &registry, "percentile_cont", 2));
        let mut ctx = WindowContext::default();
        ctx.run(step, &[Value::Null, text(b"0.5")]).unwrap();
        assert_eq!(
            ctx.run(step, &[Value::Null, Value::Real(0.51)])
                .unwrap_err()
                .message_bytes(),
            b"the fraction argument to percentile_cont() is not the same for all input rows"
        );
        assert_eq!(
            ctx.run(step, &[Value::Null, Value::Real(2.0)])
                .unwrap_err()
                .message_bytes(),
            b"the fraction argument to percentile_cont() is not between 0.0 and 1.0"
        );
    }
}
