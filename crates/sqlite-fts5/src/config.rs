//! CREATE VIRTUAL TABLE arguments and persistent FTS5 settings.

use crate::buffer::{fts5_buffer_append_printf, fts5_is_bareword, fts5_mprintf};
use crate::spine::{
    Fts5Column, Fts5Config, Fts5Content, Fts5Detail, Fts5Settings, Fts5TokenCallback,
    Fts5TokenizeInput, Fts5TokenizeMode, Fts5Tokenizer,
};
use crate::types::{
    Fts5Buffer, Fts5ConfigState, Fts5Pattern, Fts5TokenizerConfig, Fts5TokenizerInstance,
    FTS5_CURRENT_VERSION, FTS5_CURRENT_VERSION_SECUREDELETE, FTS5_MAX_PREFIX_INDEXES,
    FTS5_MAX_SEGMENT, FTS5_RANK_NAME, FTS5_ROWID_NAME,
};
use core::printf::PrintfArg::{self, Integer, Text};
use core::sqliteint::{
    DbError, DbResult, Encoding, IntegerParse, PrepareFlags, ResultCode, SqlHost, StatementId,
    StepOutcome, Value,
};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
#[cfg(test)]
use core::util::hex_to_int;
use core::util::{atof, atoi64};
use core::vdbemem::{real_same_as_int, real_to_i64, Mem};
use std::borrow::Cow;
use std::ops::ControlFlow;

const FTS5_DEFAULT_PAGE_SIZE: usize = Fts5Settings::DEFAULT_PAGE_SIZE;
const FTS5_DEFAULT_AUTOMERGE: u32 = 4;
const FTS5_DEFAULT_USERMERGE: u32 = 4;
const FTS5_DEFAULT_CRISISMERGE: u32 = 16;
const FTS5_DEFAULT_HASHSIZE: usize = 1024 * 1024;
const FTS5_DEFAULT_DELETE_AUTOMERGE: u32 = 10;
const FTS5_MAX_PAGE_SIZE: i32 = 64 * 1024;

/// Invalid configuration commands are distinct from operational SQL errors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub enum ConfigValueStatus {
    Applied,
    Rejected,
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    if bytes.len() >= SQLITE_MAX_ALLOCATION_SIZE {
        return Err(DbError::new(ResultCode::NOMEM, "FTS5 string is too large"));
    }
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn c_string(bytes: &[u8]) -> &[u8] {
    bytes.split(|&byte| byte == 0).next().unwrap_or_default()
}

fn config_error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

// The vtab caller owns the error slot; return the original diagnostic bytes.
fn config_errmsg(format: &[u8], args: &[PrintfArg<'_>]) -> DbError {
    match fts5_mprintf(format, args).and_then(|message| copy_bytes(message.as_ref())) {
        Ok(message) => DbError::from_bytes(ResultCode::ERROR, message),
        Err(error) => error,
    }
}

fn skip_whitespace(input: &[u8]) -> &[u8] {
    &input[input.iter().take_while(|&&byte| byte == b' ').count()..]
}

fn bareword_len(input: &[u8]) -> Option<usize> {
    let len = input
        .iter()
        .take_while(|&&byte| fts5_is_bareword(byte))
        .count();
    (len != 0).then_some(len)
}

fn close_quote(input: &[u8]) -> Option<u8> {
    match input.first().copied()? {
        b'[' => Some(b']'),
        quote @ (b'\'' | b'"' | b'`') => Some(quote),
        _ => None,
    }
}

fn dequote_quoted(input: &mut [u8], quote: u8) -> (usize, usize) {
    let mut read = 1;
    let mut write = 0;
    while let Some(&byte) = input.get(read).filter(|&&byte| byte != 0) {
        read += 1;
        if byte == quote {
            if input.get(read) != Some(&quote) {
                break;
            }
            read += 1;
        }
        input[write] = byte;
        write += 1;
    }
    (read, write)
}

/// Dequote a SQL-style word in place, discarding the suffix after its close.
/// Like FTS5, an unterminated quoted word consumes the rest of the input.
pub fn fts5_dequote(input: &mut Vec<u8>) {
    if let Some(quote) = close_quote(input) {
        let (_, len) = dequote_quoted(input, quote);
        input.truncate(len);
    }
}

struct Word<'a> {
    tail: &'a [u8],
    bytes: Vec<u8>,
    quoted: bool,
}

fn gobble_word(input: &[u8]) -> DbResult<Option<Word<'_>>> {
    if let Some(quote) = close_quote(input) {
        let mut word = copy_bytes(input)?;
        let (consumed, len) = dequote_quoted(&mut word, quote);
        word.truncate(len);
        Ok(Some(Word {
            tail: &input[consumed..],
            bytes: word,
            quoted: true,
        }))
    } else if let Some(len) = bareword_len(input) {
        Ok(Some(Word {
            tail: &input[len..],
            bytes: copy_bytes(&input[..len])?,
            quoted: false,
        }))
    } else {
        Ok(None)
    }
}

fn literal_len(input: &[u8]) -> Option<usize> {
    match input.first().copied()? {
        b'n' | b'N' => input
            .get(..4)
            .filter(|text| text.eq_ignore_ascii_case(b"null"))
            .map(<[u8]>::len),
        b'x' | b'X' if input.get(1) == Some(&b'\'') => {
            let digits = input[2..]
                .iter()
                .take_while(|b| b.is_ascii_hexdigit())
                .count();
            (digits % 2 == 0 && input.get(digits + 2) == Some(&b'\'')).then_some(digits + 3)
        }
        b'x' | b'X' => None,
        b'\'' => {
            let mut end = 1;
            loop {
                end += input[end..].iter().position(|&b| b == b'\'')? + 1;
                if input.get(end) != Some(&b'\'') {
                    return Some(end);
                }
                end += 1;
            }
        }
        first => {
            let sign = usize::from(matches!(first, b'+' | b'-'));
            let mut len = sign
                + input[sign..]
                    .iter()
                    .take_while(|b| b.is_ascii_digit())
                    .count();
            // FTS5's rank grammar does not consume exponents or a bare decimal point.
            if input.get(len) == Some(&b'.') && input.get(len + 1).is_some_and(u8::is_ascii_digit) {
                len += 1 + input[len + 1..]
                    .iter()
                    .take_while(|b| b.is_ascii_digit())
                    .count();
            }
            (len != 0).then_some(len)
        }
    }
}

fn skip_args(mut input: &[u8]) -> Option<&[u8]> {
    loop {
        input = skip_whitespace(input);
        input = skip_whitespace(&input[literal_len(input)?..]);
        match input.first()? {
            b')' => return Some(input),
            b',' => input = &input[1..],
            _ => return None,
        }
    }
}

/// Parse a rank function and retain the original argument text (without the
/// parentheses). Text after the first closing parenthesis is not inspected.
pub fn fts5_config_parse_rank(input: &[u8]) -> DbResult<(Vec<u8>, Vec<u8>)> {
    let invalid = || config_error("malformed rank function");
    let input = skip_whitespace(c_string(input));
    let len = bareword_len(input).ok_or_else(invalid)?;
    let name = copy_bytes(&input[..len])?;
    let args = skip_whitespace(&input[len..])
        .strip_prefix(b"(")
        .map(skip_whitespace)
        .ok_or_else(invalid)?;
    if args.starts_with(b")") {
        return Ok((name, Vec::new()));
    }
    let tail = skip_args(args).ok_or_else(invalid)?;
    Ok((name, copy_bytes(&args[..args.len() - tail.len()])?))
}

#[cfg(test)]
pub(crate) fn sort_rank_args(mut args: &[u8], encoding: Encoding) -> DbResult<Vec<Mem<'static>>> {
    let invalid = || config_error("malformed rank function");
    let mut values = Vec::new();
    while !args.is_empty() {
        let len = literal_len(args).ok_or_else(invalid)?;
        let (literal, tail) = args.split_at(len);
        let value = match literal[0] {
            b'n' | b'N' => Value::Null,
            b'\'' => {
                let mut bytes = copy_bytes(literal)?;
                fts5_dequote(&mut bytes);
                Value::Text {
                    bytes,
                    encoding: Encoding::Utf8,
                }
            }
            b'x' | b'X' => {
                let (pairs, _) = literal[2..len - 1].as_chunks::<2>();
                let mut bytes = Vec::new();
                bytes.try_reserve_exact(pairs.len())?;
                for pair in pairs {
                    let high = hex_to_int(pair[0]).ok_or_else(invalid)?;
                    let low = hex_to_int(pair[1]).ok_or_else(invalid)?;
                    bytes.push(high << 4 | low);
                }
                Value::Blob(bytes)
            }
            _ => match atoi64(literal, Encoding::Utf8) {
                IntegerParse::Exact(n) => Value::Integer(n),
                _ => {
                    let (number, flags) = atof(literal);
                    if flags <= 0 {
                        return Err(invalid());
                    }
                    Value::Real(number)
                }
            },
        };
        let mut cell = Mem::from_value(value, Default::default());
        cell.change_encoding(encoding)?;
        values.try_reserve(1)?;
        values.push(cell);

        let tail = skip_whitespace(tail);
        if tail.is_empty() {
            break;
        }
        args = tail
            .strip_prefix(b",")
            .map(skip_whitespace)
            .filter(|args| !args.is_empty())
            .ok_or_else(invalid)?;
    }
    Ok(values)
}

struct Fts5Enum<T> {
    name: &'static [u8],
    value: T,
}

fn matches_prefix(name: &[u8], prefix: &[u8]) -> bool {
    name.get(..prefix.len())
        .is_some_and(|start| start.eq_ignore_ascii_case(prefix))
}

fn set_enum<T: Copy>(values: &[Fts5Enum<T>], input: &[u8]) -> Option<T> {
    let mut matches = values
        .iter()
        .filter(|item| matches_prefix(item.name, input));
    let first = matches.next()?;
    matches.next().is_none().then_some(first.value)
}

fn parse_column(config: &mut Fts5Config, name: Vec<u8>, arg: Option<&[u8]>) -> DbResult<()> {
    if name.eq_ignore_ascii_case(FTS5_RANK_NAME) || name.eq_ignore_ascii_case(FTS5_ROWID_NAME) {
        return Err(config_errmsg(
            b"reserved fts5 column name: %s",
            &[Text(Some(&name))],
        ));
    }
    let unindexed = match arg {
        None => false,
        Some(arg) if arg.eq_ignore_ascii_case(b"unindexed") => true,
        Some(arg) => {
            return Err(config_errmsg(
                b"unrecognized column option: %s",
                &[Text(Some(arg))],
            ));
        }
    };
    config.columns.push(Fts5Column { name, unindexed });
    Ok(())
}

fn parse_prefixes(mut input: &[u8], prefixes: &mut Vec<usize>) -> DbResult<()> {
    let mut first = true;
    loop {
        input = skip_whitespace(input);
        if input.is_empty() {
            return Ok(());
        }
        if !first && input[0] == b',' {
            input = skip_whitespace(&input[1..]);
        }
        if !input.first().is_some_and(u8::is_ascii_digit) {
            return Err(config_error("malformed prefix=... directive"));
        }
        if prefixes.len() == FTS5_MAX_PREFIX_INDEXES {
            return Err(config_errmsg(
                b"too many prefix indexes (max %d)",
                &[Integer(FTS5_MAX_PREFIX_INDEXES as i64)],
            ));
        }
        let mut length = 0;
        while let Some(&byte) = input.first().filter(|b| b.is_ascii_digit()) {
            length = length * 10 + usize::from(byte - b'0');
            input = &input[1..];
            if length >= 1000 {
                break;
            }
        }
        if !(1..1000).contains(&length) {
            return Err(config_error("prefix length out of range (max 999)"));
        }
        prefixes.try_reserve(1)?;
        prefixes.push(length);
        first = false;
    }
}

fn parse_tokenizer_args(mut input: &[u8]) -> DbResult<Vec<Vec<u8>>> {
    let mut args = Vec::new();
    while !input.is_empty() {
        input = skip_whitespace(input);
        let len = if input.starts_with(b"'") {
            literal_len(input)
        } else {
            bareword_len(input)
        }
        .ok_or_else(|| config_error("parse error in tokenize directive"))?;
        let mut arg = copy_bytes(&input[..len])?;
        fts5_dequote(&mut arg);
        args.try_reserve(1)?;
        args.push(arg);
        input = skip_whitespace(&input[len..]);
    }
    Ok(args)
}

fn parse_bool(input: &[u8], error: &'static str) -> DbResult<bool> {
    match input {
        b"0" => Ok(false),
        b"1" => Ok(true),
        _ => Err(config_error(error)),
    }
}

fn parse_special(
    config: &mut Fts5Config,
    state: &mut Fts5ConfigState,
    tokenizer_seen: &mut bool,
    key: &[u8],
    arg: &[u8],
) -> DbResult<()> {
    // Unlike detail values, an ambiguous directive abbreviation uses the
    // first matching option, in SQLite's order.
    let option = |name: &[u8]| matches_prefix(name, key);
    if option(b"prefix") {
        parse_prefixes(arg, &mut config.prefix_indexes)?;
    } else if option(b"tokenize") {
        if *tokenizer_seen {
            return Err(config_error("multiple tokenize=... directives"));
        }
        config.tokenizer_args = parse_tokenizer_args(arg)?;
        *tokenizer_seen = true;
    } else if option(b"content") {
        if config.content != Fts5Content::Normal {
            return Err(config_error("multiple content=... directives"));
        }
        config.content = if arg.is_empty() {
            Fts5Content::None
        } else {
            let name = fts5_mprintf(b"%Q.%Q", &[Text(Some(&config.database)), Text(Some(arg))])?;
            config.content_table = Some(copy_bytes(name.as_ref())?);
            Fts5Content::External
        };
    } else if option(b"contentless_delete") {
        config.contentless_delete = parse_bool(arg, "malformed contentless_delete=... directive")?;
    } else if option(b"contentless_unindexed") {
        state.contentless_unindexed =
            parse_bool(arg, "malformed contentless_delete=... directive")?;
    } else if option(b"content_rowid") {
        if config.content_rowid.is_some() {
            return Err(config_error("multiple content_rowid=... directives"));
        }
        config.content_rowid = Some(copy_bytes(arg)?);
    } else if option(b"columnsize") {
        config.column_size = parse_bool(arg, "malformed columnsize=... directive")?;
    } else if option(b"locale") {
        config.locale = parse_bool(arg, "malformed locale=... directive")?;
    } else if option(b"detail") {
        let detail = [
            Fts5Enum {
                name: b"none",
                value: Fts5Detail::None,
            },
            Fts5Enum {
                name: b"full",
                value: Fts5Detail::Full,
            },
            Fts5Enum {
                name: b"columns",
                value: Fts5Detail::Columns,
            },
        ];
        config.detail =
            set_enum(&detail, arg).ok_or_else(|| config_error("malformed detail=... directive"))?;
    } else if option(b"tokendata") {
        config.token_data = parse_bool(arg, "malformed tokendata=... directive")?;
    } else {
        return Err(config_errmsg(
            b"unrecognized option: \"%s\"",
            &[Text(Some(key))],
        ));
    }
    Ok(())
}

fn finish_content(config: &mut Fts5Config, state: &Fts5ConfigState) -> DbResult<()> {
    if config.contentless_delete {
        if config.content != Fts5Content::None {
            return Err(config_error(
                "contentless_delete=1 requires a contentless table",
            ));
        }
        if !config.column_size {
            return Err(config_error(
                "contentless_delete=1 is incompatible with columnsize=0",
            ));
        }
    }
    if state.contentless_unindexed && config.content != Fts5Content::None {
        return Err(config_error(
            "contentless_unindexed=1 requires a contentless table",
        ));
    }

    let tail: Option<&[u8]> = match config.content {
        Fts5Content::Normal => Some(b"content"),
        Fts5Content::None
            if state.contentless_unindexed
                && config.columns.iter().any(|column| column.unindexed) =>
        {
            config.content = Fts5Content::Unindexed;
            Some(b"content")
        }
        Fts5Content::None if config.column_size => Some(b"docsize"),
        _ => None,
    };
    if let Some(tail) = tail {
        let name = fts5_mprintf(
            b"%Q.'%q_%s'",
            &[
                Text(Some(&config.database)),
                Text(Some(&config.table)),
                Text(Some(tail)),
            ],
        )?;
        config.content_table = Some(copy_bytes(name.as_ref())?);
    }
    if config.content_rowid.is_none() {
        config.content_rowid = Some(copy_bytes(FTS5_ROWID_NAME)?);
    }
    config.content_expressions = make_exprlist(config)?;
    Ok(())
}

fn make_exprlist(config: &Fts5Config) -> DbResult<Vec<u8>> {
    let mut list = Fts5Buffer::default();
    fts5_buffer_append_printf(&mut list, b"T.%Q", &[Text(Some(config.content_rowid()))])?;
    if config.content != Fts5Content::None {
        for (index, column) in config.columns.iter().enumerate() {
            match config.content {
                Fts5Content::External => {
                    fts5_buffer_append_printf(&mut list, b", T.%Q", &[Text(Some(&column.name))])?;
                }
                Fts5Content::Normal => {
                    fts5_buffer_append_printf(&mut list, b", T.c%d", &[Integer(index as i64)])?;
                }
                Fts5Content::Unindexed if column.unindexed => {
                    fts5_buffer_append_printf(&mut list, b", T.c%d", &[Integer(index as i64)])?;
                }
                _ => fts5_buffer_append_printf(&mut list, b", NULL", &[])?,
            }
        }
    }
    if config.content == Fts5Content::Normal && config.locale {
        for (index, column) in config.columns.iter().enumerate() {
            if column.unindexed {
                fts5_buffer_append_printf(&mut list, b", NULL", &[])?;
            } else {
                fts5_buffer_append_printf(&mut list, b", T.l%d", &[Integer(index as i64)])?;
            }
        }
    }
    Ok(list.bytes)
}

impl Fts5Config {
    /// `args` includes the module, database and table names, as at xCreate/xConnect.
    /// The caller retains the returned private state alongside the table config.
    pub fn parse(args: &[&[u8]]) -> DbResult<(Self, Fts5ConfigState)> {
        let [_, database, table, args @ ..] = args else {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "incomplete FTS5 declaration",
            ));
        };
        let mut config = Self::new(
            copy_bytes(c_string(database))?,
            copy_bytes(c_string(table))?,
        );
        if config.table.eq_ignore_ascii_case(FTS5_RANK_NAME) {
            return Err(config_errmsg(
                b"reserved fts5 table name: %s",
                &[Text(Some(&config.table))],
            ));
        }
        config.columns.try_reserve_exact(args.len())?;
        let mut state = Fts5ConfigState::default();
        let mut tokenizer_seen = false;
        for original in args {
            let original = c_string(original);
            let malformed = || config_errmsg(b"parse error in \"%s\"", &[Text(Some(original))]);
            let Word {
                tail,
                bytes: key,
                quoted,
            } = gobble_word(original)?.ok_or_else(malformed)?;
            let tail = skip_whitespace(tail);
            let option = tail.strip_prefix(b"=");
            if option.is_some() && quoted {
                return Err(malformed());
            }
            let tail = skip_whitespace(option.unwrap_or(tail));
            let value = if tail.is_empty() {
                None
            } else {
                let word = gobble_word(tail)?.ok_or_else(malformed)?;
                if !word.tail.is_empty() {
                    return Err(malformed());
                }
                Some(word.bytes)
            };
            if option.is_some() {
                parse_special(
                    &mut config,
                    &mut state,
                    &mut tokenizer_seen,
                    &key,
                    value.as_deref().unwrap_or_default(),
                )?;
            } else {
                parse_column(&mut config, key, value.as_deref())?;
            }
        }
        finish_content(&mut config, &state)?;
        Ok((config, state))
    }

    /// Invoke the host's declaration callback in the caller's xCreate/xConnect scope.
    pub fn declare_vtab(&self, declare: impl FnOnce(&[u8]) -> DbResult<()>) -> DbResult<()> {
        let mut sql = Fts5Buffer::default();
        fts5_buffer_append_printf(&mut sql, b"CREATE TABLE x(", &[])?;
        for (index, column) in self.columns.iter().enumerate() {
            if index != 0 {
                fts5_buffer_append_printf(&mut sql, b", ", &[])?;
            }
            fts5_buffer_append_printf(&mut sql, b"%Q", &[Text(Some(&column.name))])?;
        }
        fts5_buffer_append_printf(
            &mut sql,
            b", %Q BLOB HIDDEN, %s HIDDEN)",
            &[Text(Some(&self.table)), Text(Some(FTS5_RANK_NAME))],
        )?;
        declare(sql.as_bytes())
    }

    pub(crate) fn load_tokenizer<'a>(
        &self,
        state: &'a mut Fts5TokenizerConfig,
        load: impl FnOnce(Option<&[u8]>, &[&[u8]]) -> DbResult<(Fts5TokenizerInstance, Fts5Pattern)>,
    ) -> DbResult<&'a Fts5TokenizerInstance> {
        Ok(match &mut state.instance {
            Some(instance) => instance,
            slot @ None => {
                let (name, args) = self
                    .tokenizer_args
                    .split_first()
                    .map_or((None, &[][..]), |(name, args)| {
                        (Some(name.as_slice()), args)
                    });
                let mut argv = Vec::new();
                argv.try_reserve_exact(args.len())?;
                argv.extend(args.iter().map(Vec::as_slice));
                let (instance, pattern) = load(name, &argv)?;
                state.pattern = pattern;
                slot.insert(instance)
            }
        })
    }

    /// Instantiate the configured tokenizer only on the first non-NULL input.
    /// The registry supplies the native API version and pattern support; the
    /// table's tokenizer state owns the instance until it is dropped.
    pub fn tokenize(
        &self,
        state: &mut Fts5TokenizerConfig,
        mode: Fts5TokenizeMode,
        text: Option<&[u8]>,
        locale: Option<&[u8]>,
        load: impl FnOnce(Option<&[u8]>, &[&[u8]]) -> DbResult<(Fts5TokenizerInstance, Fts5Pattern)>,
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        let Some(text) = text else {
            return Ok(ControlFlow::Continue(()));
        };
        let instance = self.load_tokenizer(state, load)?;
        instance.tokenize(Fts5TokenizeInput { mode, text, locale }, emit)
    }

    /// Apply a configuration command, reporting bad keys or values separately.
    /// On `Applied`, bind the resulting `value` to the shadow table. Encoding
    /// is the command cell's text encoding if the value is a BLOB.
    pub fn set_value(
        &mut self,
        key: &[u8],
        value: &mut Value,
        blob_encoding: Encoding,
    ) -> DbResult<ConfigValueStatus> {
        let mut converted = None;
        let status = self.apply_value(
            key,
            value,
            blob_encoding,
            SettingSource::Command(&mut converted),
        )?;
        if let Some(converted) = converted {
            *value = converted;
        }
        Ok(status)
    }

    fn apply_value(
        &mut self,
        key: &[u8],
        value: &Value,
        blob_encoding: Encoding,
        source: SettingSource<'_>,
    ) -> DbResult<ConfigValueStatus> {
        use ConfigValueStatus::{Applied, Rejected};

        let key = c_string(key);
        let settings = &mut self.settings;
        if key.eq_ignore_ascii_case(b"rank") {
            let Some(text) = value_text(value, blob_encoding)? else {
                return Ok(Rejected);
            };
            return match fts5_config_parse_rank(&text) {
                Ok(rank) => {
                    if let SettingSource::Command(converted) = source {
                        if !matches!(
                            value,
                            Value::Text {
                                encoding: Encoding::Utf8,
                                ..
                            }
                        ) {
                            let bytes = match text {
                                Cow::Borrowed(bytes) => copy_bytes(bytes)?,
                                Cow::Owned(bytes) => bytes,
                            };
                            *converted = Some(Value::Text {
                                bytes,
                                encoding: Encoding::Utf8,
                            });
                        }
                    }
                    settings.rank = Some(rank);
                    Ok(Applied)
                }
                Err(error) if error.code == ResultCode::ERROR => Ok(Rejected),
                Err(error) => Err(error),
            };
        }

        let is = |name: &[u8]| key.eq_ignore_ascii_case(name);
        if !(is(b"pgsz")
            || is(b"hashsize")
            || is(b"automerge")
            || is(b"usermerge")
            || is(b"crisismerge")
            || is(b"deletemerge")
            || is(b"secure-delete")
            || is(b"insttoken"))
        {
            return Ok(Rejected);
        }
        let integer = numeric_integer(value)?;
        let n = integer.map_or(-1, |n| n as i32);
        if is(b"deletemerge") {
            settings.delete_merge = match n {
                0..=100 => n as u32,
                101.. => 0,
                _ => FTS5_DEFAULT_DELETE_AUTOMERGE,
            };
        } else if is(b"pgsz") && (32..=FTS5_MAX_PAGE_SIZE).contains(&n) {
            settings.page_size = Some(n as usize);
        } else if is(b"hashsize") && n > 0 {
            settings.hash_size = n as usize;
        } else if is(b"automerge") && (0..=64).contains(&n) {
            settings.automerge = if n == 1 {
                FTS5_DEFAULT_AUTOMERGE
            } else {
                n as u32
            };
        } else if is(b"usermerge") && (2..=16).contains(&n) {
            settings.user_merge = n as u32;
        } else if is(b"crisismerge") && n >= 0 {
            settings.crisis_merge = if n <= 1 {
                FTS5_DEFAULT_CRISISMERGE
            } else {
                (n as u32).min(FTS5_MAX_SEGMENT as u32 - 1)
            };
        } else if is(b"secure-delete") && n >= 0 {
            if n > 0 && self.contentless_delete && matches!(source, SettingSource::Command(_)) {
                return Err(config_error(
                    "'secure-delete' may not be used with a contentless_delete=1 table",
                ));
            }
            settings.secure_delete = n > 0;
        } else if is(b"insttoken") && n >= 0 {
            settings.inst_token = n > 0;
        } else {
            return Ok(Rejected);
        }
        let Some(integer) = integer else {
            return Ok(Rejected);
        };
        if let SettingSource::Command(converted) = source {
            *converted = Some(Value::Integer(integer));
        }
        Ok(Applied)
    }

    /// Reload the configuration from the shadow table in the current transaction.
    /// Shadow-table BLOB cells use the database encoding for SQLite accessors.
    pub fn load(
        &mut self,
        host: &mut dyn SqlHost,
        cookie: i32,
        database_encoding: Encoding,
    ) -> DbResult<()> {
        self.load_with_diagnostic(host, cookie, database_encoding, &mut None)
    }

    pub(crate) fn load_with_diagnostic(
        &mut self,
        host: &mut dyn SqlHost,
        cookie: i32,
        database_encoding: Encoding,
        diagnostic: &mut Option<DbError>,
    ) -> DbResult<()> {
        self.settings = Fts5Settings {
            version: self.settings.version,
            cookie: self.settings.cookie,
            page_size: Some(FTS5_DEFAULT_PAGE_SIZE),
            automerge: FTS5_DEFAULT_AUTOMERGE,
            crisis_merge: FTS5_DEFAULT_CRISISMERGE,
            user_merge: FTS5_DEFAULT_USERMERGE,
            hash_size: FTS5_DEFAULT_HASHSIZE,
            delete_merge: FTS5_DEFAULT_DELETE_AUTOMERGE,
            rank: None,
            secure_delete: false,
            inst_token: false,
        };
        let mut version = 0;
        let result = (|| {
            let sql = fts5_mprintf(
                b"SELECT k, v FROM %Q.'%q_config'",
                &[Text(Some(&self.database)), Text(Some(&self.table))],
            )?;
            let stmt = host
                .prepare(sql.as_ref(), PrepareFlags::FROM_DDL)?
                .ok_or_else(|| {
                    DbError::new(
                        ResultCode::INTERNAL,
                        "FTS5 config query did not prepare a statement",
                    )
                })?;
            let rows = self.read_settings(host, stmt, database_encoding, &mut version);
            let finalized = host.finalize(stmt);
            rows.and(finalized)
        })();
        if result.is_ok()
            && !matches!(
                version as u32,
                FTS5_CURRENT_VERSION | FTS5_CURRENT_VERSION_SECUREDELETE
            )
        {
            let error = config_errmsg(
                b"invalid fts5 file format (found %d, expected %d or %d) - run 'rebuild'",
                &[
                    Integer(i64::from(version)),
                    Integer(i64::from(FTS5_CURRENT_VERSION)),
                    Integer(i64::from(FTS5_CURRENT_VERSION_SECUREDELETE)),
                ],
            );
            *diagnostic = Some(error.clone());
            return Err(error);
        }
        self.settings.version = Some(version as u32);
        result?;
        self.settings.cookie = cookie;
        Ok(())
    }

    fn read_settings(
        &mut self,
        host: &mut dyn SqlHost,
        stmt: StatementId,
        database_encoding: Encoding,
        version: &mut i32,
    ) -> DbResult<()> {
        while host.step(stmt)? == StepOutcome::Row {
            let key = host.column(stmt, 0)?;
            let value = host.column(stmt, 1)?;
            if let Some(key) = value_text(key, database_encoding)? {
                let key = c_string(&key);
                if key.eq_ignore_ascii_case(b"version") {
                    *version = value_int(value, database_encoding);
                } else {
                    // Unknown and malformed stored settings do not prevent loading.
                    let _status = self.apply_value(
                        key,
                        value,
                        database_encoding,
                        SettingSource::ShadowTable,
                    )?;
                }
            }
        }
        Ok(())
    }
}

enum SettingSource<'a> {
    Command(&'a mut Option<Value>),
    ShadowTable,
}

fn numeric_integer(value: &Value) -> DbResult<Option<i64>> {
    match value {
        Value::Integer(n) => Ok(Some(*n)),
        Value::Text { bytes, encoding } => {
            let (real, status) = if *encoding == Encoding::Utf8 {
                atof(bytes)
            } else {
                text_cell(bytes, *encoding)?.real_value_rc()?
            };
            // sqlite3_value_numeric_type does not promote real syntax to integer.
            if status <= 0 || status & 0x12 != 0 {
                return Ok(None);
            }
            let nearest = real_to_i64(real);
            if real_same_as_int(real, nearest) {
                Ok(Some(nearest))
            } else if let IntegerParse::Exact(n) = atoi64(bytes, *encoding) {
                Ok(Some(n))
            } else {
                Ok(None)
            }
        }
        _ => Ok(None),
    }
}

fn value_int(value: &Value, blob_encoding: Encoding) -> i32 {
    let n = match value {
        Value::Integer(n) | Value::IntReal(n) => *n,
        Value::Real(n) => real_to_i64(*n),
        Value::Text { bytes, encoding } => parsed_int(bytes, *encoding),
        Value::Blob(bytes) | Value::BlobWithZeros { prefix: bytes, .. } => {
            parsed_int(bytes, blob_encoding)
        }
        _ => 0,
    };
    n as i32
}

fn parsed_int(bytes: &[u8], encoding: Encoding) -> i64 {
    match atoi64(bytes, encoding) {
        IntegerParse::Exact(n)
        | IntegerParse::TrailingText(n)
        | IntegerParse::NotInteger(n)
        | IntegerParse::Overflow(n) => n,
        IntegerParse::PositiveTwoTo63 => i64::MAX,
    }
}

fn text_cell(bytes: &[u8], encoding: Encoding) -> DbResult<Mem<'static>> {
    Ok(Mem::from_value(
        Value::Text {
            bytes: copy_bytes(bytes)?,
            encoding,
        },
        Default::default(),
    ))
}

fn value_text(value: &Value, blob_encoding: Encoding) -> DbResult<Option<Cow<'_, [u8]>>> {
    let mut cell = match value {
        Value::Null | Value::NoChange => return Ok(None),
        Value::Text {
            bytes,
            encoding: Encoding::Utf8,
        } => return Ok(Some(Cow::Borrowed(bytes))),
        Value::Blob(bytes) if blob_encoding == Encoding::Utf8 => {
            return Ok(Some(Cow::Borrowed(bytes)));
        }
        Value::Blob(bytes) => text_cell(bytes, blob_encoding)?,
        Value::BlobWithZeros { prefix, tail } => {
            let mut cell = Mem::from_value(
                Value::BlobWithZeros {
                    prefix: copy_bytes(prefix)?,
                    tail: *tail,
                },
                Default::default(),
            );
            cell.change_encoding(blob_encoding)?;
            cell
        }
        Value::ZeroBlob(tail) => {
            let mut cell = Mem::from_value(Value::ZeroBlob(*tail), Default::default());
            cell.change_encoding(blob_encoding)?;
            cell
        }
        Value::Text { bytes, encoding } => text_cell(bytes, *encoding)?,
        Value::Integer(n) => Mem::from_value(Value::Integer(*n), Default::default()),
        Value::IntReal(n) => Mem::from_value(Value::IntReal(*n), Default::default()),
        Value::Real(n) => Mem::from_value(Value::Real(*n), Default::default()),
    };
    cell.value_text(Encoding::Utf8)?
        .map(|bytes| copy_bytes(bytes).map(Cow::Owned))
        .transpose()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spine::Fts5Token;
    use crate::types::Fts5LegacyTokenizer;
    use core::sqliteint::{BlobId, BlobMode, VariableNumber};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    fn parse(args: &[&[u8]]) -> DbResult<(Fts5Config, Fts5ConfigState)> {
        let mut argv = vec![b"fts5".as_slice(), b"ma'in", b"do'cs"];
        argv.extend_from_slice(args);
        Fts5Config::parse(&argv)
    }

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    #[test]
    fn declaration_preserves_quoted_bytes_and_propagates_host_errors() {
        let (cfg, _) = parse(&[
            b"[t]]itle]",
            b"'\xff''x' UnInDeXeD",
            b"p='2, 3 999'",
            b"prefix=003",
            b"tokenize=\"unicode61 tokenchars 'a''b' x\"",
            b"detail=CoL",
            b"locale=1",
            b"tokendata=1",
        ])
        .unwrap();
        assert_eq!(cfg.columns[0].name, b"t]itle");
        assert_eq!(cfg.columns[1].name, b"\xff'x");
        assert!(cfg.columns[1].unindexed && cfg.token_data && cfg.locale);
        assert_eq!(cfg.prefix_indexes, [2, 3, 999, 3]);
        assert_eq!(
            cfg.tokenizer_args,
            [
                b"unicode61".to_vec(),
                b"tokenchars".to_vec(),
                b"a'b".to_vec(),
                b"x".to_vec()
            ]
        );
        assert_eq!(cfg.detail, Fts5Detail::Columns);
        assert_eq!(
            cfg.content_table.as_deref(),
            Some(b"'ma''in'.'do''cs_content'".as_slice())
        );
        assert_eq!(
            cfg.content_expressions,
            b"T.'rowid', T.c0, T.c1, T.l0, NULL"
        );
        let err = DbError::from_bytes(ResultCode(267), b"\xffhost".as_slice());
        assert_eq!(
            cfg.declare_vtab(|sql| {
                assert_eq!(
                    sql,
                    b"CREATE TABLE x('t]itle', '\xff''x', 'do''cs' BLOB HIDDEN, rank HIDDEN)"
                );
                Err(err.clone())
            }),
            Err(err)
        );
        let (cfg, _) = parse(&[b"[unterminated"]).unwrap();
        assert_eq!(cfg.columns[0].name, b"unterminated");
    }

    #[test]
    fn dequote_handles_doubled_delimiters_and_nul_terminated_input() {
        let cases: &[(&[u8], &[u8])] = &[
            (b"`a``b`ignored", b"a`b"),
            (b"\"a\"\"b\" ignored", b"a\"b"),
            (b"'a\0b'", b"a"),
            (b"unquoted", b"unquoted"),
        ];
        for &(input, expected) in cases {
            let mut word = input.to_vec();
            crate::fts5_dequote(&mut word);
            assert_eq!(word, expected);
        }
    }

    #[test]
    fn content_modes_choose_shadow_tables_and_expression_lists() {
        let (external, _) = parse(&[
            b"a",
            b"b UNINDEXED",
            b"c='ot''her'",
            b"content_rowid='k''ey'",
            b"locale=1",
        ])
        .unwrap();
        assert_eq!(external.content, Fts5Content::External);
        assert_eq!(
            external.content_table.as_deref(),
            Some(b"'ma''in'.'ot''her'".as_slice())
        );
        assert_eq!(external.content_expressions, b"T.'k''ey', T.'a', T.'b'");

        let (none, _) = parse(&[b"a", b"content="]).unwrap();
        assert_eq!(none.content, Fts5Content::None);
        assert_eq!(
            none.content_table.as_deref(),
            Some(b"'ma''in'.'do''cs_docsize'".as_slice())
        );
        assert_eq!(none.content_expressions, b"T.'rowid'");
        let (none, _) = parse(&[b"a", b"content=", b"columnsize=0"]).unwrap();
        assert!(none.content_table.is_none());

        let (stored, state) = parse(&[
            b"a",
            b"b unindexed",
            b"content=''",
            b"contentless_unindexed=1",
            b"contentless_delete=1",
            b"locale=1",
        ])
        .unwrap();
        assert_eq!(stored.content, Fts5Content::Unindexed);
        assert!(stored.contentless_delete && state.contentless_unindexed);
        assert_eq!(
            stored.content_table.as_deref(),
            Some(b"'ma''in'.'do''cs_content'".as_slice())
        );
        assert_eq!(stored.content_expressions, b"T.'rowid', NULL, T.c1");
    }

    #[test]
    fn declaration_rejections_match_option_and_column_rules() {
        let cases: &[(&[&[u8]], &[u8])] = &[
            (&[b"RaNk"], b"reserved fts5 column name: RaNk"),
            (&[b"[ROWID]"], b"reserved fts5 column name: ROWID"),
            (&[b"c TEXT"], b"unrecognized column option: TEXT"),
            (&[b"'content'=''"], b"parse error in \"'content'=''\""),
            (&[b"c UNINDEXED "], b"parse error in \"c UNINDEXED \""),
            (&[b"prefix='1,'"], b"malformed prefix=... directive"),
            (&[b"prefix=1000"], b"prefix length out of range (max 999)"),
            (&[b"prefix=000"], b"prefix length out of range (max 999)"),
            (&[b"detail=''"], b"malformed detail=... directive"),
            (&[b"tokenize=' ' "], b"parse error in \"tokenize=' ' \""),
            (&[b"tokenize=' '"], b"parse error in tokenize directive"),
            (
                &[b"tokenize=", b"tokenize=ascii"],
                b"multiple tokenize=... directives",
            ),
            (
                &[b"content=''", b"content=other"],
                b"multiple content=... directives",
            ),
            (&[b"notreal=1"], b"unrecognized option: \"notreal\""),
            (
                &[b"contentless_delete=1"],
                b"contentless_delete=1 requires a contentless table",
            ),
            (
                &[b"content=''", b"contentless_delete=1", b"columnsize=0"],
                b"contentless_delete=1 is incompatible with columnsize=0",
            ),
            (
                &[b"content='t'", b"contentless_unindexed=1"],
                b"contentless_unindexed=1 requires a contentless table",
            ),
        ];
        for &(args, message) in cases {
            let err = parse(args).err().expect("invalid declaration accepted");
            assert_eq!(err.code, ResultCode::ERROR);
            assert_eq!(err.message_bytes(), message);
        }
        let too_many = vec![b"prefix=1".as_slice(); FTS5_MAX_PREFIX_INDEXES + 1];
        assert_eq!(
            parse(&too_many).err().unwrap().message_bytes(),
            b"too many prefix indexes (max 31)"
        );
        assert_eq!(
            Fts5Config::parse(&[b"fts5", b"main", b"Rank"])
                .err()
                .unwrap()
                .message_bytes(),
            b"reserved fts5 table name: Rank"
        );
    }

    #[test]
    fn rank_parser_preserves_the_literal_span() {
        use crate::fts5_config_parse_rank;

        let (name, args) =
            fts5_config_parse_rank(b" \xffbm25 ( NuLL, x'00aF', -.5 , 'a''b', + )ignored").unwrap();
        assert_eq!(name, b"\xffbm25");
        assert_eq!(args, b"NuLL, x'00aF', -.5 , 'a''b', + ");
        assert_eq!(fts5_config_parse_rank(b"bm25( )\0ignored").unwrap().1, b"");
        for invalid in [
            b"bm25(1e1)".as_slice(),
            b"bm25(1.)",
            b"bm25(x'0')",
            b"bm25('x)",
            b"bm25(1,)",
            b"bm25(\t1)",
            b"'bm25'()",
        ] {
            assert_eq!(
                fts5_config_parse_rank(invalid).unwrap_err().code,
                ResultCode::ERROR
            );
        }
    }

    #[test]
    fn sorter_preserves_sql_literal_storage_classes_and_precision() {
        let (_, args) = fts5_config_parse_rank(
            b"ranker('a,''b', x'00aF', NuLL, -9223372036854775808, \
              +9007199254740993, 9223372036854775808, -.5, 1.0)",
        )
        .unwrap();
        let values = sort_rank_args(&args, Encoding::Utf8)
            .unwrap()
            .into_iter()
            .map(|cell| cell.into_value().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            values,
            [
                Value::Text {
                    bytes: b"a,'b".to_vec(),
                    encoding: Encoding::Utf8,
                },
                Value::Blob(vec![0, 0xaf]),
                Value::Null,
                Value::Integer(i64::MIN),
                Value::Integer(9_007_199_254_740_993),
                Value::Real(9_223_372_036_854_775_808.0),
                Value::Real(-0.5),
                Value::Real(1.0),
            ]
        );
    }

    #[test]
    fn settings_respect_numeric_storage_and_merge_boundaries() {
        use ConfigValueStatus::{Applied, Rejected};
        let (mut cfg, _) = parse(&[b"a"]).unwrap();
        let cases = [
            (b"PGSZ".as_slice(), text(b" +32 "), Applied),
            (b"pgsz", Value::Integer((1_i64 << 32) + 65536), Applied),
            // These narrow to 65537 and 33. Rounding through a double would
            // instead accept the first value and reject the second.
            (b"pgsz", text(b"9223372032559874049"), Rejected),
            (b"pgsz", text(b"-9223372036854775775"), Applied),
            (b"pgsz", Value::Integer(65537), Rejected),
            (b"pgsz", Value::Real(32.0), Rejected),
            (b"pgsz", Value::IntReal(32), Rejected),
            (b"pgsz", text(b"32.0"), Rejected),
            (b"pgsz", text(b"32e0"), Rejected),
            (b"pgsz", Value::Blob(b"32".to_vec()), Rejected),
            (b"pgsz", text(b"9223372036854775808"), Rejected),
            (b"hashsize", Value::Integer(0), Rejected),
            (b"hashsize", Value::Integer(17), Applied),
            (b"automerge", Value::Integer(65), Rejected),
            (b"automerge", Value::Integer(1), Applied),
            (b"usermerge", Value::Integer(16), Applied),
            (b"usermerge", Value::Integer(1), Rejected),
            (b"crisismerge", Value::Integer(i64::from(i32::MAX)), Applied),
            (
                b"insttoken",
                Value::Text {
                    bytes: [b'2', 0].to_vec(),
                    encoding: Encoding::Utf16Le,
                },
                Applied,
            ),
            (b"unrecognized", Value::Integer(0), Rejected),
        ];
        for (key, mut value, expected) in cases {
            assert_eq!(
                cfg.set_value(key, &mut value, Encoding::Utf8).unwrap(),
                expected,
                "key={key:?}, value={value:?}"
            );
        }
        assert_eq!(cfg.settings.page_size, Some(33));
        assert_eq!(cfg.settings.hash_size, 17);
        assert_eq!(cfg.settings.automerge, 4);
        assert_eq!(cfg.settings.user_merge, 16);
        assert_eq!(cfg.settings.crisis_merge, 1999);
        assert!(cfg.settings.inst_token);
        assert_eq!(
            cfg.set_value(b"deletemerge", &mut Value::Integer(101), Encoding::Utf8)
                .unwrap(),
            Applied
        );
        assert_eq!(cfg.settings.delete_merge, 0);
        assert_eq!(
            cfg.set_value(b"deletemerge", &mut Value::Null, Encoding::Utf8)
                .unwrap(),
            Rejected
        );
        assert_eq!(cfg.settings.delete_merge, 10);
        assert_eq!(
            cfg.set_value(
                b"rank",
                &mut Value::Blob(b"bm25(5)\0ignored".to_vec()),
                Encoding::Utf8,
            )
            .unwrap(),
            Applied
        );
        assert_eq!(
            cfg.set_value(b"rank", &mut text(b"bm25(5e0)"), Encoding::Utf8)
                .unwrap(),
            Rejected
        );
        assert_eq!(cfg.settings.rank, Some((b"bm25".to_vec(), b"5".to_vec())));
    }

    #[test]
    fn commands_keep_the_coerced_value_for_shadow_table_binding() {
        use crate::ConfigValueStatus::Applied;

        let (mut cfg, _) = parse(&[b"a"]).unwrap();
        for (input, persisted, page_size) in [
            (b" +32 ".as_slice(), 32, 32),
            (b"4294967329", 4_294_967_329, 33),
            (b"-9223372036854775775", -9_223_372_036_854_775_775, 33),
        ] {
            let mut value = text(input);
            assert_eq!(
                cfg.set_value(b"pgsz", &mut value, Encoding::Utf8).unwrap(),
                Applied
            );
            assert_eq!(cfg.settings.page_size, Some(page_size));
            assert_eq!(value, Value::Integer(persisted));
        }

        for (mut value, encoding, expected_text) in [
            (
                Value::Blob(b" bm25(5) rest\0ignored".to_vec()),
                Encoding::Utf8,
                b" bm25(5) rest\0ignored".as_slice(),
            ),
            (
                Value::BlobWithZeros {
                    prefix: b"bm25(5)".to_vec(),
                    tail: 3,
                },
                Encoding::Utf8,
                b"bm25(5)\0\0\0",
            ),
            (
                utf16_blob("bm25(5)\0ignored", Encoding::Utf16Be),
                Encoding::Utf16Be,
                b"bm25(5)\0ignored",
            ),
        ] {
            assert_eq!(
                cfg.set_value(b"rank", &mut value, encoding).unwrap(),
                Applied
            );
            assert_eq!(cfg.settings.rank, Some((b"bm25".to_vec(), b"5".to_vec())));
            assert_eq!(value, text(expected_text));
        }
    }

    fn utf16_blob(input: &str, encoding: Encoding) -> Value {
        Value::Blob(
            input
                .encode_utf16()
                .flat_map(|code_unit| match encoding {
                    Encoding::Utf16Le => code_unit.to_le_bytes(),
                    Encoding::Utf16Be => code_unit.to_be_bytes(),
                    Encoding::Utf8 => unreachable!(),
                })
                .collect(),
        )
    }

    #[derive(Default)]
    struct ConfigHost {
        rows: Vec<[Value; 2]>,
        next: usize,
        blob_cell: Mem<'static>,
        finalized: bool,
        prepare_error: Option<DbError>,
        step_error: Option<DbError>,
        finalize_error: Option<DbError>,
    }

    impl SqlHost for ConfigHost {
        fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>> {
            assert_eq!(sql, b"SELECT k, v FROM 'ma''in'.'do''cs_config'");
            assert_eq!(flags, PrepareFlags::FROM_DDL);
            self.next = 0;
            self.finalized = false;
            self.prepare_error
                .take()
                .map_or(Ok(Some(StatementId(1))), Err)
        }
        fn step(&mut self, stmt: StatementId) -> DbResult<StepOutcome> {
            assert_eq!(stmt, StatementId(1));
            if self.next < self.rows.len() {
                self.next += 1;
                Ok(StepOutcome::Row)
            } else if let Some(err) = self.step_error.take() {
                Err(err)
            } else {
                Ok(StepOutcome::Done)
            }
        }
        fn column(&self, _: StatementId, column: usize) -> DbResult<&Value> {
            Ok(&self.rows[self.next - 1][column])
        }
        fn column_blob(&mut self, stmt: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
            let value = self.column(stmt, column)?.clone();
            self.blob_cell = Mem::from_value(value, Default::default());
            self.blob_cell.value_blob()
        }
        fn finalize(&mut self, stmt: StatementId) -> DbResult<()> {
            assert_eq!(stmt, StatementId(1));
            assert!(!self.finalized);
            self.finalized = true;
            self.finalize_error.take().map_or(Ok(()), Err)
        }
        fn bind(&mut self, _: StatementId, _: VariableNumber, _: &Value) -> DbResult<()> {
            unreachable!()
        }
        fn reset(&mut self, _: StatementId) -> DbResult<()> {
            unreachable!()
        }
        fn clear_bindings(&mut self, _: StatementId) -> DbResult<()> {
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

    #[test]
    fn reload_resets_settings_and_checks_version_after_finalizing() {
        let (mut cfg, _) = parse(&[b"a", b"content=", b"contentless_delete=1"]).unwrap();
        let mut host = ConfigHost {
            rows: vec![
                [text(b"VERSION"), text(b"5 trailing")],
                [text(b"pgsz"), Value::Integer(8192)],
                [text(b"pgsz"), Value::Integer(7)],
                [text(b"secure-delete"), Value::Integer(1)],
                [text(b"rank"), text(b"bm25(3)")],
                [text(b"unknown"), Value::Null],
            ],
            ..ConfigHost::default()
        };
        assert_eq!(
            cfg.set_value(b"secure-delete", &mut Value::Integer(1), Encoding::Utf8)
                .unwrap_err()
                .message_bytes(),
            b"'secure-delete' may not be used with a contentless_delete=1 table"
        );
        cfg.load(&mut host, 13, Encoding::Utf8).unwrap();
        assert!(host.finalized && cfg.settings.secure_delete);
        assert_eq!(cfg.settings.version, Some(5));
        assert_eq!(cfg.settings.page_size, Some(8192));
        assert_eq!(cfg.settings.rank, Some((b"bm25".to_vec(), b"3".to_vec())));

        host.rows.clear();
        let err = cfg.load(&mut host, 14, Encoding::Utf8).unwrap_err();
        assert!(host.finalized);
        assert_eq!(
            err.message_bytes(),
            b"invalid fts5 file format (found 0, expected 4 or 5) - run 'rebuild'"
        );
        assert_eq!(cfg.settings.version, Some(5));
        assert_eq!(cfg.settings.cookie, 13);
        assert_eq!(cfg.settings.page_size, Some(4050));
        assert!(!cfg.settings.secure_delete);
        assert!(cfg.settings.rank.is_none());

        host.rows.push([text(b"version"), Value::Integer(4)]);
        cfg.load(&mut host, 15, Encoding::Utf8).unwrap();
        assert_eq!(cfg.settings.version, Some(4));
        assert_eq!(cfg.settings.cookie, 15);
    }

    #[test]
    fn reload_interprets_shadow_blob_keys_and_values_in_database_encoding() {
        for encoding in [Encoding::Utf16Be, Encoding::Utf16Le] {
            let (mut cfg, _) = parse(&[b"a"]).unwrap();
            let mut host = ConfigHost {
                rows: vec![
                    [text(b"version"), utf16_blob(" +4", encoding)],
                    [
                        utf16_blob("PGSZ\0not part of the key", encoding),
                        Value::Integer(512),
                    ],
                    [
                        utf16_blob("rank", encoding),
                        utf16_blob("bm25(7)\0ignored", encoding),
                    ],
                ],
                ..ConfigHost::default()
            };
            cfg.load(&mut host, 13, encoding).unwrap();
            assert!(host.finalized);
            assert_eq!(cfg.settings.version, Some(4));
            assert_eq!(cfg.settings.cookie, 13);
            assert_eq!(cfg.settings.page_size, Some(512));
            assert_eq!(cfg.settings.rank, Some((b"bm25".to_vec(), b"7".to_vec())));
        }
    }

    #[test]
    fn reload_preserves_prepare_error_without_finalizing_an_unopened_statement() {
        let (mut cfg, _) = parse(&[b"a"]).unwrap();
        let mut host = ConfigHost {
            rows: vec![[text(b"version"), Value::Integer(5)]],
            ..ConfigHost::default()
        };
        cfg.load(&mut host, 1, Encoding::Utf8).unwrap();
        assert_eq!(cfg.settings.version, Some(5));

        let failure = DbError::from_bytes(ResultCode(778), b"\xffprepare config".as_slice());
        host.prepare_error = Some(failure.clone());
        assert_eq!(cfg.load(&mut host, 2, Encoding::Utf8), Err(failure));
        assert!(!host.finalized);
        assert_eq!(host.next, 0);
        assert_eq!(cfg.settings.cookie, 1);
        assert_eq!(cfg.settings.version, Some(0));
    }

    #[test]
    fn reload_releases_the_statement_on_step_or_finalize_error() {
        let (mut cfg, _) = parse(&[b"a"]).unwrap();
        let failure = DbError::from_bytes(ResultCode(778), b"\xffread config".as_slice());
        let mut host = ConfigHost {
            step_error: Some(failure.clone()),
            ..ConfigHost::default()
        };
        assert_eq!(cfg.load(&mut host, 1, Encoding::Utf8), Err(failure.clone()));
        assert!(host.finalized);
        assert_eq!(cfg.settings.cookie, -1);
        assert_eq!(cfg.settings.version, Some(0));
        host.rows.push([text(b"version"), Value::Integer(5)]);
        host.finalize_error = Some(failure.clone());
        assert_eq!(cfg.load(&mut host, 2, Encoding::Utf8), Err(failure));
        assert!(host.finalized);
        assert_eq!(cfg.settings.cookie, -1);
        assert_eq!(cfg.settings.version, Some(5));
    }

    struct V2(Arc<AtomicUsize>);

    impl Drop for V2 {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    impl Fts5Tokenizer for V2 {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            assert_eq!(input.mode, Fts5TokenizeMode::Document);
            assert_eq!(input.text, b"a\0\xff");
            assert_eq!(input.locale, Some(b"\xff\0".as_slice()));
            let first = emit(Fts5Token {
                text: &input.text[..1],
                start: 0,
                end: 1,
                flags: 0,
            })?;
            if first.is_break() {
                return Ok(first);
            }
            emit(Fts5Token {
                text: &input.text[2..],
                start: 2,
                end: 3,
                flags: Fts5Token::COLOCATED,
            })
        }
    }

    struct Legacy;

    impl Fts5LegacyTokenizer for Legacy {
        fn tokenize(
            &self,
            mode: Fts5TokenizeMode,
            text: &[u8],
            _: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            assert_eq!(mode, Fts5TokenizeMode::QueryPrefix);
            assert!(text.is_empty());
            Ok(ControlFlow::Continue(()))
        }
    }

    #[test]
    fn tokenization_loads_lazily_preserves_callbacks_and_owns_the_instance() {
        let (cfg, mut state) = parse(&[b"a", b"tokenize='custom opt'"]).unwrap();
        let drops = Arc::new(AtomicUsize::new(0));
        let error = DbError::from_bytes(ResultCode(778), b"\xfftoken error".as_slice());
        assert_eq!(
            cfg.tokenize(
                &mut state.tokenizer,
                Fts5TokenizeMode::Document,
                None,
                None,
                |_, _| unreachable!(),
                &mut |_| unreachable!(),
            ),
            Ok(ControlFlow::Continue(()))
        );
        assert_eq!(
            cfg.tokenize(
                &mut state.tokenizer,
                Fts5TokenizeMode::Document,
                Some(b"a\0\xff"),
                Some(b"\xff\0"),
                |_, _| Err(error.clone()),
                &mut |_| unreachable!(),
            ),
            Err(error.clone())
        );
        assert!(state.tokenizer.instance.is_none());
        assert_eq!(
            cfg.tokenize(
                &mut state.tokenizer,
                Fts5TokenizeMode::Document,
                Some(b"a\0\xff"),
                Some(b"\xff\0"),
                |name, args| {
                    assert_eq!(name, Some(b"custom".as_slice()));
                    assert_eq!(args, [b"opt"]);
                    Ok((
                        Fts5TokenizerInstance::V2(Box::new(V2(drops.clone()))),
                        Fts5Pattern::Glob,
                    ))
                },
                &mut |token| {
                    assert_eq!(
                        (token.text, token.start, token.end, token.flags),
                        (b"a".as_slice(), 0, 1, 0)
                    );
                    Ok(ControlFlow::Break(()))
                },
            ),
            Ok(ControlFlow::Break(()))
        );
        assert_eq!(state.tokenizer.pattern, Fts5Pattern::Glob);
        assert_eq!(
            cfg.tokenize(
                &mut state.tokenizer,
                Fts5TokenizeMode::Document,
                Some(b"a\0\xff"),
                Some(b"\xff\0"),
                |_, _| unreachable!(),
                &mut |token| {
                    if token.start == 0 {
                        Ok(ControlFlow::Continue(()))
                    } else {
                        assert_eq!(
                            (token.text, token.start, token.end, token.flags),
                            (b"\xff".as_slice(), 2, 3, Fts5Token::COLOCATED)
                        );
                        Err(error.clone())
                    }
                },
            ),
            Err(error)
        );
        drop(state);
        assert_eq!(drops.load(Ordering::Relaxed), 1);

        let (cfg, mut state) = parse(&[b"a", b"tokenize="]).unwrap();
        assert_eq!(
            cfg.tokenize(
                &mut state.tokenizer,
                Fts5TokenizeMode::QueryPrefix,
                Some(b""),
                Some(b"locale"),
                |name, args| {
                    assert!(name.is_none() && args.is_empty());
                    Ok((
                        Fts5TokenizerInstance::Legacy(Box::new(Legacy)),
                        Fts5Pattern::None,
                    ))
                },
                &mut |_| unreachable!(),
            ),
            Ok(ControlFlow::Continue(()))
        );
    }
}
