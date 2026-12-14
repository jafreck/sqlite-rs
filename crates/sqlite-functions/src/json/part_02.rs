//! SQL bindings and table cursors for SQLite's JSON and JSONB codec.

#![forbid(unsafe_code)]

use super::part_01::{replace_bytes as splice, replace_node};
use core::printf::{sqlite3_vsnprintf, PrintfArg, PrintfContext};
use core::sqliteint::{
    BuiltinFunction, DbError, DbResult, Encoding, FuncDef, FuncDefHash, FunctionContext,
    FunctionImplementation, FunctionValue, ResultCode, TextOrigin, Value, WindowCallbacks,
    SQLITE_FUNC_CONSTANT, SQLITE_RESULT_SUBTYPE, SQLITE_SUBTYPE,
};
use std::{any::Any, sync::Arc};

const JSON_SUBTYPE: u8 = b'J';
const JSON_CACHE_ID: i32 = -429938;
const JSON_INITIAL_CAPACITY: usize = 100;
const JSON_MAX_DEPTH: usize = 1000;
const JSONB_TEXT: u8 = 7;
const JSONB_TEXTRAW: u8 = 10;
const JSONB_ARRAY: u8 = 11;
const JSONB_OBJECT: u8 = 12;
const JSONB_TYPES: [&[u8]; 16] = [
    b"null", b"true", b"false", b"integer", b"integer", b"real", b"real", b"text", b"text",
    b"text", b"text", b"array", b"object", b"", b"", b"",
];

pub struct ParsedJson {
    pub jsonb: Vec<u8>,
    pub nonstandard: bool,
}

pub enum JsonTextError {
    Syntax { offset: usize },
    Sql(DbError),
}

pub enum JsonRenderError {
    Malformed,
    Sql(DbError),
}

impl From<DbError> for JsonRenderError {
    fn from(error: DbError) -> Self {
        Self::Sql(error)
    }
}

#[derive(Clone, Copy)]
pub struct JsonNode {
    pub payload: usize,
    pub end: usize,
}

#[derive(Clone, Copy)]
pub struct JsonLocation {
    pub value: usize,
    pub label: Option<usize>,
    pub array_index: u32,
}

pub enum JsonPathError {
    Syntax,
    NotArray,
    Malformed,
    TooDeep,
    Sql(DbError),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum JsonEdit {
    Remove,
    Replace,
    Insert,
    Set,
    ArrayInsert,
}

/// The byte-oriented operations supplied by the sibling JSON codec. Paths here
/// exclude the leading `$`; node bounds accept reserved type tags but must not
/// extend beyond the supplied buffer.
pub trait JsonCodec: Send + Sync {
    fn parse_document(&self, text: &[u8]) -> Result<ParsedJson, JsonTextError>;

    /// Translate one value and retain the accumulated JSONB even on syntax or
    /// depth failure. Only an allocation failure prevents publication.
    fn parse_generated_value(&self, text: &[u8]) -> DbResult<Vec<u8>>;

    fn is_jsonb(&self, blob: &[u8]) -> bool;
    fn validation_error(&self, blob: &[u8]) -> usize;
    fn node(&self, blob: &[u8], offset: usize) -> Option<JsonNode>;
    fn render(
        &self,
        blob: &[u8],
        offset: usize,
        output: &mut JsonOutput,
    ) -> Result<(), JsonRenderError>;
    fn pretty(
        &self,
        blob: &[u8],
        indent: &[u8],
        output: &mut JsonOutput,
    ) -> Result<(), JsonRenderError>;
    fn lookup(&self, blob: &[u8], path: &[u8]) -> Result<Option<JsonLocation>, JsonPathError>;
    fn edit(
        &self,
        blob: &mut Vec<u8>,
        path: &[u8],
        operation: JsonEdit,
        value: &[u8],
    ) -> Result<(), JsonPathError>;
    fn scalar_value(&self, blob: &[u8], offset: usize) -> DbResult<Value>;
    fn argument_to_jsonb(&self, arg: FunctionValue<'_>) -> DbResult<Vec<u8>>;
    fn labels_equal(&self, left: (u8, &[u8]), right: (u8, &[u8])) -> bool;
    fn rewrite_payload_size(
        &self,
        blob: &mut Vec<u8>,
        offset: usize,
        payload_size: usize,
    ) -> DbResult<()>;
}

fn malformed() -> DbError {
    DbError::new(ResultCode::ERROR, "malformed JSON")
}

fn report(ctx: &mut dyn FunctionContext, error: DbError) {
    if error.code.primary() == ResultCode::NOMEM {
        ctx.set_error_nomem();
    } else {
        ctx.set_error(error);
    }
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn c_string(bytes: &[u8]) -> &[u8] {
    bytes.split(|&b| b == 0).next().unwrap_or_default()
}

fn utf8(bytes: Vec<u8>) -> Value {
    Value::Text {
        bytes,
        encoding: Encoding::Utf8,
    }
}

fn sql_text(value: FunctionValue<'_>) -> DbResult<Option<Vec<u8>>> {
    value
        .copy_cell()?
        .value_text(Encoding::Utf8)?
        .map(copy_bytes)
        .transpose()
}

fn tag(blob: &[u8], at: usize) -> Option<u8> {
    blob.get(at).map(|byte| byte & 15)
}

fn sql_blob(value: FunctionValue<'_>) -> DbResult<Option<Vec<u8>>> {
    if value.is_null() || value.is_text() {
        return Ok(None);
    }
    let mut cell = value.copy_cell()?;
    cell.expand_blob()?;
    match cell.into_value()? {
        Value::Blob(bytes) => Ok(Some(bytes)),
        _ => Ok(None),
    }
}

struct CacheEntry {
    origin: Option<TextOrigin>,
    text: Vec<u8>,
    parse: Arc<ParsedJson>,
}

#[derive(Default)]
struct JsonCache(Vec<CacheEntry>);

fn cache_search(
    ctx: &mut dyn FunctionContext,
    origin: Option<&TextOrigin>,
    text: &[u8],
) -> Option<Arc<ParsedJson>> {
    let cache = ctx
        .statement_aux_data()?
        .get_mut(JSON_CACHE_ID)?
        .downcast_mut::<JsonCache>()?;
    let index = origin
        .and_then(|token| {
            cache
                .0
                .iter()
                .position(|entry| entry.origin.as_ref() == Some(token))
        })
        .or_else(|| cache.0.iter().position(|entry| entry.text == text))?;
    cache.0[index..].rotate_left(1);
    cache.0.last().map(|entry| Arc::clone(&entry.parse))
}

fn cache_insert(ctx: &mut dyn FunctionContext, entry: CacheEntry) -> DbResult<()> {
    let Some(aux) = ctx.statement_aux_data() else {
        return Ok(());
    };
    if let Some(state) = aux.get_mut(JSON_CACHE_ID) {
        let cache = state
            .downcast_mut::<JsonCache>()
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "invalid JSON cache state"))?;
        if cache.0.len() == 4 {
            cache.0.remove(0);
        } else {
            cache.0.try_reserve(1)?;
        }
        cache.0.push(entry);
        Ok(())
    } else {
        let mut cache = JsonCache::default();
        cache.0.try_reserve_exact(4)?;
        cache.0.push(entry);
        aux.insert(JSON_CACHE_ID, Box::new(cache))
    }
}

enum JsonParse<'a> {
    Borrowed(&'a [u8]),
    Cached(Arc<ParsedJson>),
    Owned(ParsedJson),
}

impl JsonParse<'_> {
    fn blob(&self) -> &[u8] {
        match self {
            Self::Borrowed(blob) => blob,
            Self::Cached(parse) => &parse.jsonb,
            Self::Owned(parse) => &parse.jsonb,
        }
    }

    fn into_editable(self) -> DbResult<ParsedJson> {
        match self {
            Self::Borrowed(blob) => Ok(ParsedJson {
                jsonb: copy_bytes(blob)?,
                nonstandard: false,
            }),
            Self::Cached(parse) => Ok(ParsedJson {
                jsonb: copy_bytes(&parse.jsonb)?,
                nonstandard: parse.nonstandard,
            }),
            Self::Owned(parse) => Ok(parse),
        }
    }
}

fn json_parse_func_arg<'a>(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    value: FunctionValue<'a>,
) -> DbResult<Option<JsonParse<'a>>> {
    if value.is_null() {
        return Ok(None);
    }
    let borrowed = value.borrowed_blob();
    if let Some(blob) = borrowed {
        if codec.is_jsonb(blob) {
            return Ok(Some(JsonParse::Borrowed(blob)));
        }
    } else if let Some(jsonb) = sql_blob(value)? {
        if codec.is_jsonb(&jsonb) {
            return Ok(Some(JsonParse::Owned(ParsedJson {
                jsonb,
                nonstandard: false,
            })));
        }
    }
    let Some(text) = sql_text(value)? else {
        return Ok(None);
    };
    let origin = value.text_origin();
    if value.is_text() {
        if let Some(parse) = cache_search(ctx, origin, &text) {
            return Ok(Some(JsonParse::Cached(parse)));
        }
    }
    let parse = match codec.parse_document(c_string(&text)) {
        Ok(parse) => Arc::new(parse),
        Err(JsonTextError::Syntax { .. }) => return Err(malformed()),
        Err(JsonTextError::Sql(error)) => return Err(error),
    };
    cache_insert(
        ctx,
        CacheEntry {
            origin: origin.cloned(),
            text,
            parse: Arc::clone(&parse),
        },
    )?;
    Ok(Some(JsonParse::Cached(parse)))
}

/// Output buffer shared with the renderer. A malformed JSONB node marks this
/// buffer, not the SQL callback, until the buffer is actually published.
pub struct JsonOutput {
    bytes: Vec<u8>,
    capacity: usize,
    limit: Option<usize>,
    malformed: bool,
    stopped: bool,
    nomem: bool,
    too_deep: bool,
}

impl JsonOutput {
    fn new(limit: Option<usize>) -> Self {
        Self {
            bytes: Vec::new(),
            capacity: JSON_INITIAL_CAPACITY,
            limit,
            malformed: false,
            stopped: false,
            nomem: false,
            too_deep: false,
        }
    }

    fn ensure(&mut self, additional: usize, raw: bool) -> DbResult<bool> {
        let required = self
            .bytes
            .len()
            .checked_add(additional)
            .ok_or_else(|| DbError::new(ResultCode::NOMEM, "out of memory"))?;
        if required > self.capacity || (raw && required == self.capacity) {
            if self.stopped || (self.malformed && self.capacity == JSON_INITIAL_CAPACITY) {
                return Ok(false);
            }
            let mut grown = if additional < self.capacity {
                self.capacity.saturating_mul(2)
            } else {
                required
                    .saturating_add(self.capacity - self.bytes.len())
                    .saturating_add(10)
            };
            if let Some(limit) = self.limit.filter(|_| !self.malformed) {
                let limit = limit.saturating_add(1);
                if required > limit {
                    return Err(DbError::new(ResultCode::TOOBIG, "string or blob too big"));
                }
                grown = grown.min(limit);
            }
            self.capacity = grown;
        }
        self.bytes.try_reserve(additional)?;
        Ok(true)
    }

    pub fn append(&mut self, bytes: &[u8]) -> DbResult<()> {
        if !bytes.is_empty() && self.ensure(bytes.len(), true)? {
            self.bytes.extend_from_slice(bytes);
        }
        Ok(())
    }

    pub(super) fn reserve_formatted(&mut self, bound: usize) -> DbResult<bool> {
        // SQLite checks the formatting bound, including the terminator, before writing.
        self.ensure(bound, true)
    }

    pub(super) fn append_reserved(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    pub fn push(&mut self, byte: u8) -> DbResult<()> {
        if self.ensure(1, false)? {
            self.bytes.push(byte);
        }
        Ok(())
    }

    pub fn has_render_error(&self) -> bool {
        self.malformed || self.stopped
    }

    fn separator(&mut self) -> DbResult<()> {
        if !matches!(self.bytes.last(), None | Some(b'[' | b'{')) {
            self.push(b',')?;
        }
        Ok(())
    }

    pub fn quote(&mut self, bytes: &[u8]) -> DbResult<()> {
        if !self.ensure(bytes.len().saturating_add(2), true)? {
            return Ok(());
        }
        self.bytes.push(b'"');
        let mut start = 0;
        for (at, &byte) in bytes.iter().enumerate() {
            let extra = match byte {
                b'"' | b'\\' => 3,
                0..=31 => 7,
                _ => continue,
            };
            self.append_reserved(&bytes[start..at]);
            if !self.ensure((bytes.len() - at).saturating_add(extra), false)? {
                return Ok(());
            }
            if extra == 3 {
                self.append_reserved(&[b'\\', byte]);
            } else {
                self.write_control(byte);
            }
            start = at + 1;
        }
        self.append_reserved(&bytes[start..]);
        self.bytes.push(b'"');
        Ok(())
    }

    fn write_control(&mut self, byte: u8) {
        const HEX: &[u8] = b"0123456789abcdef";
        let generic = [
            b'\\',
            b'u',
            b'0',
            b'0',
            HEX[(byte >> 4) as usize],
            HEX[(byte & 15) as usize],
        ];
        self.append_reserved(match byte {
            8 => b"\\b",
            9 => b"\\t",
            10 => b"\\n",
            12 => b"\\f",
            13 => b"\\r",
            _ => &generic,
        });
    }

    pub(super) fn text5_control(&mut self, byte: u8) -> DbResult<bool> {
        let fits = self.ensure(7, false)?;
        if fits {
            self.write_control(byte);
        }
        Ok(fits)
    }

    pub(super) fn mark_malformed(&mut self) {
        self.malformed = true;
    }

    pub(super) fn mark_too_deep(&mut self) {
        self.too_deep = true;
    }

    fn rendered(&mut self, result: Result<(), JsonRenderError>) -> DbResult<()> {
        match result {
            Ok(()) => Ok(()),
            Err(JsonRenderError::Malformed) => {
                self.mark_malformed();
                Ok(())
            }
            Err(JsonRenderError::Sql(error)) => Err(error),
        }
    }

    pub(super) fn stop(&mut self, error: &DbError) {
        self.stopped = true;
        self.nomem |= error.code.primary() == ResultCode::NOMEM;
        self.bytes = Vec::new();
        self.capacity = JSON_INITIAL_CAPACITY;
    }

    fn record(&mut self, ctx: &mut dyn FunctionContext, result: DbResult<()>) {
        if let Err(error) = result {
            self.stop(&error);
            report(ctx, error);
        }
    }

    fn check_result(&self) -> DbResult<bool> {
        if self.nomem {
            Err(DbError::new(ResultCode::NOMEM, "out of memory"))
        } else if self.malformed && !self.too_deep {
            Err(malformed())
        } else {
            Ok(!self.stopped)
        }
    }
}

fn append_blob(codec: &dyn JsonCodec, out: &mut JsonOutput, blob: &[u8]) -> DbResult<()> {
    if codec.is_jsonb(blob) {
        let rendered = codec.render(blob, 0, out);
        out.rendered(rendered)
    } else if out.malformed || out.stopped {
        Ok(())
    } else {
        Err(DbError::new(
            ResultCode::ERROR,
            "JSON cannot hold BLOB values",
        ))
    }
}

fn append_sql_value(
    codec: &dyn JsonCodec,
    out: &mut JsonOutput,
    arg: FunctionValue<'_>,
) -> DbResult<()> {
    if let Some(blob) = arg.borrowed_blob() {
        return append_blob(codec, out, blob);
    }
    if arg.is_text() {
        if let Some(text) = sql_text(arg)? {
            if arg.subtype() == Some(JSON_SUBTYPE) {
                return out.append(&text);
            }
            return out.quote(&text);
        }
    }
    let mut cell = arg.copy_cell()?;
    cell.expand_blob()?;
    match cell.into_value()? {
        Value::Null | Value::NoChange => out.append(b"null"),
        Value::Integer(integer) => {
            let mut bytes = [0; 21];
            let len = core::util::int64_to_text(integer, &mut bytes)?;
            out.append(&bytes[..len])
        }
        Value::IntReal(integer) => append_real(out, integer as f64),
        Value::Real(real) => append_real(out, real),
        Value::Blob(blob) => append_blob(codec, out, &blob),
        _ => Err(DbError::new(
            ResultCode::MISUSE,
            "invalid JSON function value",
        )),
    }
}

fn append_real(out: &mut JsonOutput, real: f64) -> DbResult<()> {
    let mut bytes = [0; 100];
    if out.reserve_formatted(bytes.len())? {
        let n = sqlite3_vsnprintf(
            &mut bytes,
            b"%!0.17g",
            &[PrintfArg::Real(real)],
            &mut PrintfContext::default(),
        )?;
        out.append_reserved(&bytes[..n]);
    }
    Ok(())
}

fn output_for(ctx: &dyn FunctionContext, binary: bool) -> JsonOutput {
    JsonOutput::new((!binary).then(|| ctx.result_length_limit()))
}

fn publish_generated(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    mut out: JsonOutput,
    binary: bool,
    subtype: bool,
) -> DbResult<()> {
    let len = out.bytes.len();
    out.push(0)?;
    if out.check_result()? {
        out.bytes.truncate(len);
        let value = if binary {
            Value::Blob(codec.parse_generated_value(&out.bytes)?)
        } else {
            utf8(out.bytes)
        };
        ctx.set_result(value);
        if subtype {
            ctx.set_result_subtype(JSON_SUBTYPE);
        }
    }
    Ok(())
}

fn json_return_parse(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    parse: JsonParse<'_>,
    binary: bool,
) -> DbResult<()> {
    if binary {
        match parse {
            JsonParse::Owned(parse) => ctx.set_result(Value::Blob(parse.jsonb)),
            parse => ctx.set_result_transient(parse.blob(), None),
        }
    } else {
        let mut out = output_for(ctx, false);
        let rendered = codec.render(parse.blob(), 0, &mut out);
        let result = out.rendered(rendered);
        out.record(ctx, result);
        let len = out.bytes.len();
        out.push(0)?;
        if !out.check_result()? {
            return Ok(());
        }
        out.bytes.truncate(len);
        match parse {
            JsonParse::Owned(parse)
                if out.capacity != JSON_INITIAL_CAPACITY && ctx.statement_aux_data().is_some() =>
            {
                let text = copy_bytes(&out.bytes)?;
                let origin = ctx.set_result_text_with_origin(out.bytes, Encoding::Utf8);
                cache_insert(
                    ctx,
                    CacheEntry {
                        origin,
                        text,
                        parse: Arc::new(parse),
                    },
                )?;
            }
            _ => ctx.set_result(utf8(out.bytes)),
        }
        ctx.set_result_subtype(JSON_SUBTYPE);
    }
    Ok(())
}

fn json_quote_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    arg: FunctionValue<'_>,
) -> DbResult<()> {
    let mut out = output_for(ctx, false);
    let result = append_sql_value(codec, &mut out, arg);
    out.record(ctx, result);
    publish_generated(codec, ctx, out, false, true)
}

fn json_array_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
    binary: bool,
) -> DbResult<()> {
    let mut out = output_for(ctx, binary);
    out.push(b'[')?;
    for arg in args {
        let separator = out.separator();
        out.record(ctx, separator);
        let value = append_sql_value(codec, &mut out, *arg);
        out.record(ctx, value);
    }
    out.push(b']')?;
    publish_generated(codec, ctx, out, binary, true)
}

fn json_object_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
    binary: bool,
) -> DbResult<()> {
    let (pairs, remainder) = args.as_chunks::<2>();
    if !remainder.is_empty() {
        return Err(DbError::new(
            ResultCode::ERROR,
            "json_object() requires an even number of arguments",
        ));
    }
    let mut out = output_for(ctx, binary);
    out.push(b'{')?;
    for &[label, value] in pairs {
        if !label.is_text() {
            return Err(DbError::new(
                ResultCode::ERROR,
                "json_object() labels must be TEXT",
            ));
        }
        let separator = out.separator();
        out.record(ctx, separator);
        let label = sql_text(label)?.map_or(Ok(()), |label| out.quote(&label));
        out.record(ctx, label);
        let colon = out.push(b':');
        out.record(ctx, colon);
        let value = append_sql_value(codec, &mut out, value);
        out.record(ctx, value);
    }
    out.push(b'}')?;
    publish_generated(codec, ctx, out, binary, true)
}

fn path_error(path: &[u8], error: JsonPathError) -> DbError {
    let prefix: &[u8] = match error {
        JsonPathError::Syntax => b"bad JSON path: ",
        JsonPathError::NotArray => b"not an array element: ",
        JsonPathError::Malformed => return malformed(),
        JsonPathError::TooDeep => return DbError::new(ResultCode::ERROR, "JSON path too deep"),
        JsonPathError::Sql(error) => return error,
    };
    let mut msg = Vec::new();
    let size = path
        .len()
        .saturating_mul(2)
        .saturating_add(prefix.len() + 2);
    if let Err(error) = msg.try_reserve(size) {
        return error.into();
    }
    msg.extend_from_slice(prefix);
    msg.push(b'\'');
    for &byte in path {
        msg.push(byte);
        if byte == b'\'' {
            msg.push(byte);
        }
    }
    msg.push(b'\'');
    DbError::from_bytes(ResultCode::ERROR, msg)
}

fn lookup(codec: &dyn JsonCodec, blob: &[u8], path: &[u8]) -> DbResult<Option<JsonLocation>> {
    let rest = path
        .strip_prefix(b"$")
        .ok_or_else(|| path_error(path, JsonPathError::Syntax))?;
    codec
        .lookup(blob, rest)
        .map_err(|error| path_error(path, error))
}

fn json_array_length_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
) -> DbResult<()> {
    let Some(parse) = json_parse_func_arg(codec, ctx, args[0])? else {
        return Ok(());
    };
    let blob = parse.blob();
    let start = if let Some(path) = args.get(1) {
        let Some(path) = sql_text(*path)? else {
            return Ok(());
        };
        let Some(found) = lookup(codec, blob, c_string(&path))? else {
            return Ok(());
        };
        found.value
    } else {
        0
    };
    let mut count = 0;
    if tag(blob, start) == Some(JSONB_ARRAY) {
        if let Some(array) = codec.node(blob, start) {
            let mut offset = array.payload;
            while offset < array.end {
                count += 1;
                let Some(child) = codec.node(blob, offset) else {
                    break;
                };
                offset = child.end;
            }
        }
    }
    ctx.set_result(Value::Integer(count));
    Ok(())
}

fn json_all_alphanum(path: &[u8]) -> bool {
    path.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

fn abbreviated_path(
    ctx: &mut dyn FunctionContext,
    path: &[u8],
    value: FunctionValue<'_>,
) -> DbResult<Vec<u8>> {
    let mut out = output_for(ctx, false);
    let integer = !value.is_text()
        && value.borrowed_blob().is_none()
        && matches!(value.copy_cell()?.into_value()?, Value::Integer(_));
    let parts: [&[u8]; 4] = if integer {
        let sign = if path.first() == Some(&b'-') {
            &b"#"[..]
        } else {
            b""
        };
        [b"[", sign, path, b"]\0"]
    } else if json_all_alphanum(path) {
        [b".", path, b"", b""]
    } else if path.len() >= 3 && path[0] == b'[' && path.last() == Some(&b']') {
        [path, b"", b"", b""]
    } else {
        [b".\"", path, b"\"", b""]
    };
    // SQLite still looks up the path left in the buffer after a write error.
    for part in parts {
        let result = out.append(part);
        out.record(ctx, result);
    }
    let result = out.push(0);
    out.record(ctx, result);
    out.bytes.truncate(c_string(&out.bytes).len());
    Ok(out.bytes)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Extract {
    Text,
    Binary,
    JsonOperator,
    SqlOperator,
}

fn return_node(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    blob: &[u8],
    offset: usize,
    binary: bool,
    subtype: bool,
) -> DbResult<()> {
    let kind = tag(blob, offset).ok_or_else(malformed)?;
    let node = codec.node(blob, offset).ok_or_else(malformed)?;
    match kind {
        JSONB_ARRAY | JSONB_OBJECT if binary => {
            ctx.set_result_transient(&blob[offset..node.end], None);
            if subtype {
                ctx.set_result_subtype(JSON_SUBTYPE);
            }
        }
        JSONB_ARRAY | JSONB_OBJECT => {
            let mut out = output_for(ctx, false);
            let rendered = codec.render(&blob[offset..node.end], 0, &mut out);
            let result = out.rendered(rendered);
            out.record(ctx, result);
            publish_generated(codec, ctx, out, false, subtype)?;
        }
        0..JSONB_ARRAY => ctx.set_result(codec.scalar_value(blob, offset)?),
        _ => return Err(malformed()),
    }
    Ok(())
}

fn json_extract_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
    mode: Extract,
) -> DbResult<()> {
    if args.len() < 2 {
        return Ok(());
    }
    let Some(parse) = json_parse_func_arg(codec, ctx, args[0])? else {
        return Ok(());
    };
    let blob = parse.blob();
    let binary = mode == Extract::Binary;
    let multiple = args.len() > 2;
    let mut out = output_for(ctx, binary);
    if multiple {
        out.push(b'[')?;
    }
    for &arg in &args[1..] {
        let Some(path) = sql_text(arg)? else {
            return Ok(());
        };
        let path = c_string(&path);
        let location = if matches!(mode, Extract::JsonOperator | Extract::SqlOperator)
            && !path.starts_with(b"$")
        {
            codec
                .lookup(blob, &abbreviated_path(ctx, path, arg)?)
                .map_err(|error| {
                    let error = path_error(path, error);
                    // SQLite keeps SQLITE_ERROR but cannot store a diagnostic
                    // whose text itself exceeds SQLITE_LIMIT_LENGTH.
                    if error.code == ResultCode::ERROR
                        && error.message_bytes().len() > ctx.result_length_limit()
                    {
                        DbError::new(ResultCode::ERROR, "")
                    } else {
                        error
                    }
                })?
        } else {
            lookup(codec, blob, path)?
        };
        if !multiple {
            if let Some(location) = location {
                if mode == Extract::JsonOperator {
                    let rendered = codec.render(blob, location.value, &mut out);
                    let result = out.rendered(rendered);
                    out.record(ctx, result);
                    publish_generated(codec, ctx, out, false, true)?;
                } else {
                    return_node(
                        codec,
                        ctx,
                        blob,
                        location.value,
                        binary,
                        mode == Extract::Text,
                    )?;
                }
            }
            return Ok(());
        }
        let separator = out.separator();
        out.record(ctx, separator);
        let result = if let Some(location) = location {
            let rendered = codec.render(blob, location.value, &mut out);
            out.rendered(rendered)
        } else {
            out.append(b"null")
        };
        out.record(ctx, result);
    }
    out.push(b']')?;
    publish_generated(codec, ctx, out, binary, !binary)
}

#[repr(u8)]
enum JsonMergeError {
    BadTarget = 1,
    BadPatch = 2,
    NoMemory = 3,
    TooDeep = 4,
}

fn object_pair(
    codec: &dyn JsonCodec,
    blob: &[u8],
    cursor: usize,
    end: usize,
) -> Option<(u8, JsonNode, JsonNode)> {
    let kind = tag(blob, cursor)?;
    if !(JSONB_TEXT..=JSONB_TEXTRAW).contains(&kind) {
        return None;
    }
    let label = codec.node(blob, cursor)?;
    if label.end >= end {
        return None;
    }
    let value = codec.node(blob, label.end)?;
    (value.end <= end).then_some((kind, label, value))
}

fn json_merge_patch(
    codec: &dyn JsonCodec,
    target: &mut Vec<u8>,
    target_offset: usize,
    patch: &[u8],
    patch_offset: usize,
    depth: usize,
) -> Result<(), JsonMergeError> {
    let target_node = codec
        .node(target, target_offset)
        .ok_or(JsonMergeError::BadTarget)?;
    let patch_node = codec
        .node(patch, patch_offset)
        .ok_or(JsonMergeError::BadPatch)?;
    if tag(patch, patch_offset) != Some(JSONB_OBJECT) {
        return replace_node(
            target,
            target_offset..target_node.end,
            &patch[patch_offset..patch_node.end],
        )
        .map_err(|_| JsonMergeError::NoMemory);
    }

    let start = target_node.payload;
    let mut target_end = target_node.end;
    if tag(target, target_offset) != Some(JSONB_OBJECT) {
        splice(target, start..target_end, &[]).map_err(|_| JsonMergeError::NoMemory)?;
        target[target_offset] = (target[target_offset] & 0xf0) | JSONB_OBJECT;
        target_end = start;
    }
    let mut patch_at = patch_node.payload;
    while patch_at < patch_node.end {
        let (patch_kind, patch_label, patch_value) =
            object_pair(codec, patch, patch_at, patch_node.end).ok_or(JsonMergeError::BadPatch)?;
        let mut target_at = start;
        let mut found = None;
        while target_at < target_end {
            let (target_kind, target_label, target_value) =
                object_pair(codec, target, target_at, target_end)
                    .ok_or(JsonMergeError::BadTarget)?;
            if codec.labels_equal(
                (patch_kind, &patch[patch_label.payload..patch_label.end]),
                (target_kind, &target[target_label.payload..target_label.end]),
            ) {
                found = Some((target_label.end, target_value.end));
                break;
            }
            target_at = target_value.end;
        }
        let value_type = tag(patch, patch_label.end).ok_or(JsonMergeError::BadPatch)?;
        let original_len = target.len();
        match found {
            Some((_, end)) if value_type == 0 => {
                splice(target, target_at..end, &[]).map_err(|_| JsonMergeError::NoMemory)?;
            }
            Some((value, _)) => {
                if depth == JSON_MAX_DEPTH {
                    return Err(JsonMergeError::TooDeep);
                }
                json_merge_patch(codec, target, value, patch, patch_label.end, depth + 1)?;
            }
            None if value_type == JSONB_OBJECT => {
                if depth == JSON_MAX_DEPTH {
                    return Err(JsonMergeError::TooDeep);
                }
                let label = &patch[patch_at..patch_label.end];
                target
                    .try_reserve(label.len() + 1)
                    .map_err(|_| JsonMergeError::NoMemory)?;
                splice(target, target_end..target_end, label)
                    .map_err(|_| JsonMergeError::NoMemory)?;
                let value = target_end + label.len();
                target.insert(value, 0);
                json_merge_patch(codec, target, value, patch, patch_label.end, depth + 1)?;
            }
            None if value_type != 0 => {
                splice(
                    target,
                    target_end..target_end,
                    &patch[patch_at..patch_value.end],
                )
                .map_err(|_| JsonMergeError::NoMemory)?;
            }
            None => {}
        }
        target_end = target_end + target.len() - original_len;
        patch_at = patch_value.end;
    }
    if target_node.end != target_end {
        codec
            .rewrite_payload_size(target, target_offset, target_end - start)
            .map_err(|error| {
                if error.code.primary() == ResultCode::NOMEM {
                    JsonMergeError::NoMemory
                } else {
                    JsonMergeError::BadTarget
                }
            })?;
    }
    Ok(())
}

fn json_patch_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
    binary: bool,
) -> DbResult<()> {
    let Some(target) = json_parse_func_arg(codec, ctx, args[0])? else {
        return Ok(());
    };
    let mut target = target.into_editable()?;
    let Some(patch) = json_parse_func_arg(codec, ctx, args[1])? else {
        return Ok(());
    };
    json_merge_patch(codec, &mut target.jsonb, 0, patch.blob(), 0, 0).map_err(
        |error| match error {
            JsonMergeError::BadTarget | JsonMergeError::BadPatch => malformed(),
            JsonMergeError::NoMemory => DbError::new(ResultCode::NOMEM, "out of memory"),
            JsonMergeError::TooDeep => DbError::new(ResultCode::ERROR, "JSON nested too deep"),
        },
    )?;
    json_return_parse(codec, ctx, JsonParse::Owned(target), binary)
}

fn json_remove_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
    binary: bool,
) -> DbResult<()> {
    let Some(&arg) = args.first() else {
        return Ok(());
    };
    let Some(parse) = json_parse_func_arg(codec, ctx, arg)? else {
        return Ok(());
    };
    if args.len() == 1 {
        return json_return_parse(codec, ctx, parse, binary);
    }
    let mut parse = parse.into_editable()?;
    for &arg in &args[1..] {
        let Some(path) = sql_text(arg)? else {
            return Ok(());
        };
        let path = c_string(&path);
        let Some(rest) = path.strip_prefix(b"$") else {
            return Err(path_error(path, JsonPathError::Syntax));
        };
        if rest.is_empty() {
            return Ok(());
        }
        codec
            .edit(&mut parse.jsonb, rest, JsonEdit::Remove, &[])
            .map_err(|error| path_error(path, error))?;
    }
    json_return_parse(codec, ctx, JsonParse::Owned(parse), binary)
}

fn json_replace_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
    binary: bool,
) -> DbResult<()> {
    json_set_func(codec, ctx, args, binary, JsonEdit::Replace)
}

fn json_set_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
    binary: bool,
    operation: JsonEdit,
) -> DbResult<()> {
    let Some((&arg, rest)) = args.split_first() else {
        return Ok(());
    };
    let (pairs, remainder) = rest.as_chunks::<2>();
    if !remainder.is_empty() {
        return Err(DbError::new(
            ResultCode::ERROR,
            match operation {
                JsonEdit::Insert => "json_insert() needs an odd number of arguments",
                JsonEdit::ArrayInsert => "json_array_insert() needs an odd number of arguments",
                JsonEdit::Replace => "json_replace() needs an odd number of arguments",
                JsonEdit::Set | JsonEdit::Remove => "json_set() needs an odd number of arguments",
            },
        ));
    }
    let Some(parse) = json_parse_func_arg(codec, ctx, arg)? else {
        return Ok(());
    };
    if pairs.is_empty() {
        return json_return_parse(codec, ctx, parse, binary);
    }
    let mut parse = parse.into_editable()?;
    for &[path, value] in pairs {
        let Some(path) = sql_text(path)? else {
            continue;
        };
        let path = c_string(&path);
        let Some(rest) = path.strip_prefix(b"$") else {
            return Err(path_error(path, JsonPathError::Syntax));
        };
        let value = codec.argument_to_jsonb(value)?;
        if rest.is_empty() {
            match operation {
                JsonEdit::Replace | JsonEdit::Set => {
                    let range = 0..parse.jsonb.len();
                    replace_node(&mut parse.jsonb, range, &value)?;
                }
                JsonEdit::ArrayInsert => return Err(path_error(path, JsonPathError::NotArray)),
                JsonEdit::Insert => {}
                JsonEdit::Remove => {
                    return Err(DbError::new(ResultCode::MISUSE, "invalid JSON edit"))
                }
            }
        } else {
            codec
                .edit(&mut parse.jsonb, rest, operation, &value)
                .map_err(|error| path_error(path, error))?;
        }
    }
    json_return_parse(codec, ctx, JsonParse::Owned(parse), binary)
}

fn json_type_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
) -> DbResult<()> {
    let Some(parse) = json_parse_func_arg(codec, ctx, args[0])? else {
        return Ok(());
    };
    let blob = parse.blob();
    let offset = if let Some(&path) = args.get(1) {
        let Some(path) = sql_text(path)? else {
            return Ok(());
        };
        let Some(location) = lookup(codec, blob, c_string(&path))? else {
            return Ok(());
        };
        location.value
    } else {
        0
    };
    let kind = tag(blob, offset).ok_or_else(malformed)?;
    ctx.set_result_transient(JSONB_TYPES[kind as usize], Some(Encoding::Utf8));
    Ok(())
}

fn json_pretty_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
) -> DbResult<()> {
    let Some(parse) = json_parse_func_arg(codec, ctx, args[0])? else {
        return Ok(());
    };
    let indent = args.get(1).map(|&arg| sql_text(arg)).transpose()?.flatten();
    let indent = indent.as_deref().map_or(&b"    "[..], c_string);
    let mut out = output_for(ctx, false);
    let rendered = codec.pretty(parse.blob(), indent, &mut out);
    let result = out.rendered(rendered);
    out.record(ctx, result);
    publish_generated(codec, ctx, out, false, false)
}

fn json_valid_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
) -> DbResult<()> {
    let flags = args.get(1).map_or(1, |arg| arg.int_value());
    if !(1..=15).contains(&flags) {
        return Err(DbError::new(
            ResultCode::ERROR,
            "FLAGS parameter to json_valid() must be between 1 and 15",
        ));
    }
    let arg = args[0];
    if arg.is_null() {
        return Ok(());
    }
    let owned;
    let blob = if let Some(bytes) = arg.borrowed_blob() {
        Some(bytes)
    } else {
        owned = sql_blob(arg)?;
        owned.as_deref()
    };
    let valid = if let Some(blob) = blob.filter(|blob| codec.is_jsonb(blob)) {
        flags & 4 != 0 || (flags & 8 != 0 && codec.validation_error(blob) == 0)
    } else if flags & 3 != 0 {
        let Some(text) = sql_text(arg)? else {
            return Ok(());
        };
        match codec.parse_document(c_string(&text)) {
            Ok(parsed) => flags & 2 != 0 || !parsed.nonstandard,
            Err(JsonTextError::Syntax { .. }) => false,
            Err(JsonTextError::Sql(error)) => return Err(error),
        }
    } else {
        false
    };
    ctx.set_result(Value::Integer(i64::from(valid)));
    Ok(())
}

fn json_error_func(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    arg: FunctionValue<'_>,
) -> DbResult<()> {
    let owned;
    let blob = if let Some(bytes) = arg.borrowed_blob() {
        Some(bytes)
    } else {
        owned = sql_blob(arg)?;
        owned.as_deref()
    };
    let pos = if let Some(bytes) = blob.filter(|blob| codec.is_jsonb(blob)) {
        codec.validation_error(bytes)
    } else {
        let Some(text) = sql_text(arg)? else {
            return Ok(());
        };
        let text = c_string(&text);
        match codec.parse_document(text) {
            Ok(_) => 0,
            Err(JsonTextError::Syntax { offset }) => {
                1 + text[..offset.min(text.len())]
                    .iter()
                    .filter(|&&byte| byte & 0xc0 != 0x80)
                    .count()
            }
            Err(JsonTextError::Sql(error)) => return Err(error),
        }
    };
    ctx.set_result(Value::Integer(pos as i64));
    Ok(())
}

#[derive(Clone, Copy)]
enum Group {
    Array,
    Object,
}

impl Group {
    fn brackets(self) -> (u8, u8) {
        match self {
            Self::Array => (b'[', b']'),
            Self::Object => (b'{', b'}'),
        }
    }
}

fn group_output(
    state: &mut Option<Box<dyn Any + Send>>,
    limit: Option<usize>,
) -> DbResult<&mut JsonOutput> {
    let value = state.get_or_insert_with(|| Box::new(JsonOutput::new(limit)));
    let out = value
        .downcast_mut::<JsonOutput>()
        .ok_or_else(|| DbError::new(ResultCode::MISUSE, "invalid JSON aggregate state"))?;
    out.limit = limit;
    Ok(out)
}

fn group_step(
    ctx: &mut dyn FunctionContext,
    group: Group,
    binary: bool,
    append: impl FnOnce(&mut JsonOutput) -> DbResult<()>,
) -> DbResult<()> {
    let limit = (!binary).then(|| ctx.result_length_limit());
    let out = group_output(ctx.aggregate_state(), limit)?;
    if out.stopped {
        return Ok(());
    }
    let result = (|| {
        if out.bytes.is_empty() {
            out.push(group.brackets().0)?;
        } else if out.bytes.len() > 1 {
            out.push(b',')?;
        }
        append(out)
    })();
    if let Err(error) = &result {
        out.stop(error);
    }
    result
}

fn json_array_step(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    arg: FunctionValue<'_>,
    binary: bool,
) -> DbResult<()> {
    group_step(ctx, Group::Array, binary, |out| {
        append_sql_value(codec, out, arg)
    })
}

fn json_object_step(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    args: &[FunctionValue<'_>],
    binary: bool,
) -> DbResult<()> {
    group_step(ctx, Group::Object, binary, |out| {
        if let Some(label) = sql_text(args[0])? {
            out.quote(c_string(&label))?;
            out.push(b':')?;
            append_sql_value(codec, out, args[1])
        } else {
            if let Some(first) = out.bytes.first_mut() {
                *first = b'@';
            }
            out.append(b"@")
        }
    })
}

fn json_group_inverse(ctx: &mut dyn FunctionContext) -> DbResult<()> {
    let Some(state) = ctx.aggregate_state() else {
        return Ok(());
    };
    let out = state
        .downcast_mut::<JsonOutput>()
        .ok_or_else(|| DbError::new(ResultCode::MISUSE, "invalid JSON aggregate state"))?;
    let mut in_string = false;
    let mut depth = 0;
    let mut offset = 1;
    while let Some(&byte) = out.bytes.get(offset) {
        match byte {
            b',' if !in_string && depth == 0 => {
                let len = out.bytes.len();
                out.bytes.copy_within(offset + 1.., 1);
                out.bytes.truncate(len - offset);
                return Ok(());
            }
            b'"' => in_string = !in_string,
            b'\\' => offset += 1,
            b'[' | b'{' if !in_string => depth += 1,
            b']' | b'}' if !in_string => depth -= 1,
            _ => {}
        }
        offset += 1;
    }
    out.bytes.truncate(1);
    Ok(())
}

fn strip_null_keys(bytes: &mut Vec<u8>) {
    bytes[0] = b'{';
    let (mut src, mut dest) = (1, 1);
    let mut in_string = false;
    while let Some(&byte) = bytes.get(src) {
        src += 1;
        if byte == b'@' && !in_string {
            if bytes.get(src) == Some(&b',') {
                src += 1;
            } else if bytes[dest - 1] == b',' {
                dest -= 1;
            }
        } else {
            bytes[dest] = byte;
            dest += 1;
            if byte == b'"' {
                in_string = !in_string;
            } else if byte == b'\\' {
                if let Some(&escaped) = bytes.get(src) {
                    bytes[dest] = escaped;
                    src += 1;
                    dest += 1;
                }
            }
        }
    }
    bytes.truncate(dest);
}

fn aggregate_value(
    codec: &dyn JsonCodec,
    out: &mut JsonOutput,
    group: Group,
    binary: bool,
    finalize: bool,
) -> DbResult<Option<Value>> {
    let used = out.bytes.len();
    if let Err(error) = out.append(&[group.brackets().1, 0]) {
        out.stop(&error);
        return Err(error);
    }
    match out.check_result() {
        Ok(true) => {}
        Ok(false) => return Ok(None),
        Err(error) => {
            out.bytes = Vec::new();
            out.capacity = JSON_INITIAL_CAPACITY;
            return Err(error);
        }
    }
    out.bytes.pop();
    let result = (|| {
        let has_null_keys = out.bytes.first() == Some(&b'@');
        if binary && !has_null_keys {
            return Ok(Value::Blob(codec.parse_generated_value(&out.bytes)?));
        }
        let mut text = if finalize {
            std::mem::take(&mut out.bytes)
        } else {
            copy_bytes(&out.bytes)?
        };
        if has_null_keys {
            strip_null_keys(&mut text);
        }
        if binary {
            Ok(Value::Blob(codec.parse_generated_value(&text)?))
        } else {
            Ok(utf8(text))
        }
    })();
    out.bytes.truncate(used);
    result.map(Some)
}

fn group_compute(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    group: Group,
    binary: bool,
    finalize: bool,
) -> DbResult<()> {
    let limit = (!binary).then(|| ctx.result_length_limit());
    if let Some(state) = ctx.aggregate_state() {
        let out = state
            .downcast_mut::<JsonOutput>()
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "invalid JSON aggregate state"))?;
        out.limit = limit;
        if let Some(value) = aggregate_value(codec, out, group, binary, finalize)? {
            ctx.set_result(value);
            if !binary || matches!(group, Group::Object) {
                ctx.set_result_subtype(JSON_SUBTYPE);
            }
        }
    } else {
        let (bytes, encoding): (&[u8], _) = match (group, binary) {
            (Group::Array, true) => (&[JSONB_ARRAY], None),
            (Group::Object, true) => (&[JSONB_OBJECT], None),
            (Group::Array, false) => (b"[]", Some(Encoding::Utf8)),
            (Group::Object, false) => (b"{}", Some(Encoding::Utf8)),
        };
        ctx.set_result_transient(bytes, encoding);
        ctx.set_result_subtype(JSON_SUBTYPE);
    }
    Ok(())
}

fn json_array_compute(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    binary: bool,
    finalize: bool,
) -> DbResult<()> {
    group_compute(codec, ctx, Group::Array, binary, finalize)
}

fn json_array_value(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    binary: bool,
) -> DbResult<()> {
    json_array_compute(codec, ctx, binary, false)
}

fn json_array_final(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    binary: bool,
) -> DbResult<()> {
    json_array_compute(codec, ctx, binary, true)
}

fn json_object_compute(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    binary: bool,
    finalize: bool,
) -> DbResult<()> {
    group_compute(codec, ctx, Group::Object, binary, finalize)
}

fn json_object_value(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    binary: bool,
) -> DbResult<()> {
    json_object_compute(codec, ctx, binary, false)
}

fn json_object_final(
    codec: &dyn JsonCodec,
    ctx: &mut dyn FunctionContext,
    binary: bool,
) -> DbResult<()> {
    json_object_compute(codec, ctx, binary, true)
}

pub const JEACH_KEY: usize = 0;
pub const JEACH_VALUE: usize = 1;
pub const JEACH_TYPE: usize = 2;
pub const JEACH_ATOM: usize = 3;
pub const JEACH_ID: usize = 4;
pub const JEACH_PARENT: usize = 5;
pub const JEACH_FULLKEY: usize = 6;
pub const JEACH_PATH: usize = 7;
pub const JEACH_JSON: usize = 8;
pub const JEACH_ROOT: usize = 9;

pub struct JsonEachConstraint {
    pub column: usize,
    pub usable: bool,
    pub equality: bool,
}

pub struct JsonEachOrder {
    pub column: i32,
    pub descending: bool,
}

pub struct JsonEachPlan {
    pub index_number: u8,
    /// Constraint indexes to use as xFilter arguments 1 and 2, with omit set.
    pub arguments: [Option<usize>; 2],
    pub estimated_cost: Option<f64>,
    pub order_by_consumed: bool,
}

#[derive(Clone)]
pub struct JsonEachModule {
    codec: Arc<dyn JsonCodec>,
    binary: bool,
    recursive: bool,
}

impl JsonEachModule {
    pub const SCHEMA: &'static [u8] =
        b"CREATE TABLE x(key,value,type,atom,id,parent,fullkey,path,json HIDDEN,root HIDDEN)";
    pub const VERSION: i32 = 0;
    pub const INNOCUOUS: bool = true;
    pub const EPONYMOUS_ONLY: bool = true;

    pub fn connect(&self) -> JsonEachConnection {
        JsonEachConnection(self.clone())
    }
}

pub trait JsonEachRegistry {
    fn register_json_module(&mut self, name: &'static [u8], module: JsonEachModule)
        -> DbResult<()>;
}

pub fn sqlite3_json_vtab_register(
    registry: &mut dyn JsonEachRegistry,
    codec: Arc<dyn JsonCodec>,
    name: &[u8],
) -> DbResult<bool> {
    for (module_name, binary, recursive) in [
        (&b"json_each"[..], false, false),
        (&b"json_tree"[..], false, true),
        (&b"jsonb_each"[..], true, false),
        (&b"jsonb_tree"[..], true, true),
    ] {
        if name.eq_ignore_ascii_case(module_name) {
            registry.register_json_module(
                module_name,
                JsonEachModule {
                    codec,
                    binary,
                    recursive,
                },
            )?;
            return Ok(true);
        }
    }
    Ok(false)
}

pub struct JsonEachConnection(JsonEachModule);

impl JsonEachConnection {
    pub fn best_index(
        &self,
        constraints: &[JsonEachConstraint],
        order: &[JsonEachOrder],
    ) -> DbResult<JsonEachPlan> {
        let mut arguments = [None; 2];
        let mut unusable = [false; 2];
        for (index, constraint) in constraints.iter().enumerate() {
            let slot = match constraint.column {
                JEACH_JSON => 0,
                JEACH_ROOT => 1,
                _ => continue,
            };
            if !constraint.usable {
                unusable[slot] = true;
            } else if constraint.equality {
                arguments[slot] = Some(index);
            }
        }
        if (0..2).any(|i| unusable[i] && arguments[i].is_none()) {
            return Err(DbError::new(
                ResultCode::CONSTRAINT,
                "unusable JSON table constraint",
            ));
        }
        let has_json = arguments[0].is_some();
        if !has_json {
            arguments[1] = None;
        }
        let index_number = if !has_json {
            0
        } else if arguments[1].is_some() {
            3
        } else {
            1
        };
        Ok(JsonEachPlan {
            index_number,
            arguments,
            estimated_cost: has_json.then_some(1.0),
            order_by_consumed: order
                .first()
                .is_some_and(|term| term.column < 0 && !term.descending),
        })
    }

    pub fn open(&self) -> JsonEachCursor {
        JsonEachCursor {
            module: self.0.clone(),
            scan: JsonEachScan::default(),
        }
    }
}

struct JsonParent {
    head: usize,
    value: usize,
    end: usize,
    path_len: usize,
    key: i64,
}

#[derive(Default)]
struct JsonEachScan {
    blob: Vec<u8>,
    source_text: Option<Vec<u8>>,
    parents: Vec<JsonParent>,
    path: Vec<u8>,
    root_len: usize,
    root_key: u32,
    rowid: u32,
    pos: usize,
    end: usize,
    kind: u8,
}

pub struct JsonEachCursor {
    module: JsonEachModule,
    scan: JsonEachScan,
}

impl JsonEachCursor {
    fn reset(&mut self) {
        self.scan = JsonEachScan::default();
    }

    pub fn filter(&mut self, index_number: u8, args: &[FunctionValue<'_>]) -> DbResult<()> {
        self.reset();
        let result = self.init_filter(index_number, args);
        if result.is_err() {
            self.reset();
        }
        result
    }

    fn init_filter(&mut self, index_number: u8, args: &[FunctionValue<'_>]) -> DbResult<()> {
        if index_number == 0 {
            return Ok(());
        }
        let (arg, root) = match (index_number, args) {
            (1, [arg]) => (*arg, None),
            (3, [arg, root]) => (*arg, Some(*root)),
            _ => {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "invalid JSON table scan arguments",
                ))
            }
        };
        let codec = &*self.module.codec;
        let binary = if let Some(blob) = arg.borrowed_blob() {
            if codec.is_jsonb(blob) {
                Some(copy_bytes(blob)?)
            } else {
                None
            }
        } else {
            sql_blob(arg)?.filter(|blob| codec.is_jsonb(blob))
        };
        if let Some(blob) = binary {
            self.scan.blob = blob;
        } else {
            let Some(text) = sql_text(arg)? else {
                return Ok(());
            };
            let parse = match codec.parse_document(c_string(&text)) {
                Ok(parsed) => parsed,
                Err(JsonTextError::Syntax { .. }) => return Err(malformed()),
                Err(JsonTextError::Sql(error)) => return Err(error),
            };
            self.scan.blob = parse.jsonb;
            self.scan.source_text = Some(text);
        }
        let path = if let Some(root) = root {
            let Some(path) = sql_text(root)? else {
                return Ok(());
            };
            path
        } else {
            copy_bytes(b"$")?
        };
        let path = c_string(&path);
        let Some(rest) = path.strip_prefix(b"$") else {
            return Err(path_error(path, JsonPathError::Syntax));
        };
        let mut offset = 0;
        if !rest.is_empty() {
            let location = match codec.lookup(&self.scan.blob, rest) {
                Ok(Some(location)) => location,
                Ok(None) => return Ok(()),
                Err(JsonPathError::Sql(error)) => return Err(error),
                Err(_) => return Err(path_error(path, JsonPathError::Syntax)),
            };
            offset = location.value;
            if let Some(label) = location.label {
                self.scan.pos = label;
                self.scan.kind = JSONB_OBJECT;
            } else {
                self.scan.pos = offset;
                self.scan.kind = JSONB_ARRAY;
                self.scan.root_key = location.array_index;
            }
        }
        self.scan.path = copy_bytes(path)?;
        self.scan.root_len = path.len();
        let blob = &self.scan.blob;
        let node = codec.node(blob, offset).unwrap_or(JsonNode {
            payload: offset,
            end: offset,
        });
        self.scan.end = node.end;
        if !self.module.recursive {
            if let Some(kind) = tag(blob, offset).filter(|&kind| kind >= JSONB_ARRAY) {
                self.scan.pos = node.payload;
                self.scan.kind = kind;
                self.scan.parents.try_reserve(1)?;
                self.scan.parents.push(JsonParent {
                    head: self.scan.pos,
                    value: offset,
                    end: node.end,
                    path_len: 0,
                    key: 0,
                });
            }
        }
        Ok(())
    }

    pub fn eof(&self) -> bool {
        self.scan.pos >= self.scan.end
    }

    fn skip_label(&self) -> usize {
        let scan = &self.scan;
        if scan.kind == JSONB_OBJECT {
            if let Some(label) = self.module.codec.node(&scan.blob, scan.pos) {
                if label.end < scan.blob.len() {
                    return label.end;
                }
            }
        }
        scan.pos
    }

    fn append_path_name(&mut self) -> DbResult<()> {
        let scan = &mut self.scan;
        if scan.kind == JSONB_ARRAY {
            let Some(parent) = scan.parents.last() else {
                return Err(malformed());
            };
            let mut buffer = [0; 32];
            let length = sqlite3_vsnprintf(
                &mut buffer,
                b"[%lld]",
                &[PrintfArg::Integer(parent.key)],
                &mut PrintfContext::default(),
            )?;
            scan.path.try_reserve(length)?;
            scan.path.extend_from_slice(&buffer[..length]);
        } else {
            let label = self.module.codec.node(&scan.blob, scan.pos);
            let bytes = label.map_or(&[][..], |node| &scan.blob[node.payload..node.end]);
            let simple = bytes.first().is_some_and(u8::is_ascii_alphabetic)
                && bytes.iter().all(u8::is_ascii_alphanumeric);
            scan.path.try_reserve(if simple {
                bytes.len().saturating_add(1)
            } else {
                bytes.len().saturating_mul(2).saturating_add(3)
            })?;
            scan.path.push(b'.');
            if simple {
                scan.path.extend_from_slice(bytes);
            } else {
                scan.path.push(b'"');
                let raw = tag(&scan.blob, scan.pos) == Some(JSONB_TEXTRAW);
                let mut iter = bytes.iter().copied().peekable();
                while let Some(byte) = iter.next() {
                    if byte == b'\\' && !raw && iter.peek().is_some() {
                        scan.path.push(byte);
                        if let Some(escaped) = iter.next() {
                            scan.path.push(escaped);
                        }
                    } else {
                        if matches!(byte, b'"' | b'\\') {
                            scan.path.push(b'\\');
                        }
                        scan.path.push(byte);
                    }
                }
                scan.path.push(b'"');
            }
        }
        Ok(())
    }

    fn malformed_input(&mut self) -> DbError {
        self.reset();
        malformed()
    }

    pub fn advance(&mut self) -> DbResult<()> {
        if self.eof() {
            return Ok(());
        }
        let offset = self.skip_label();
        let Some(node) = self.module.codec.node(&self.scan.blob, offset) else {
            return Err(self.malformed_input());
        };
        let recursive = self.module.recursive;
        if recursive
            && matches!(
                tag(&self.scan.blob, offset),
                Some(JSONB_ARRAY | JSONB_OBJECT)
            )
        {
            self.scan.parents.try_reserve(1)?;
            let path_len = self.scan.path.len();
            if self.scan.kind != 0 && !self.scan.parents.is_empty() {
                self.append_path_name()?;
            }
            self.scan.parents.push(JsonParent {
                head: self.scan.pos,
                value: offset,
                end: node.end,
                path_len,
                key: -1,
            });
            self.scan.pos = node.payload;
        } else {
            self.scan.pos = node.end;
        }
        if recursive {
            while self
                .scan
                .parents
                .last()
                .is_some_and(|parent| self.scan.pos >= parent.end)
            {
                if let Some(parent) = self.scan.parents.pop() {
                    self.scan.path.truncate(parent.path_len);
                }
            }
            self.scan.kind = self
                .scan
                .parents
                .last()
                .and_then(|parent| tag(&self.scan.blob, parent.value))
                .unwrap_or(0);
        }
        if self.scan.kind == JSONB_ARRAY {
            if let Some(parent) = self.scan.parents.last_mut() {
                parent.key += 1;
            }
        }
        self.scan.rowid += 1;
        Ok(())
    }

    fn path_length(&self) -> usize {
        let scan = &self.scan;
        if self.module.recursive && scan.rowid == 0 && scan.path.len() >= 2 {
            for end in (1..scan.path.len()).rev() {
                if matches!(scan.path[end], b'[' | b'.')
                    && matches!(
                        self.module.codec.lookup(&scan.blob, &scan.path[1..end]),
                        Ok(Some(_))
                    )
                {
                    return end;
                }
            }
            1
        } else {
            scan.path.len()
        }
    }

    pub fn column(&mut self, ctx: &mut dyn FunctionContext, column: usize) -> DbResult<()> {
        if self.eof() {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "JSON cursor is not positioned",
            ));
        }
        let scan = &self.scan;
        let codec = &*self.module.codec;
        match column {
            JEACH_KEY
                if scan.parents.is_empty() && (scan.root_len == 1 || !self.module.recursive) => {}
            JEACH_KEY => match scan.kind {
                JSONB_OBJECT => return_node(codec, ctx, &scan.blob, scan.pos, false, false)?,
                JSONB_ARRAY => ctx.set_result(Value::Integer(
                    scan.parents
                        .last()
                        .map_or(i64::from(scan.root_key), |parent| parent.key),
                )),
                _ => return Err(malformed()),
            },
            JEACH_VALUE => {
                return_node(
                    codec,
                    ctx,
                    &scan.blob,
                    self.skip_label(),
                    self.module.binary,
                    true,
                )?;
            }
            JEACH_TYPE => {
                let kind = tag(&scan.blob, self.skip_label()).ok_or_else(malformed)?;
                ctx.set_result_transient(JSONB_TYPES[kind as usize], Some(Encoding::Utf8));
            }
            JEACH_ATOM => {
                let offset = self.skip_label();
                if tag(&scan.blob, offset).ok_or_else(malformed)? < JSONB_ARRAY {
                    return_node(codec, ctx, &scan.blob, offset, false, false)?;
                }
            }
            JEACH_ID => ctx.set_result(Value::Integer(scan.pos as i64)),
            JEACH_PARENT => {
                if self.module.recursive {
                    if let Some(parent) = scan.parents.last() {
                        ctx.set_result(Value::Integer(parent.head as i64));
                    }
                }
            }
            JEACH_FULLKEY => {
                let base = scan.path.len();
                if !scan.parents.is_empty() {
                    self.append_path_name()?;
                }
                ctx.set_result_transient(&self.scan.path, Some(Encoding::Utf8));
                self.scan.path.truncate(base);
            }
            JEACH_PATH => {
                ctx.set_result_transient(&scan.path[..self.path_length()], Some(Encoding::Utf8))
            }
            JEACH_ROOT => {
                ctx.set_result_transient(&scan.path[..scan.root_len], Some(Encoding::Utf8))
            }
            JEACH_JSON => {
                if let Some(text) = &scan.source_text {
                    ctx.set_result_transient(c_string(text), Some(Encoding::Utf8));
                } else {
                    ctx.set_result_transient(&scan.blob, None);
                }
            }
            _ => {
                return Err(DbError::new(
                    ResultCode::MISUSE,
                    "unknown JSON table column",
                ))
            }
        }
        Ok(())
    }

    pub fn rowid(&self) -> i64 {
        i64::from(self.scan.rowid)
    }
}

#[derive(Clone, Copy)]
enum Scalar {
    Remove,
    Array,
    ArrayLength,
    ErrorPosition,
    Extract(Extract),
    Set(JsonEdit),
    Object,
    Patch,
    Pretty,
    Quote,
    Replace,
    Type,
    Valid,
}

impl Scalar {
    fn invoke(
        self,
        codec: &dyn JsonCodec,
        ctx: &mut dyn FunctionContext,
        args: &[FunctionValue<'_>],
        binary: bool,
    ) -> DbResult<()> {
        match self {
            Self::Remove => json_remove_func(codec, ctx, args, binary),
            Self::Array => json_array_func(codec, ctx, args, binary),
            Self::ArrayLength => json_array_length_func(codec, ctx, args),
            Self::ErrorPosition => json_error_func(codec, ctx, args[0]),
            Self::Extract(mode) => json_extract_func(codec, ctx, args, mode),
            Self::Set(edit) => json_set_func(codec, ctx, args, binary, edit),
            Self::Object => json_object_func(codec, ctx, args, binary),
            Self::Patch => json_patch_func(codec, ctx, args, binary),
            Self::Pretty => json_pretty_func(codec, ctx, args),
            Self::Quote => json_quote_func(codec, ctx, args[0]),
            Self::Replace => json_replace_func(codec, ctx, args, binary),
            Self::Type => json_type_func(codec, ctx, args),
            Self::Valid => json_valid_func(codec, ctx, args),
        }
    }
}

pub fn sqlite3_register_json_functions(
    registry: &mut FuncDefHash,
    codec: Arc<dyn JsonCodec>,
) -> DbResult<()> {
    use Scalar::*;

    type ScalarEntry = (&'static [u8], i16, bool, bool, bool, Scalar);

    // The booleans record cache use, output subtype and input subtype, respectively.
    let scalars: &[ScalarEntry] = &[
        (b"json", 1, true, true, false, Remove),
        (b"jsonb", 1, true, false, false, Remove),
        (b"json_array", -1, false, true, true, Array),
        (b"jsonb_array", -1, false, true, true, Array),
        (
            b"json_array_insert",
            -1,
            true,
            true,
            true,
            Set(JsonEdit::ArrayInsert),
        ),
        (
            b"jsonb_array_insert",
            -1,
            true,
            false,
            true,
            Set(JsonEdit::ArrayInsert),
        ),
        (b"json_array_length", 1, true, false, false, ArrayLength),
        (b"json_array_length", 2, true, false, false, ArrayLength),
        (b"json_error_position", 1, true, false, false, ErrorPosition),
        (
            b"json_extract",
            -1,
            true,
            true,
            false,
            Extract(self::Extract::Text),
        ),
        (
            b"jsonb_extract",
            -1,
            true,
            false,
            false,
            Extract(self::Extract::Binary),
        ),
        (
            b"->",
            2,
            true,
            true,
            false,
            Extract(self::Extract::JsonOperator),
        ),
        (
            b"->>",
            2,
            true,
            false,
            false,
            Extract(self::Extract::SqlOperator),
        ),
        (b"json_insert", -1, true, true, true, Set(JsonEdit::Insert)),
        (
            b"jsonb_insert",
            -1,
            true,
            false,
            true,
            Set(JsonEdit::Insert),
        ),
        (b"json_object", -1, false, true, true, Object),
        (b"jsonb_object", -1, false, true, true, Object),
        (b"json_patch", 2, true, true, false, Patch),
        (b"jsonb_patch", 2, true, false, false, Patch),
        (b"json_pretty", 1, true, false, false, Pretty),
        (b"json_pretty", 2, true, false, false, Pretty),
        (b"json_quote", 1, false, true, true, Quote),
        (b"json_remove", -1, true, true, false, Remove),
        (b"jsonb_remove", -1, true, false, false, Remove),
        (b"json_replace", -1, true, true, true, Replace),
        (b"jsonb_replace", -1, true, false, true, Replace),
        (b"json_set", -1, true, true, true, Set(JsonEdit::Set)),
        (b"jsonb_set", -1, true, false, true, Set(JsonEdit::Set)),
        (b"json_type", 1, true, false, false, Type),
        (b"json_type", 2, true, false, false, Type),
        (b"json_valid", 1, true, false, false, Valid),
        (b"json_valid", 2, true, false, false, Valid),
    ];
    for &(name, arity, cache, writes_subtype, reads_subtype, function) in scalars {
        let codec = Arc::clone(&codec);
        let binary = name.starts_with(b"jsonb");
        registry.insert(FuncDef::builtin(
            Arc::from(name),
            arity,
            BuiltinFunction::Json {
                cache,
                reads_subtype,
                writes_subtype,
            },
            FunctionImplementation::Scalar(Arc::new(move |ctx, args| {
                if let Err(error) = function.invoke(&*codec, ctx, args, binary) {
                    report(ctx, error);
                }
            })),
        ))?;
    }
    for (name, arity, group, binary) in [
        (&b"json_group_array"[..], 1, Group::Array, false),
        (&b"jsonb_group_array"[..], 1, Group::Array, true),
        (&b"json_group_object"[..], 2, Group::Object, false),
        (&b"jsonb_group_object"[..], 2, Group::Object, true),
    ] {
        let step_codec = Arc::clone(&codec);
        let value_codec = Arc::clone(&codec);
        let final_codec = Arc::clone(&codec);
        registry.insert(FuncDef::builtin(
            Arc::from(name),
            arity,
            BuiltinFunction::Aggregate {
                needs_collation: false,
                flags: SQLITE_FUNC_CONSTANT | SQLITE_SUBTYPE | SQLITE_RESULT_SUBTYPE,
            },
            FunctionImplementation::Aggregate {
                step: Arc::new(move |ctx, args| {
                    let step = match group {
                        Group::Array => json_array_step(&*step_codec, ctx, args[0], binary),
                        Group::Object => json_object_step(&*step_codec, ctx, args, binary),
                    };
                    if let Err(error) = step {
                        report(ctx, error);
                    }
                }),
                finalize: Arc::new(move |ctx| {
                    let finish = match group {
                        Group::Array => json_array_final(&*final_codec, ctx, binary),
                        Group::Object => json_object_final(&*final_codec, ctx, binary),
                    };
                    if let Err(error) = finish {
                        report(ctx, error);
                    }
                }),
                window: Some(WindowCallbacks {
                    value: Arc::new(move |ctx| {
                        let value = match group {
                            Group::Array => json_array_value(&*value_codec, ctx, binary),
                            Group::Object => json_object_value(&*value_codec, ctx, binary),
                        };
                        if let Err(error) = value {
                            report(ctx, error);
                        }
                    }),
                    inverse: Arc::new(move |ctx, _| {
                        if let Err(error) = json_group_inverse(ctx) {
                            report(ctx, error);
                        }
                    }),
                }),
            },
        ))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{FuncDestructor, ResolvedCollation};
    use core::vdbemem::{Mem, ValueSettings};

    const MALFORMED_CHILD: &[u8] = b"\x8b\x0f\0\0\0\0\0\0\0";
    const TRUNCATED_CHILD: &[u8] = b"\x8b\xdb\xff\xff\0\0\0\0\0";
    const DANGLING_LABEL: &[u8] = b"\x8c\x77abcdefg";
    const OPEN_FRAGMENT: &[u8] = b"\x831234567[";
    const OOM_VALUE: &[u8] = b"\x83abcdefgh";

    struct FixtureCodec;

    fn depth_document() -> Vec<u8> {
        [vec![b'['; JSON_MAX_DEPTH], vec![b']'; JSON_MAX_DEPTH]].concat()
    }

    fn depth_result() -> Vec<u8> {
        // The parser has reserved headers for 1001 arrays but has not closed any.
        (0..=JSON_MAX_DEPTH)
            .flat_map(|i| [0xdb, ((4003 - i) >> 8) as u8, (4003 - i) as u8])
            .collect()
    }

    fn header(kind: u8, size: usize) -> Vec<u8> {
        match size {
            0..=11 => vec![kind | (size as u8) << 4],
            12..=255 => vec![kind | 0xc0, size as u8],
            _ => vec![kind | 0xd0, (size >> 8) as u8, size as u8],
        }
    }

    impl JsonCodec for FixtureCodec {
        fn parse_document(&self, text: &[u8]) -> Result<ParsedJson, JsonTextError> {
            let jsonb = if text == depth_document() {
                let mut node = Vec::new();
                for _ in 0..JSON_MAX_DEPTH {
                    let mut array = header(JSONB_ARRAY, node.len());
                    array.extend_from_slice(&node);
                    node = array;
                }
                node
            } else if text == b"null" {
                vec![0]
            } else {
                return Err(JsonTextError::Syntax { offset: 0 });
            };
            Ok(ParsedJson {
                jsonb,
                nonstandard: false,
            })
        }

        fn parse_generated_value(&self, text: &[u8]) -> DbResult<Vec<u8>> {
            let deep = depth_document();
            assert_eq!(text, [&b"["[..], &deep, b",", &deep, b"]"].concat());
            Ok(depth_result())
        }

        fn is_jsonb(&self, blob: &[u8]) -> bool {
            tag(blob, 0).is_some_and(|tag| tag <= JSONB_OBJECT)
                && self
                    .node(blob, 0)
                    .is_some_and(|node| node.end == blob.len())
        }

        fn validation_error(&self, blob: &[u8]) -> usize {
            if blob == MALFORMED_CHILD {
                2
            } else {
                0
            }
        }

        fn node(&self, blob: &[u8], offset: usize) -> Option<JsonNode> {
            let (width, size) = match blob.get(offset)? >> 4 {
                n @ 0..=11 => (1, usize::from(n)),
                12 => (2, usize::from(*blob.get(offset + 1)?)),
                13 => (
                    3,
                    usize::from(u16::from_be_bytes([
                        *blob.get(offset + 1)?,
                        *blob.get(offset + 2)?,
                    ])),
                ),
                _ => return None,
            };
            let payload = offset + width;
            let end = payload + size;
            (end <= blob.len()).then_some(JsonNode { payload, end })
        }

        fn render(
            &self,
            blob: &[u8],
            offset: usize,
            out: &mut JsonOutput,
        ) -> Result<(), JsonRenderError> {
            assert_eq!(offset, 0);
            match blob {
                MALFORMED_CHILD => {
                    out.push(b'[')?;
                    Err(JsonRenderError::Malformed)
                }
                OPEN_FRAGMENT => Ok(out.append(b"1234567[")?),
                OOM_VALUE => Err(JsonRenderError::Sql(DbError::new(
                    ResultCode::NOMEM,
                    "out of memory",
                ))),
                _ if tag(blob, offset) == Some(JSONB_ARRAY) => Ok(out.append(&depth_document())?),
                _ => panic!("unexpected rendering fixture {blob:?}"),
            }
        }

        fn pretty(&self, _: &[u8], _: &[u8], _: &mut JsonOutput) -> Result<(), JsonRenderError> {
            panic!("unexpected pretty-printing fixture")
        }

        fn lookup(&self, blob: &[u8], path: &[u8]) -> Result<Option<JsonLocation>, JsonPathError> {
            let value = match path {
                b"" => 0,
                b"[0]" => self.node(blob, 0).ok_or(JsonPathError::Malformed)?.payload,
                _ => return Err(JsonPathError::Syntax),
            };
            Ok(Some(JsonLocation {
                value,
                label: None,
                array_index: 0,
            }))
        }

        fn edit(
            &self,
            _: &mut Vec<u8>,
            _: &[u8],
            _: JsonEdit,
            _: &[u8],
        ) -> Result<(), JsonPathError> {
            panic!("unexpected path-edit fixture")
        }

        fn scalar_value(&self, blob: &[u8], offset: usize) -> DbResult<Value> {
            let node = self.node(blob, offset).ok_or_else(malformed)?;
            assert_eq!(tag(blob, offset), Some(JSONB_TEXT));
            Ok(utf8(copy_bytes(&blob[node.payload..node.end])?))
        }

        fn argument_to_jsonb(&self, _: FunctionValue<'_>) -> DbResult<Vec<u8>> {
            panic!("unexpected SQL-to-binary argument fixture")
        }

        fn labels_equal(&self, left: (u8, &[u8]), right: (u8, &[u8])) -> bool {
            left == right
        }

        fn rewrite_payload_size(
            &self,
            blob: &mut Vec<u8>,
            offset: usize,
            size: usize,
        ) -> DbResult<()> {
            let width = match blob[offset] >> 4 {
                0..=11 => 1,
                12 => 2,
                13 => 3,
                _ => panic!("unexpected payload size fixture"),
            };
            let kind = blob[offset] & 15;
            splice(blob, offset..offset + width, &header(kind, size))
        }
    }

    #[derive(Default)]
    struct Context {
        result: Option<Value>,
        error: Option<DbError>,
        subtype: Option<u8>,
        limit: Option<usize>,
        state: Option<Box<dyn Any + Send>>,
    }

    impl FunctionContext for Context {
        fn result_length_limit(&self) -> usize {
            self.limit
                .unwrap_or(core::sqlitelimit::SQLITE_MAX_LENGTH as usize)
        }
        fn set_result(&mut self, value: Value) {
            self.result = Some(value);
            self.subtype = None;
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
            panic!("JSON does not return pointers");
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
        fn aggregate_state(&mut self) -> &mut Option<Box<dyn Any + Send>> {
            &mut self.state
        }
        fn collation(&self) -> Option<ResolvedCollation<'_>> {
            None
        }
    }

    fn mem(value: Value) -> Mem<'static> {
        Mem::from_value(value, ValueSettings::default())
    }

    fn text(bytes: &[u8]) -> Mem<'static> {
        mem(utf8(bytes.to_vec()))
    }

    fn blob(bytes: &[u8]) -> Mem<'static> {
        mem(Value::Blob(bytes.to_vec()))
    }

    fn builtins() -> FuncDefHash {
        let mut registry = FuncDefHash::default();
        sqlite3_register_json_functions(&mut registry, Arc::new(FixtureCodec)).unwrap();
        registry
    }

    fn native_builtins() -> FuncDefHash {
        let mut registry = FuncDefHash::default();
        sqlite3_register_json_functions(&mut registry, Arc::new(crate::NativeJsonCodec)).unwrap();
        registry
    }

    #[test]
    fn aggregate_step_reports_formatting_errors_immediately() {
        let registry = native_builtins();
        let def = registry.overloads(b"json_group_array").next().unwrap();
        let FunctionImplementation::Aggregate { step, .. } = &def.implementation else {
            panic!("missing group array step");
        };
        let mut full_label = b"\xcc\x22\xc9\x20".to_vec();
        full_label.extend(b"\\v".repeat(16));
        for (input, limit) in [
            (blob(b"\x4c\x340x1"), 64),
            (mem(Value::Real(1.5)), 64),
            (blob(&full_label), 99),
        ] {
            let mut ctx = Context {
                limit: Some(limit),
                ..Context::default()
            };
            step(&mut ctx, &[input.callback_value()]);
            assert_eq!(ctx.error.unwrap().code, ResultCode::TOOBIG);
        }
    }

    #[test]
    fn null_key_marker_checks_exact_capacity_in_the_aggregate_step() {
        let registry = native_builtins();
        let def = registry.overloads(b"json_group_object").next().unwrap();
        let FunctionImplementation::Aggregate { step, .. } = &def.implementation else {
            panic!("missing group object step");
        };
        for (size, error) in [(90, None), (91, Some(ResultCode::TOOBIG))] {
            let mut ctx = Context {
                limit: Some(98),
                ..Context::default()
            };
            step(
                &mut ctx,
                &[
                    text(b"k").callback_value(),
                    text(&[b'x'; 91][..size]).callback_value(),
                ],
            );
            assert!(ctx.error.is_none());
            step(
                &mut ctx,
                &[
                    mem(Value::Null).callback_value(),
                    mem(Value::Integer(0)).callback_value(),
                ],
            );
            assert_eq!(ctx.error.map(|error| error.code), error);
        }
    }

    #[test]
    fn jsonb_group_object_tags_nonempty_results_but_jsonb_group_array_does_not() {
        let registry = native_builtins();
        let label = text(b"k");
        let value = mem(Value::Integer(1));
        for (name, args, expected, bytes) in [
            (
                &b"jsonb_group_object"[..],
                &[label.callback_value(), value.callback_value()][..],
                Some(JSON_SUBTYPE),
                &b"\x4c\x17k\x131"[..],
            ),
            (
                b"jsonb_group_array",
                &[value.callback_value()][..],
                None,
                &b"\x2b\x131"[..],
            ),
        ] {
            let def = registry.overloads(name).next().unwrap();
            let FunctionImplementation::Aggregate {
                step,
                finalize,
                window: Some(window),
            } = &def.implementation
            else {
                panic!("missing JSON window callbacks");
            };
            let mut ctx = Context::default();
            step(&mut ctx, args);
            for compute in [&window.value, finalize] {
                compute(&mut ctx);
                assert!(ctx.error.is_none());
                assert_eq!(ctx.result, Some(Value::Blob(bytes.to_vec())));
                assert_eq!(ctx.subtype, expected);
            }
        }
    }

    fn scalar(registry: &FuncDefHash, name: &[u8], args: &[&Mem<'_>]) -> DbResult<Mem<'static>> {
        let def = registry
            .overloads(name)
            .find(|def| def.arity == -1 || def.arity == args.len() as i16)
            .unwrap();
        let args = args
            .iter()
            .map(|mem| mem.callback_value())
            .collect::<Vec<_>>();
        let mut out = mem(Value::Null);
        out.call_scalar(def, &args, None)?;
        Ok(out)
    }

    #[test]
    fn aggregate_defers_malformed_render_to_value_and_final_but_signals_blob_and_oom() {
        let registry = builtins();
        for (name, object) in [
            (&b"json_group_array"[..], false),
            (&b"json_group_object"[..], true),
        ] {
            let def = registry.overloads(name).next().unwrap();
            let FunctionImplementation::Aggregate {
                step,
                finalize,
                window: Some(window),
            } = &def.implementation
            else {
                panic!("missing window callbacks")
            };
            let label = text(b"label");
            let step_value = |ctx: &mut Context, value: &Mem<'_>| {
                if object {
                    step(ctx, &[label.callback_value(), value.callback_value()]);
                } else {
                    step(ctx, &[value.callback_value()]);
                }
            };
            for compute in [&window.value, finalize] {
                let mut ctx = Context::default();
                step_value(&mut ctx, &blob(MALFORMED_CHILD));
                assert!(ctx.error.is_none());
                step_value(&mut ctx, &mem(Value::Integer(2)));
                assert!(ctx.error.is_none());
                compute(&mut ctx);
                assert_eq!(ctx.error, Some(malformed()));
                assert!(ctx.result.is_none());
            }
            let mut ctx = Context::default();
            step_value(&mut ctx, &blob(b"not JSONB"));
            assert_eq!(
                ctx.error.unwrap().message_bytes(),
                b"JSON cannot hold BLOB values"
            );
            let mut ctx = Context::default();
            step_value(&mut ctx, &blob(OOM_VALUE));
            assert_eq!(ctx.error.unwrap().code, ResultCode::NOMEM);
        }
    }

    #[test]
    fn multi_extract_discards_deferred_error_on_null_and_reports_later_bad_path() {
        let registry = builtins();
        let input = blob(MALFORMED_CHILD);
        let root = text(b"$");
        let value = scalar(
            &registry,
            b"json_extract",
            &[&input, &root, &mem(Value::Null)],
        )
        .unwrap();
        assert!(value.is_null());
        let invalid = text(b"oops");
        let bad_path = scalar(&registry, b"json_extract", &[&input, &root, &invalid])
            .err()
            .unwrap();
        assert_eq!(bad_path.message_bytes(), b"bad JSON path: 'oops'");
        let pending = scalar(&registry, b"json_extract", &[&input, &root, &root])
            .err()
            .unwrap();
        assert_eq!(pending, malformed());
    }

    #[test]
    fn binary_multi_extract_publishes_the_generated_bytes_at_the_depth_boundary() {
        let registry = builtins();
        let input = text(&depth_document());
        let root = text(b"$");
        let value = scalar(&registry, b"jsonb_extract", &[&input, &root, &root]).unwrap();
        assert_eq!(value.into_value().unwrap(), Value::Blob(depth_result()));
    }

    fn cursor(binary: bool, recursive: bool) -> JsonEachCursor {
        JsonEachModule {
            codec: Arc::new(FixtureCodec),
            binary,
            recursive,
        }
        .connect()
        .open()
    }

    #[test]
    fn dangling_final_label_is_used_as_the_value_and_advances_to_eof() {
        let mut scan = cursor(false, false);
        scan.filter(1, &[blob(DANGLING_LABEL).callback_value()])
            .unwrap();
        assert!(!scan.eof());
        for column in [JEACH_KEY, JEACH_VALUE] {
            let mut ctx = Context::default();
            scan.column(&mut ctx, column).unwrap();
            assert_eq!(ctx.result, Some(utf8(b"abcdefg".to_vec())));
        }
        scan.advance().unwrap();
        assert!(scan.eof());
    }

    #[test]
    fn selected_reserved_tag_and_undecodable_header_have_zero_each_rows() {
        let mut scan = cursor(false, false);
        let path = text(b"$[0]");
        for fixture in [MALFORMED_CHILD, TRUNCATED_CHILD] {
            scan.filter(3, &[blob(fixture).callback_value(), path.callback_value()])
                .unwrap();
            assert!(scan.eof());
        }
    }

    #[test]
    fn array_separator_uses_the_last_byte_of_a_subtyped_fragment() {
        let registry = builtins();
        let quoted = scalar(&registry, b"json_quote", &[&blob(OPEN_FRAGMENT)]).unwrap();
        assert_eq!(quoted.subtype(), Some(JSON_SUBTYPE));
        let result = scalar(
            &registry,
            b"json_array",
            &[&quoted, &mem(Value::Integer(1))],
        )
        .unwrap();
        assert_eq!(result.into_value().unwrap(), utf8(b"[1234567[1]".to_vec()));
    }

    #[test]
    fn window_inverse_removes_null_key_marker_without_touching_escaped_text() {
        let registry = builtins();
        let def = registry.overloads(b"json_group_object").next().unwrap();
        let FunctionImplementation::Aggregate {
            step,
            finalize,
            window: Some(window),
        } = &def.implementation
        else {
            panic!("missing window callbacks")
        };
        let mut ctx = Context::default();
        step(
            &mut ctx,
            &[
                mem(Value::Null).callback_value(),
                blob(b"invalid").callback_value(),
            ],
        );
        step(
            &mut ctx,
            &[
                text(b"x").callback_value(),
                text(b"@,\\\"").callback_value(),
            ],
        );
        (window.value)(&mut ctx);
        assert_eq!(ctx.result, Some(utf8(br#"{"x":"@,\\\""}"#.to_vec())));
        (window.inverse)(&mut ctx, &[]);
        finalize(&mut ctx);
        assert_eq!(ctx.result, Some(utf8(br#"{"x":"@,\\\""}"#.to_vec())));
        assert!(ctx.error.is_none());
    }

    #[test]
    fn merge_patch_deletes_nulls_recursively_and_keeps_surviving_label_order() {
        let registry = builtins();
        let target = blob(b"\x8c\x17a\x131\x17b\x132");
        let patch = blob(b"\xcc\x0d\x17a\0\x17b\x133\x17c\x3c\x17k\0");
        let out = scalar(&registry, b"jsonb_patch", &[&target, &patch]).unwrap();
        assert_eq!(
            out.into_value().unwrap(),
            Value::Blob(b"\x7c\x17b\x133\x17c\x0c".to_vec())
        );
    }
}
