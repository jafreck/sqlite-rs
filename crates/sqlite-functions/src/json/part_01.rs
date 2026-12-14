//! Byte-oriented JSON5 parser, JSONB codec, and path operations.

#![forbid(unsafe_code)]

use super::part_02::{
    JsonCodec, JsonEdit, JsonLocation, JsonNode, JsonOutput, JsonPathError, JsonRenderError,
    JsonTextError, ParsedJson,
};
use core::global::{json_id_continue, json_id_start};
use core::printf::{sqlite3_vsnprintf, PrintfArg, PrintfContext};
use core::sqliteint::{DbError, DbResult, Encoding, FunctionValue, ResultCode, Value};
use core::utf::{append_one_utf8_character, utf8_read_limited};
use core::util::atof;
use std::{borrow::Cow, ops::Range};

const NULL: u8 = 0;
const TRUE: u8 = 1;
const FALSE: u8 = 2;
const INT: u8 = 3;
const INT5: u8 = 4;
const FLOAT: u8 = 5;
const FLOAT5: u8 = 6;
const TEXT: u8 = 7;
const TEXTJ: u8 = 8;
const TEXT5: u8 = 9;
const TEXTRAW: u8 = 10;
const ARRAY: u8 = 11;
const OBJECT: u8 = 12;
const MAX_DEPTH: usize = 1000;
const JSON_SUBTYPE: u8 = b'J';
const INVALID_CHAR: u32 = 0x99999;

/// Native implementation of the codec used by the JSON SQL functions and cursors.
#[derive(Clone, Copy, Debug, Default)]
pub struct NativeJsonCodec;

fn malformed() -> DbError {
    DbError::new(ResultCode::ERROR, "malformed JSON")
}

fn too_deep() -> DbError {
    DbError::new(ResultCode::ERROR, "JSON nested too deep")
}

fn nomem() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn push<T>(items: &mut Vec<T>, item: T) -> DbResult<()> {
    items.try_reserve(1)?;
    items.push(item);
    Ok(())
}

fn c_string(bytes: &[u8]) -> &[u8] {
    &bytes[..bytes
        .iter()
        .position(|&byte| byte == 0)
        .unwrap_or(bytes.len())]
}

fn byte(bytes: &[u8], at: usize) -> u8 {
    bytes.get(at).copied().unwrap_or(0)
}

fn tag(byte: u8) -> u8 {
    byte & 15
}

fn header_width(first: u8) -> usize {
    match first >> 4 {
        0..=11 => 1,
        12 => 2,
        13 => 3,
        14 => 5,
        _ => 9,
    }
}

fn header(kind: u8, size: usize, width: Option<usize>) -> DbResult<([u8; 9], usize)> {
    let size = u32::try_from(size).map_err(|_| nomem())?;
    let width = width.unwrap_or(match size {
        0..=11 => 1,
        12..=255 => 2,
        256..=65535 => 3,
        _ => 5,
    });
    let mut bytes = [0; 9];
    let be = size.to_be_bytes();
    let code = match width {
        1 => size as u8,
        2 => {
            bytes[1] = be[3];
            12
        }
        3 => {
            bytes[1..3].copy_from_slice(&be[2..]);
            13
        }
        5 => {
            bytes[1..5].copy_from_slice(&be);
            14
        }
        9 => {
            bytes[5..9].copy_from_slice(&be);
            15
        }
        _ => return Err(malformed()),
    };
    bytes[0] = kind | (code << 4);
    Ok((bytes, width))
}

fn node(blob: &[u8], at: usize) -> Option<JsonNode> {
    let first = *blob.get(at)?;
    let width = header_width(first);
    let payload = at.checked_add(width)?;
    let field = blob.get(at + 1..payload)?;
    let size = match field {
        [] => u32::from(first >> 4),
        [a] => u32::from(*a),
        [a, b] => u32::from(u16::from_be_bytes([*a, *b])),
        [a, b, c, d] | [0, 0, 0, 0, a, b, c, d] => u32::from_be_bytes([*a, *b, *c, *d]),
        _ => return None,
    };
    let end = payload.checked_add(size as usize)?;
    (end <= blob.len()).then_some(JsonNode { payload, end })
}

fn append_node(blob: &mut Vec<u8>, kind: u8, size: usize, payload: Option<&[u8]>) -> DbResult<()> {
    let (bytes, width) = header(kind, size, None)?;
    let additional = width
        .checked_add(payload.map_or(0, <[u8]>::len))
        .ok_or_else(nomem)?;
    blob.try_reserve(additional)?;
    blob.extend_from_slice(&bytes[..width]);
    if let Some(data) = payload {
        blob.extend_from_slice(data);
    }
    Ok(())
}

pub(super) fn replace_bytes(blob: &mut Vec<u8>, range: Range<usize>, bytes: &[u8]) -> DbResult<()> {
    let old_len = blob.len();
    let old_size = range.len();
    let tail = range.start + bytes.len();
    if bytes.len() > old_size {
        let growth = bytes.len() - old_size;
        blob.try_reserve(growth)?;
        blob.resize(old_len + growth, 0);
        blob.copy_within(range.end..old_len, tail);
    } else if bytes.len() < old_size {
        blob.copy_within(range.end..old_len, tail);
        blob.truncate(old_len - (old_size - bytes.len()));
    }
    blob[range.start..tail].copy_from_slice(bytes);
    Ok(())
}

fn rewrite_size(blob: &mut Vec<u8>, at: usize, size: usize) -> DbResult<()> {
    let first = *blob.get(at).ok_or_else(malformed)?;
    let end = at + header_width(first);
    if end > blob.len() {
        return Err(malformed());
    }
    let (bytes, width) = header(tag(first), size, None)?;
    replace_bytes(blob, at..end, &bytes[..width])
}

fn json_space(b: u8) -> bool {
    matches!(b, b'\t' | b'\n' | b'\r' | b' ')
}

fn skip_json_space(text: &[u8], mut at: usize) -> usize {
    while json_space(byte(text, at)) {
        at += 1;
    }
    at
}

fn json5_whitespace(mut text: &[u8]) -> usize {
    let original = text.len();
    loop {
        let size = match text {
            [b'\t'..=b'\r' | b' ', ..] => 1,
            [0xc2, 0xa0, ..] => 2,
            [0xe1, 0x9a, 0x80, ..]
            | [0xe2, 0x80, 0x80..=0x8a | 0xa8 | 0xa9 | 0xaf, ..]
            | [0xe2, 0x81, 0x9f, ..]
            | [0xe3, 0x80, 0x80, ..]
            | [0xef, 0xbb, 0xbf, ..] => 3,
            [b'/', b'*', rest @ ..] => match rest.windows(2).position(|pair| pair == b"*/") {
                Some(end) => end + 4,
                None => break,
            },
            [b'/', b'/', rest @ ..] => {
                let mut end = 0;
                while end < rest.len() {
                    match &rest[end..] {
                        [b'\r' | b'\n', ..] => {
                            end += 1;
                            break;
                        }
                        [0xe2, 0x80, 0xa8 | 0xa9, ..] => {
                            end += 3;
                            break;
                        }
                        _ => end += 1,
                    }
                }
                end + 2
            }
            _ => break,
        };
        text = &text[size..];
    }
    original - text.len()
}

fn hex_digits(text: &[u8], count: usize) -> bool {
    text.get(..count)
        .is_some_and(|digits| digits.iter().all(u8::is_ascii_hexdigit))
}

fn hex_digit(digit: u8) -> u32 {
    (u32::from(digit) + 9 * u32::from((digit >> 6) & 1)) & 15
}

fn hex_value(digits: &[u8]) -> u32 {
    digits
        .iter()
        .fold(0, |value, &b| (value << 4) | hex_digit(b))
}

fn skip_lines(mut text: &[u8]) -> usize {
    let len = text.len();
    loop {
        let size = match text {
            [b'\\', b'\r', b'\n', ..] => 3,
            [b'\\', b'\r' | b'\n', ..] => 2,
            [b'\\', 0xe2, 0x80, 0xa8 | 0xa9, ..] => 4,
            _ => break,
        };
        text = &text[size..];
    }
    len - text.len()
}

fn unescape(text: &[u8]) -> (u32, usize) {
    let Some(&escape) = text.get(1) else {
        return (INVALID_CHAR, text.len());
    };
    let ch = match escape {
        b'u' if text.len() >= 6 => {
            let high = hex_value(&text[2..6]);
            if (0xd800..=0xdbff).contains(&high)
                && text[6..].starts_with(b"\\u")
                && text.len() >= 12
            {
                let low = hex_value(&text[8..12]);
                if (0xdc00..=0xdfff).contains(&low) {
                    return (0x10000 + ((high & 0x3ff) << 10) + (low & 0x3ff), 12);
                }
            }
            return (high, 6);
        }
        b'x' if text.len() >= 4 => return (hex_value(&text[2..4]), 4),
        b'u' | b'x' => return (INVALID_CHAR, text.len()),
        b'b' => 8,
        b'f' => 12,
        b'n' => 10,
        b'r' => 13,
        b't' => 9,
        b'v' => 11,
        b'0' if !byte(text, 2).is_ascii_digit() => 0,
        b'\'' | b'"' | b'/' | b'\\' => u32::from(escape),
        b'\r' | b'\n' | 0xe2 => {
            let skipped = skip_lines(text);
            return match text.get(skipped) {
                _ if skipped == 0 => (INVALID_CHAR, text.len()),
                None => (0, skipped),
                Some(b'\\') => {
                    let (ch, width) = unescape(&text[skipped..]);
                    (ch, skipped + width)
                }
                Some(_) => {
                    let (ch, width) = utf8_read_limited(&text[skipped..]).expect("nonempty text");
                    (ch, skipped + width)
                }
            };
        }
        _ => INVALID_CHAR,
    };
    (ch, 2)
}

#[derive(Clone, Copy)]
enum Token {
    Value(usize),
    Open(Frame),
    Punctuation(u8, usize),
    End,
    Invalid(usize),
}

#[derive(Clone, Copy)]
enum State {
    ArrayValue,
    ArrayAfter,
    ObjectKey,
    ObjectColon,
    ObjectValue,
    ObjectAfter,
}

#[derive(Clone, Copy)]
struct Frame {
    state: State,
    at: usize,
    start: usize,
    payload: usize,
}

struct Parser<'a> {
    text: &'a [u8],
    input_len: usize,
    blob: Vec<u8>,
    nonstandard: bool,
}

impl<'a> Parser<'a> {
    fn new(text: &'a [u8]) -> Self {
        Self {
            text: c_string(text),
            input_len: text.len(),
            blob: Vec::new(),
            nonstandard: false,
        }
    }

    fn at(&self, at: usize) -> u8 {
        byte(self.text, at)
    }

    fn append(&mut self, kind: u8, range: Range<usize>) -> DbResult<()> {
        let payload = &self.text[range];
        append_node(&mut self.blob, kind, payload.len(), Some(payload))
    }

    fn read(&mut self, mut at: usize, depth: usize) -> DbResult<Token> {
        loop {
            at = skip_json_space(self.text, at);
            let c = self.at(at);
            if !matches!(c, 0x0b | 0x0c | b'/' | 0xc2 | 0xe1 | 0xe2 | 0xe3 | 0xef) {
                break;
            }
            let skipped = json5_whitespace(&self.text[at..]);
            if skipped == 0 {
                return Ok(Token::Invalid(at));
            }
            self.nonstandard = true;
            at += skipped;
        }
        let c = self.at(at);
        match c {
            b'[' | b'{' => {
                let (kind, state) = if c == b'[' {
                    (ARRAY, State::ArrayValue)
                } else {
                    (OBJECT, State::ObjectKey)
                };
                let start = self.blob.len();
                append_node(&mut self.blob, kind, self.input_len - at, None)?;
                if depth == MAX_DEPTH {
                    return Ok(Token::Invalid(at));
                }
                Ok(Token::Open(Frame {
                    state,
                    at: at + 1,
                    start,
                    payload: self.blob.len(),
                }))
            }
            b'"' | b'\'' => self.string(at, c),
            b'+' | b'-' | b'.' | b'0'..=b'9' => self.number(at, c),
            b'}' | b']' | b',' | b':' => Ok(Token::Punctuation(c, at)),
            0 => Ok(Token::End),
            _ => {
                let tail = &self.text[at..];
                for (word, kind) in [(&b"true"[..], TRUE), (b"false", FALSE), (b"null", NULL)] {
                    if tail.starts_with(word) && !byte(tail, word.len()).is_ascii_alphanumeric() {
                        push(&mut self.blob, kind)?;
                        return Ok(Token::Value(at + word.len()));
                    }
                }
                for word in [&b"inf"[..], b"infinity", b"nan", b"qnan", b"snan"] {
                    if ascii_prefix(tail, word) && !byte(tail, word.len()).is_ascii_alphanumeric() {
                        self.nonstandard = true;
                        if word[0] == b'i' {
                            append_node(&mut self.blob, FLOAT, 5, Some(b"9e999"))?;
                        } else {
                            push(&mut self.blob, NULL)?;
                        }
                        return Ok(Token::Value(at + word.len()));
                    }
                }
                Ok(Token::Invalid(at))
            }
        }
    }

    fn string(&mut self, start: usize, delimiter: u8) -> DbResult<Token> {
        self.nonstandard |= delimiter == b'\'';
        let mut kind = TEXT;
        let mut at = start + 1;
        loop {
            let c = self.at(at);
            match c {
                b if b == delimiter => {
                    self.append(kind, start + 1..at)?;
                    return Ok(Token::Value(at + 1));
                }
                b'\\' => {
                    at += 1;
                    let tail = &self.text[at..];
                    match tail {
                        [b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't', ..] => {
                            kind = kind.max(TEXTJ);
                        }
                        [b'u', digits @ ..] if hex_digits(digits, 4) => {
                            kind = kind.max(TEXTJ);
                        }
                        [b'\'' | b'v' | b'\n', ..] | [0xe2, 0x80, 0xa8 | 0xa9, ..] => {
                            kind = TEXT5;
                            self.nonstandard = true;
                        }
                        [b'0', ..] if !byte(tail, 1).is_ascii_digit() => {
                            kind = TEXT5;
                            self.nonstandard = true;
                        }
                        [b'x', digits @ ..] if hex_digits(digits, 2) => {
                            kind = TEXT5;
                            self.nonstandard = true;
                        }
                        [b'\r', ..] => {
                            at += usize::from(byte(tail, 1) == b'\n');
                            kind = TEXT5;
                            self.nonstandard = true;
                        }
                        _ => return Ok(Token::Invalid(at)),
                    }
                }
                0 => return Ok(Token::Invalid(at)),
                1..=31 => {
                    kind = TEXT5;
                    self.nonstandard = true;
                }
                b'"' => kind = TEXT5,
                _ => {}
            }
            at += 1;
        }
    }

    fn number(&mut self, start: usize, first: u8) -> DbResult<Token> {
        let sign = matches!(first, b'+' | b'-');
        let digits = start + usize::from(sign);
        let mut kind = INT;
        self.nonstandard |= first == b'+';
        if first == b'.' {
            if !self.at(start + 1).is_ascii_digit() {
                return Ok(Token::Invalid(start));
            }
            kind = FLOAT5;
            self.nonstandard = true;
        } else if sign && !self.at(digits).is_ascii_digit() {
            let tail = &self.text[digits..];
            if ascii_prefix(tail, b"inf") {
                let payload: &[u8] = if first == b'-' { b"-9e999" } else { b"9e999" };
                append_node(&mut self.blob, FLOAT, payload.len(), Some(payload))?;
                self.nonstandard = true;
                return Ok(Token::Value(
                    digits
                        + if ascii_prefix(tail, b"infinity") {
                            8
                        } else {
                            3
                        },
                ));
            }
            if self.at(digits) != b'.' {
                return Ok(Token::Invalid(start));
            }
            kind = INT5;
            self.nonstandard = true;
        } else if self.at(digits) == b'0' {
            if self.at(digits + 1).is_ascii_digit() {
                return Ok(Token::Invalid(start + 1));
            }
            if matches!(self.at(digits + 1), b'x' | b'X') && self.at(digits + 2).is_ascii_hexdigit()
            {
                let mut end = digits + 3;
                while self.at(end).is_ascii_hexdigit() {
                    end += 1;
                }
                self.nonstandard = true;
                self.append(INT5, start + usize::from(first == b'+')..end)?;
                return Ok(Token::Value(end));
            }
        }

        let mut end = start + 1;
        let mut exponent = false;
        loop {
            match self.at(end) {
                b'0'..=b'9' => {}
                b'.' if kind < FLOAT => kind += 2,
                b'.' => return Ok(Token::Invalid(end)),
                b'e' | b'E' => {
                    if self.at(end - 1) < b'0' {
                        if end >= start + 2 && self.at(end - 2).is_ascii_digit() {
                            self.nonstandard = true;
                            kind = FLOAT5;
                        } else {
                            return Ok(Token::Invalid(end));
                        }
                    }
                    if exponent {
                        return Ok(Token::Invalid(end));
                    }
                    kind = FLOAT + ((kind - INT) & 1);
                    exponent = true;
                    end += usize::from(matches!(self.at(end + 1), b'+' | b'-'));
                    if !self.at(end + 1).is_ascii_digit() {
                        return Ok(Token::Invalid(end));
                    }
                }
                _ => break,
            }
            end += 1;
        }
        if self.at(end - 1) < b'0' {
            if end >= start + 2 && self.at(end - 2).is_ascii_digit() {
                self.nonstandard = true;
                kind = FLOAT5;
            } else {
                return Ok(Token::Invalid(end));
            }
        }
        self.append(kind, start + usize::from(first == b'+')..end)?;
        Ok(Token::Value(end))
    }

    fn identifier(&mut self, at: usize) -> DbResult<Option<usize>> {
        let start = at + json5_whitespace(&self.text[at..]);
        let mut kind = TEXT;
        if !json_id_start(self.at(start)) && !self.identifier_escape(start, &mut kind) {
            return Ok(None);
        }
        let mut end = start + 1;
        while (json_id_continue(self.at(end)) && json5_whitespace(&self.text[end..]) == 0)
            || self.identifier_escape(end, &mut kind)
        {
            end += 1;
        }
        self.append(kind, start..end)?;
        self.nonstandard = true;
        Ok(Some(end))
    }

    fn identifier_escape(&self, at: usize, kind: &mut u8) -> bool {
        if let [b'\\', b'u', rest @ ..] = &self.text[at..] {
            if hex_digits(rest, 4) {
                *kind = TEXTJ;
                return true;
            }
        }
        false
    }

    fn close(&mut self, frame: Frame, at: usize) -> DbResult<Token> {
        let size = self.blob.len() - frame.payload;
        rewrite_size(&mut self.blob, frame.start, size)?;
        Ok(Token::Value(at + 1))
    }

    fn translate(&mut self) -> DbResult<Token> {
        let mut frames = Vec::new();
        let mut token = self.read(0, 0)?;
        let mut mark = 0;
        loop {
            if let Token::Open(frame) = token {
                push(&mut frames, frame)?;
                mark = self.blob.len();
                token = self.read(frame.at, frames.len())?;
                continue;
            }
            let Some(mut frame) = frames.pop() else {
                return Ok(token);
            };
            let close = match (frame.state, token) {
                (State::ArrayValue, Token::Punctuation(b']', end))
                | (State::ObjectKey, Token::Punctuation(b'}', end)) => {
                    self.nonstandard |= self.blob.len() != frame.payload;
                    Some(end)
                }
                (State::ArrayValue, Token::Value(end)) => {
                    frame.state = State::ArrayAfter;
                    frame.at = skip_json_space(self.text, end);
                    None
                }
                (State::ObjectKey, token_in) => {
                    let end = if let Token::Value(end) = token_in {
                        let label = tag(self.blob[mark]);
                        if (TEXT..=TEXTRAW).contains(&label) {
                            Some(end)
                        } else if json_id_start(
                            self.at(frame.at + json5_whitespace(&self.text[frame.at..])),
                        ) {
                            self.blob.truncate(mark);
                            self.identifier(frame.at)?
                        } else {
                            None
                        }
                    } else {
                        self.identifier(frame.at)?
                    };
                    if let Some(end) = end {
                        frame.state = State::ObjectColon;
                        frame.at = skip_json_space(self.text, end);
                        None
                    } else {
                        token = match token_in {
                            Token::Invalid(at) => Token::Invalid(at),
                            Token::Value(_) => Token::Invalid(frame.at),
                            _ => {
                                Token::Invalid(frame.at + json5_whitespace(&self.text[frame.at..]))
                            }
                        };
                        mark = frame.start;
                        continue;
                    }
                }
                (State::ObjectColon, Token::Punctuation(b':', end)) => {
                    frame.state = State::ObjectValue;
                    frame.at = end + 1;
                    None
                }
                (State::ObjectValue, Token::Value(end)) => {
                    frame.state = State::ObjectAfter;
                    frame.at = skip_json_space(self.text, end);
                    None
                }
                (State::ArrayAfter | State::ObjectAfter, Token::Punctuation(b',', end)) => {
                    frame.state = match frame.state {
                        State::ArrayAfter => State::ArrayValue,
                        _ => State::ObjectKey,
                    };
                    frame.at = end + 1;
                    None
                }
                (State::ArrayAfter, Token::Punctuation(b']', end))
                | (State::ObjectAfter, Token::Punctuation(b'}', end)) => Some(end),
                (state, token_in) => {
                    token = match (state, token_in) {
                        (State::ArrayAfter | State::ObjectAfter, _) => Token::Invalid(frame.at),
                        (_, Token::Invalid(at)) => Token::Invalid(at),
                        _ => Token::Invalid(frame.at),
                    };
                    mark = frame.start;
                    continue;
                }
            };
            if let Some(end) = close {
                mark = frame.start;
                token = self.close(frame, end)?;
            } else {
                push(&mut frames, frame)?;
                mark = self.blob.len();
                token = self.read(frame.at, frames.len())?;
            }
        }
    }
}

fn ascii_prefix(text: &[u8], prefix: &[u8]) -> bool {
    text.get(..prefix.len())
        .is_some_and(|bytes| bytes.eq_ignore_ascii_case(prefix))
}

fn parse_document(text: &[u8]) -> Result<ParsedJson, JsonTextError> {
    let mut parser = Parser::new(text);
    let end = match parser.translate().map_err(JsonTextError::Sql)? {
        Token::Value(end) => end,
        Token::Punctuation(_, offset) | Token::Invalid(offset) => {
            return Err(JsonTextError::Syntax { offset });
        }
        Token::End => return Err(JsonTextError::Syntax { offset: 0 }),
        Token::Open(_) => unreachable!("translation resolves all open frames"),
    };
    let mut end = skip_json_space(parser.text, end);
    if end != parser.text.len() {
        end += json5_whitespace(&parser.text[end..]);
        if end != parser.text.len() {
            return Err(JsonTextError::Syntax { offset: end });
        }
        parser.nonstandard = true;
    }
    Ok(ParsedJson {
        jsonb: parser.blob,
        nonstandard: parser.nonstandard,
    })
}

fn validate_float(blob: &[u8], node: usize, start: usize, end: usize, extended: bool) -> usize {
    let mut at = start;
    let mut seen = 0;
    if blob[at] == b'-' {
        at += 1;
    }
    if end - at < 2 {
        return node + 1;
    }
    match blob[at] {
        b'.' => {
            if !extended || !blob[at + 1].is_ascii_digit() {
                return at + 1;
            }
            at += 2;
            seen = 1;
        }
        b'0' if !extended => {
            if end - at < 3 || !matches!(blob[at + 1], b'.' | b'e' | b'E') {
                return at + 1;
            }
            at += 1;
        }
        b'0' if blob[at + 1].is_ascii_digit() => return at + 1,
        _ => {}
    }
    while at < end {
        match blob[at] {
            b'0'..=b'9' => {}
            b'.' if seen == 0 => {
                if !extended && (at + 1 == end || !blob[at + 1].is_ascii_digit()) {
                    return at + 1;
                }
                seen = 1;
            }
            b'e' | b'E' if seen != 2 => {
                if at == start || (at == start + 1 && blob[start] == b'-') || at + 1 == end {
                    return at + 1;
                }
                if matches!(blob[at + 1], b'+' | b'-') {
                    at += 1;
                    if at + 1 == end {
                        return at + 1;
                    }
                }
                seen = 2;
            }
            _ => return at + 1,
        }
        at += 1;
    }
    if seen == 0 {
        node + 1
    } else {
        0
    }
}

fn string_byte_ok(c: u8) -> bool {
    c > 31 && !matches!(c, b'"' | b'\\')
}

fn validate_text(payload: &[u8], kind: u8) -> Option<usize> {
    let mut at = 0;
    while at < payload.len() {
        match payload[at] {
            c if string_byte_ok(c) || (kind == TEXT5 && c != b'\\') => {}
            b'\\' if kind != TEXT => match &payload[at + 1..] {
                [b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' | 0, ..] => at += 1,
                [b'u', digits @ ..] if hex_digits(digits, 4) => at += 1,
                [b'u', ..] | [] => return Some(at),
                _ if kind == TEXT5 => {
                    let (ch, width) = unescape(&payload[at..]);
                    if ch == INVALID_CHAR {
                        return Some(at);
                    }
                    at += width - 1;
                }
                _ => return Some(at),
            },
            _ => return Some(at),
        }
        at += 1;
    }
    None
}

fn validation_error_at(blob: &[u8], at: usize, end: usize, depth: usize) -> usize {
    let Some(bounds) = node(blob, at).filter(|bounds| bounds.end == end && depth <= MAX_DEPTH)
    else {
        return at + 1;
    };
    let kind = tag(blob[at]);
    let start = bounds.payload;
    let payload = &blob[start..end];
    match kind {
        NULL..=FALSE => {
            if bounds.end - at == 1 {
                0
            } else {
                at + 1
            }
        }
        INT => {
            let digits = payload.strip_prefix(b"-").unwrap_or(payload);
            let start = end - digits.len();
            if digits.is_empty() {
                at + 1
            } else if digits.len() > 1 && digits[0] == b'0' {
                start + 1
            } else {
                digits
                    .iter()
                    .position(|b| !b.is_ascii_digit())
                    .map_or(0, |i| start + i + 1)
            }
        }
        INT5 => {
            let unsigned = payload.strip_prefix(b"-").unwrap_or(payload);
            let start = end - unsigned.len();
            if unsigned.len() < 3 || unsigned[0] != b'0' {
                at + 1
            } else if !matches!(unsigned[1], b'x' | b'X') {
                start + 2
            } else {
                unsigned[2..]
                    .iter()
                    .position(|b| !b.is_ascii_hexdigit())
                    .map_or(0, |i| start + i + 3)
            }
        }
        FLOAT | FLOAT5 if payload.len() >= 2 => {
            validate_float(blob, at, start, end, kind == FLOAT5)
        }
        TEXT..=TEXT5 => validate_text(payload, kind).map_or(0, |i| start + i + 1),
        TEXTRAW => 0,
        ARRAY | OBJECT => {
            let mut child = start;
            let mut label = kind == OBJECT;
            while child < end {
                let Some(next) = node(blob, child).filter(|next| next.end <= end) else {
                    return child + 1;
                };
                if label && !(TEXT..=TEXTRAW).contains(&tag(blob[child])) {
                    return child + 1;
                }
                let error = validation_error_at(blob, child, next.end, depth + 1);
                if error != 0 {
                    return error;
                }
                child = next.end;
                label = kind == OBJECT && !label;
            }
            if kind == OBJECT && !label {
                end + 1
            } else {
                0
            }
        }
        _ => at + 1,
    }
}

fn is_jsonb(blob: &[u8]) -> bool {
    let Some(bounds) = node(blob, 0) else {
        return false;
    };
    let first = blob[0];
    let kind = tag(first);
    let size = bounds.end - bounds.payload;
    kind <= OBJECT
        && bounds.end == blob.len()
        && (kind > FALSE || size == 0)
        && (size > 7
            || !(matches!(first, b'{' | b'[') || first.is_ascii_digit())
            || validation_error_at(blob, 0, blob.len(), 1) == 0)
}

enum Integer {
    Exact(i64),
    Overflow(f64, bool),
}

fn convert_integer(bytes: &[u8]) -> Option<Integer> {
    let (&first, rest) = bytes.split_first()?;
    let negative = first == b'-';
    let digits = if matches!(first, b'-' | b'+') {
        rest
    } else {
        bytes
    };
    let hexadecimal = digits.len() > 2 && digits[0] == b'0' && matches!(digits[1], b'x' | b'X');
    let (digits, base) = if hexadecimal {
        (&digits[2..], 16)
    } else {
        (digits, 10)
    };
    if digits.is_empty() {
        return None;
    }
    let mut magnitude = 0_u64;
    let mut scale = 1.0;
    for &digit in digits {
        let digit = match digit {
            b'0'..=b'9' => u64::from(digit - b'0'),
            b'a'..=b'f' | b'A'..=b'F' if hexadecimal => u64::from(hex_digit(digit)),
            _ => return None,
        };
        if magnitude >> 60 == 0 {
            magnitude = magnitude * base + digit;
        } else {
            scale *= base as f64;
        }
    }
    if scale > 1.0 || magnitude > (i64::MAX as u64 + u64::from(negative)) {
        let real = scale * magnitude as f64;
        Some(Integer::Overflow(
            if negative { -real } else { real },
            hexadecimal,
        ))
    } else {
        let signed = magnitude as i64;
        Some(Integer::Exact(if negative {
            signed.wrapping_neg()
        } else {
            signed
        }))
    }
}

fn append_number(out: &mut JsonOutput, format: &[u8], value: PrintfArg<'_>) -> DbResult<()> {
    let mut bytes = [0; 100];
    if !out.reserve_formatted(bytes.len())? {
        return Ok(());
    }
    let len = sqlite3_vsnprintf(&mut bytes, format, &[value], &mut PrintfContext::default())?;
    out.append_reserved(&bytes[..len]);
    Ok(())
}

struct RenderOutput<'a> {
    buffer: &'a mut JsonOutput,
    write_error: Option<DbError>,
}

impl RenderOutput<'_> {
    fn write<T>(&mut self, write: impl FnOnce(&mut JsonOutput) -> DbResult<T>) -> Option<T> {
        match write(self.buffer) {
            Ok(value) => Some(value),
            Err(error) => {
                self.buffer.stop(&error);
                self.write_error.get_or_insert(error);
                None
            }
        }
    }

    fn push(&mut self, byte: u8) {
        self.write(|buffer| buffer.push(byte));
    }

    fn append(&mut self, bytes: &[u8]) {
        self.write(|buffer| buffer.append(bytes));
    }
}

fn render_text5(mut text: &[u8], out: &mut RenderOutput<'_>) -> Result<(), JsonRenderError> {
    out.push(b'"');
    while !text.is_empty() {
        let len = text.iter().take_while(|&&b| string_byte_ok(b)).count();
        if len != 0 {
            out.append(&text[..len]);
            text = &text[len..];
            continue;
        }
        let width = match text {
            [b'"', ..] => {
                out.append(b"\\\"");
                1
            }
            [b @ 0..=31, ..] => {
                if out.write(|buffer| buffer.text5_control(*b)) != Some(true) {
                    break;
                }
                1
            }
            [b'\\', b'x', _, _, ..] => {
                out.append(b"\\u00");
                out.append(&text[2..4]);
                4
            }
            [b'\\', b'v', ..] => {
                out.append(b"\\u000b");
                2
            }
            [b'\\', b'0', ..] => {
                out.append(b"\\u0000");
                2
            }
            [b'\\', b'\'', ..] => {
                out.push(b'\'');
                2
            }
            [b'\\', b'\r', b'\n', ..] => 3,
            [b'\\', b'\r' | b'\n', ..] => 2,
            [b'\\', 0xe2, 0x80, 0xa8 | 0xa9, ..] => 4,
            [b'\\', b'x' | 0xe2, ..] | [b'\\'] => return Err(JsonRenderError::Malformed),
            [b'\\', _, ..] => {
                out.append(&text[..2]);
                2
            }
            _ => unreachable!("ordinary text was consumed above"),
        };
        text = &text[width..];
    }
    out.push(b'"');
    Ok(())
}

fn render_primitive(
    kind: u8,
    payload: &[u8],
    out: &mut RenderOutput<'_>,
) -> Result<(), JsonRenderError> {
    match kind {
        NULL => out.append(b"null"),
        TRUE => out.append(b"true"),
        FALSE => out.append(b"false"),
        INT | FLOAT if !payload.is_empty() => out.append(payload),
        INT5 => match convert_integer(payload) {
            Some(Integer::Exact(value)) => {
                out.write(|buffer| append_number(buffer, b"%lld", PrintfArg::Integer(value)));
            }
            Some(Integer::Overflow(value, _)) => {
                out.write(|buffer| append_number(buffer, b"%!0.17g", PrintfArg::Real(value)));
            }
            None => return Err(JsonRenderError::Malformed),
        },
        FLOAT5 if !payload.is_empty() && payload != b"-" => {
            let number = if let Some(unsigned) = payload.strip_prefix(b"-") {
                out.push(b'-');
                unsigned
            } else {
                payload
            };
            if number.starts_with(b".") {
                out.push(b'0');
            }
            for (at, &digit) in number.iter().enumerate() {
                out.push(digit);
                if digit == b'.' && !byte(number, at + 1).is_ascii_digit() {
                    out.push(b'0');
                }
            }
        }
        TEXT | TEXTJ => {
            out.push(b'"');
            out.append(payload);
            out.push(b'"');
        }
        TEXT5 => render_text5(payload, out)?,
        TEXTRAW => {
            out.write(|buffer| buffer.quote(payload));
        }
        _ => return Err(JsonRenderError::Malformed),
    }
    Ok(())
}

struct RenderFrame {
    end: usize,
    object: bool,
    label: bool,
}

fn render_indent(out: &mut RenderOutput<'_>, indent: &[u8], depth: usize) {
    for _ in 0..depth {
        out.append(indent);
    }
}

fn render(
    blob: &[u8],
    at: usize,
    indent: Option<&[u8]>,
    out: &mut JsonOutput,
) -> Result<usize, JsonRenderError> {
    let mut output = RenderOutput {
        buffer: out,
        write_error: None,
    };
    let rendered = render_at(blob, at, indent, &mut output);
    match (rendered, output.write_error) {
        (Err(JsonRenderError::Malformed), Some(error)) => {
            output.buffer.mark_malformed();
            Err(error.into())
        }
        (Ok(_), Some(error)) => Err(error.into()),
        (rendered, _) => rendered,
    }
}

fn render_at(
    blob: &[u8],
    mut at: usize,
    indent: Option<&[u8]>,
    out: &mut RenderOutput<'_>,
) -> Result<usize, JsonRenderError> {
    let mut frames: Vec<RenderFrame> = Vec::new();
    loop {
        // Pretty printing renders object labels with the compact renderer,
        // even when a malformed object uses a container as a label.
        let compact_label = indent.is_some() && frames.last().is_some_and(|frame| frame.label);
        if compact_label {
            at = render_at(blob, at, None, out)?;
        } else {
            let bounds = node(blob, at).ok_or(JsonRenderError::Malformed)?;
            let kind = tag(blob[at]);
            if matches!(kind, ARRAY | OBJECT) {
                let object = kind == OBJECT;
                out.push(if object { b'{' } else { b'[' });
                let empty = bounds.payload == bounds.end;
                if !empty && indent.is_some() {
                    out.push(b'\n');
                }
                if (indent.is_none() && frames.len() == MAX_DEPTH)
                    || (!empty && indent.is_some() && frames.len() + 1 == MAX_DEPTH)
                {
                    out.buffer.mark_too_deep();
                    return Err(too_deep().into());
                }
                if !empty && !out.buffer.has_render_error() {
                    push(
                        &mut frames,
                        RenderFrame {
                            end: bounds.end,
                            object,
                            label: object,
                        },
                    )?;
                    if let Some(indent) = indent {
                        render_indent(out, indent, frames.len());
                    }
                    at = bounds.payload;
                    continue;
                }
                out.push(if object { b'}' } else { b']' });
                at = bounds.end;
            } else {
                render_primitive(kind, &blob[bounds.payload..bounds.end], out)?;
                at = if kind <= FALSE { at + 1 } else { bounds.end };
            }
        }
        while let Some(frame) = frames.last_mut() {
            if frame.label {
                if indent.is_some() {
                    if at > frame.end {
                        return Err(JsonRenderError::Malformed);
                    }
                    // Pretty objects still visit the paired value if writing
                    // the label failed. Compact objects stop with an odd count.
                    out.push(b':');
                    out.push(b' ');
                } else {
                    out.push(b':');
                    if at >= frame.end || out.buffer.has_render_error() {
                        return Err(JsonRenderError::Malformed);
                    }
                }
                frame.label = false;
                break;
            }
            // A failed write still consumes the node. Check the enclosing
            // bounds before stopping sibling traversal.
            if at > frame.end && (indent.is_none() || !frame.object) {
                return Err(JsonRenderError::Malformed);
            }
            if at < frame.end && !out.buffer.has_render_error() {
                out.push(b',');
                if indent.is_some() {
                    out.push(b'\n');
                }
                if !out.buffer.has_render_error() {
                    frame.label = frame.object;
                    if let Some(indent) = indent {
                        render_indent(out, indent, frames.len());
                    }
                    break;
                }
            }
            let frame = frames.pop().expect("open render frame");
            if let Some(indent) = indent {
                out.push(b'\n');
                render_indent(out, indent, frames.len());
            }
            out.push(if frame.object { b'}' } else { b']' });
            at = frame.end;
        }
        if frames.is_empty() {
            return Ok(at);
        }
    }
}

fn encode_escaped_char(buf: &mut [u8; 4], ch: u32) -> usize {
    let len = append_one_utf8_character(buf, ch);
    if len == 4 {
        // A JSON5 line continuation can expose a non-Unicode decoder value.
        buf[0] = 0xf0 | (ch >> 18) as u8;
    }
    len
}

fn decoded_text(payload: &[u8]) -> DbResult<Vec<u8>> {
    let mut decoded = Vec::new();
    decoded.try_reserve_exact(payload.len())?;
    let mut at = 0;
    while at < payload.len() {
        if payload[at] == b'\\' {
            let (ch, width) = unescape(&payload[at..]);
            let trailing_line = ch == 0
                && at + width == payload.len()
                && matches!(byte(payload, at + 1), b'\r' | b'\n' | 0xe2);
            at += width;
            if ch != INVALID_CHAR && !trailing_line {
                let mut buf = [0; 4];
                let len = encode_escaped_char(&mut buf, ch);
                decoded.extend_from_slice(&buf[..len]);
            }
        } else {
            decoded.push(payload[at]);
            at += 1;
        }
    }
    Ok(decoded)
}

fn scalar_value(blob: &[u8], at: usize) -> DbResult<Value> {
    let bounds = node(blob, at).ok_or_else(malformed)?;
    let payload = &blob[bounds.payload..bounds.end];
    let kind = tag(blob[at]);
    let text = |bytes| Value::Text {
        bytes,
        encoding: Encoding::Utf8,
    };
    Ok(match kind {
        NULL if payload.is_empty() => Value::Null,
        TRUE | FALSE if payload.is_empty() => Value::Integer(i64::from(kind == TRUE)),
        INT | INT5 => match convert_integer(payload).ok_or_else(malformed)? {
            Integer::Exact(value) => Value::Integer(value),
            Integer::Overflow(value, true) => Value::Real(value),
            Integer::Overflow(_, false) => Value::Real(atof(payload).0),
        },
        FLOAT | FLOAT5 => {
            let (value, rc) = atof(c_string(payload));
            if rc <= 0 {
                return Err(malformed());
            }
            Value::Real(value)
        }
        TEXT | TEXTRAW => text(copy_bytes(payload)?),
        TEXTJ | TEXT5 => text(decoded_text(payload)?),
        _ => return Err(malformed()),
    })
}

fn argument_to_jsonb(arg: FunctionValue<'_>) -> DbResult<Vec<u8>> {
    fn unsupported_blob() -> DbError {
        DbError::new(ResultCode::ERROR, "JSON cannot hold BLOB values")
    }

    if arg.is_null() || arg.is_no_change() {
        return copy_bytes(&[NULL]);
    }
    if let Some(blob) = arg.borrowed_blob() {
        return if is_jsonb(blob) {
            copy_bytes(blob)
        } else {
            Err(unsupported_blob())
        };
    }
    let mut cell = arg.copy_cell()?;
    let mut blob = Vec::new();
    if arg.is_text() {
        let text = cell.value_text(Encoding::Utf8)?.ok_or_else(malformed)?;
        if arg.subtype() == Some(JSON_SUBTYPE) {
            return match parse_document(text) {
                Ok(parsed) => Ok(parsed.jsonb),
                Err(JsonTextError::Syntax { .. }) => Err(malformed()),
                Err(JsonTextError::Sql(error)) => Err(error),
            };
        }
        append_node(&mut blob, TEXTRAW, text.len(), Some(text))?;
        return Ok(blob);
    }
    cell.expand_blob()?;
    let kind = match cell.into_value()? {
        Value::Null | Value::NoChange => return copy_bytes(&[NULL]),
        Value::Blob(bytes) if is_jsonb(&bytes) => return Ok(bytes),
        Value::Blob(_) => return Err(unsupported_blob()),
        Value::Integer(_) => INT,
        Value::Real(value) if value.is_nan() => return copy_bytes(&[NULL]),
        Value::Real(value) if value.is_infinite() => {
            let text: &[u8] = if value.is_sign_negative() {
                b"-9e999"
            } else {
                b"9e999"
            };
            append_node(&mut blob, FLOAT, text.len(), Some(text))?;
            return Ok(blob);
        }
        Value::Real(_) | Value::IntReal(_) => FLOAT,
        Value::Text { .. } | Value::ZeroBlob(_) | Value::BlobWithZeros { .. } => {
            return Err(DbError::new(
                ResultCode::MISUSE,
                "invalid JSON function value",
            ));
        }
    };
    let mut cell = arg.copy_cell()?;
    let text = cell.value_text(Encoding::Utf8)?.ok_or_else(malformed)?;
    append_node(&mut blob, kind, text.len(), Some(text))?;
    Ok(blob)
}

fn read_label(text: &mut &[u8], raw: bool) -> u32 {
    if text.is_empty() {
        return 0;
    }
    let (ch, width) = if !raw && text[0] == b'\\' {
        unescape(text)
    } else {
        utf8_read_limited(text).expect("nonempty label")
    };
    *text = &text[width..];
    ch
}

fn labels_equal(mut left: &[u8], left_raw: bool, mut right: &[u8], right_raw: bool) -> bool {
    if left_raw && right_raw {
        return left == right;
    }
    loop {
        let ch = read_label(&mut left, left_raw);
        if ch != read_label(&mut right, right_raw) {
            return false;
        }
        if ch == 0 {
            return true;
        }
    }
}

fn raw_label(kind: u8) -> bool {
    matches!(kind, TEXT | TEXTRAW)
}

struct Key<'a> {
    bytes: &'a [u8],
    raw: bool,
}

fn object_key(tail: &[u8]) -> Result<(Key<'_>, &[u8]), JsonPathError> {
    if let Some(quoted) = tail.strip_prefix(b"\"") {
        let mut end = 0;
        while end < quoted.len() {
            match quoted[end] {
                b'"' => {
                    let bytes = &quoted[..end];
                    return Ok((
                        Key {
                            bytes,
                            raw: !bytes.contains(&b'\\'),
                        },
                        &quoted[end + 1..],
                    ));
                }
                b'\\' if end + 1 < quoted.len() => end += 2,
                _ => end += 1,
            }
        }
        Err(JsonPathError::Syntax)
    } else {
        let end = tail
            .iter()
            .position(|&b| matches!(b, b'.' | b'['))
            .unwrap_or(tail.len());
        if end == 0 {
            return Err(JsonPathError::Syntax);
        }
        Ok((
            Key {
                bytes: &tail[..end],
                raw: true,
            },
            &tail[end..],
        ))
    }
}

fn path_digits(mut text: &[u8]) -> (u64, &[u8]) {
    let mut number = 0;
    while let Some((&b, tail)) = text.split_first().filter(|(b, _)| b.is_ascii_digit()) {
        if number < u64::from(u32::MAX) {
            number = number * 10 + u64::from(b - b'0');
        }
        text = tail;
    }
    (number, text)
}

fn array_index(
    tail: &[u8],
    count: impl FnOnce() -> u64,
) -> Result<Option<(u64, &[u8])>, JsonPathError> {
    let (index, rest) = if let Some(tail) = tail.strip_prefix(b"#") {
        let count = count();
        if let Some(digits) = tail
            .strip_prefix(b"-")
            .filter(|s| byte(s, 0).is_ascii_digit())
        {
            let (back, rest) = path_digits(digits);
            if back > count {
                return Ok(None);
            }
            (count - back, rest)
        } else {
            (count, tail)
        }
    } else if byte(tail, 0).is_ascii_digit() {
        path_digits(tail)
    } else {
        return Err(JsonPathError::Syntax);
    };
    rest.strip_prefix(b"]")
        .map(|rest| Some((index, rest)))
        .ok_or(JsonPathError::Syntax)
}

fn array_count(blob: &[u8], bounds: JsonNode) -> u64 {
    let mut child = bounds.payload;
    let mut count = 0;
    while child < bounds.end {
        count += 1;
        let Some(next) = node(blob, child) else {
            break;
        };
        child = next.end;
    }
    count
}

#[derive(Clone, Copy)]
struct Ancestor {
    offset: usize,
    bounds: JsonNode,
}

struct Lookup<'a> {
    ancestors: Vec<Ancestor>,
    target: Target<'a>,
}

enum Target<'a> {
    Found(JsonLocation),
    Missing,
    Append {
        offset: usize,
        key: Option<Key<'a>>,
        tail: &'a [u8],
        depth: usize,
    },
}

fn lookup_step<'a>(
    blob: &[u8],
    mut path: &'a [u8],
    edit: Option<JsonEdit>,
) -> Result<Lookup<'a>, JsonPathError> {
    let mut ancestors = Vec::new();
    let mut at = 0;
    let mut label = None;
    let mut index = 0;
    let mut depth = 0;
    let target = 'lookup: loop {
        let Some((&op, tail)) = path.split_first() else {
            break Target::Found(JsonLocation {
                value: at,
                label,
                array_index: index,
            });
        };
        let (bounds, next, next_label) = match op {
            b'.' => {
                let (key, tail) = object_key(tail)?;
                if blob.get(at).copied().map(tag) != Some(OBJECT) {
                    break Target::Missing;
                }
                let Some(bounds) = node(blob, at) else {
                    break Target::Missing;
                };
                let mut child = bounds.payload;
                let mut found = None;
                while child < bounds.end {
                    let kind = tag(blob[child]);
                    if !(TEXT..=TEXTRAW).contains(&kind) {
                        return Err(JsonPathError::Malformed);
                    }
                    let text = node(blob, child)
                        .filter(|text| text.end < bounds.end)
                        .ok_or(JsonPathError::Malformed)?;
                    let value = node(blob, text.end)
                        .filter(|value| value.end <= bounds.end && tag(blob[text.end]) <= OBJECT)
                        .ok_or(JsonPathError::Malformed)?;
                    if labels_equal(
                        key.bytes,
                        key.raw,
                        &blob[text.payload..text.end],
                        raw_label(kind),
                    ) {
                        found = Some((text.end, child));
                        break;
                    }
                    child = value.end;
                }
                if let Some((value, label)) = found {
                    path = tail;
                    (bounds, value, Some(label))
                } else if matches!(
                    edit,
                    Some(JsonEdit::Insert | JsonEdit::Set | JsonEdit::ArrayInsert)
                ) {
                    if edit == Some(JsonEdit::ArrayInsert) && !tail.ends_with(b"]") {
                        return Err(JsonPathError::NotArray);
                    }
                    push(&mut ancestors, Ancestor { offset: at, bounds })
                        .map_err(JsonPathError::Sql)?;
                    break Target::Append {
                        offset: child,
                        key: Some(key),
                        tail,
                        depth,
                    };
                } else {
                    break Target::Missing;
                }
            }
            b'[' => {
                if blob.get(at).copied().map(tag) != Some(ARRAY) {
                    break Target::Missing;
                }
                let bounds = node(blob, at);
                let Some((element, tail)) = array_index(tail, || {
                    bounds.map_or(0, |bounds| array_count(blob, bounds))
                })?
                else {
                    break Target::Missing;
                };
                let Some(bounds) = bounds else {
                    break Target::Missing;
                };
                let mut child = bounds.payload;
                let mut remaining = element;
                while child < bounds.end {
                    if remaining == 0 {
                        index = element as u32;
                        path = tail;
                        if edit.is_some() {
                            push(&mut ancestors, Ancestor { offset: at, bounds })
                                .map_err(JsonPathError::Sql)?;
                        }
                        depth += 1;
                        if depth >= MAX_DEPTH {
                            return Err(JsonPathError::TooDeep);
                        }
                        at = child;
                        label = None;
                        continue 'lookup;
                    }
                    remaining -= 1;
                    child = node(blob, child).ok_or(JsonPathError::Malformed)?.end;
                }
                if child > bounds.end {
                    return Err(JsonPathError::Malformed);
                }
                if remaining == 0
                    && matches!(
                        edit,
                        Some(JsonEdit::Insert | JsonEdit::Set | JsonEdit::ArrayInsert)
                    )
                {
                    push(&mut ancestors, Ancestor { offset: at, bounds })
                        .map_err(JsonPathError::Sql)?;
                    break Target::Append {
                        offset: child,
                        key: None,
                        tail,
                        depth,
                    };
                }
                break Target::Missing;
            }
            _ => return Err(JsonPathError::Syntax),
        };
        if edit.is_some() {
            push(&mut ancestors, Ancestor { offset: at, bounds }).map_err(JsonPathError::Sql)?;
        }
        depth += 1;
        if depth >= MAX_DEPTH {
            return Err(JsonPathError::TooDeep);
        }
        at = next;
        label = next_label;
    };
    Ok(Lookup { ancestors, target })
}

fn append_key(blob: &mut Vec<u8>, key: Key<'_>) -> DbResult<()> {
    append_node(
        blob,
        if key.raw { TEXTRAW } else { TEXT5 },
        key.bytes.len(),
        Some(key.bytes),
    )
}

fn edit_substructure<'a>(
    key: Option<Key<'_>>,
    mut tail: &[u8],
    mut depth: usize,
    operation: JsonEdit,
    value: &'a [u8],
) -> Result<Option<Cow<'a, [u8]>>, JsonPathError> {
    if key.is_none() && tail.is_empty() {
        return Ok(Some(Cow::Borrowed(value)));
    }
    let mut structure = Vec::new();
    let mut headers = Vec::new();
    if let Some(key) = key {
        append_key(&mut structure, key).map_err(JsonPathError::Sql)?;
    }
    while let Some((&op, rest)) = tail.split_first() {
        depth += 1;
        if depth >= MAX_DEPTH {
            return Err(JsonPathError::TooDeep);
        }
        push(&mut headers, structure.len()).map_err(JsonPathError::Sql)?;
        match op {
            b'.' => {
                let (key, rest) = object_key(rest)?;
                if operation == JsonEdit::ArrayInsert && !rest.ends_with(b"]") {
                    return Err(JsonPathError::NotArray);
                }
                push(&mut structure, OBJECT).map_err(JsonPathError::Sql)?;
                append_key(&mut structure, key).map_err(JsonPathError::Sql)?;
                tail = rest;
            }
            b'[' => {
                let Some((0, rest)) = array_index(rest, || 0)? else {
                    return Ok(None);
                };
                push(&mut structure, ARRAY).map_err(JsonPathError::Sql)?;
                tail = rest;
            }
            _ => return Err(JsonPathError::Syntax),
        }
    }
    structure
        .try_reserve(value.len())
        .map_err(|error| JsonPathError::Sql(error.into()))?;
    structure.extend_from_slice(value);
    for offset in headers.into_iter().rev() {
        let size = structure.len() - offset - 1;
        rewrite_size(&mut structure, offset, size).map_err(JsonPathError::Sql)?;
    }
    Ok(Some(Cow::Owned(structure)))
}

fn overwrite(out: &mut [u8], value: &[u8]) -> DbResult<bool> {
    let Some(&first) = value.first().filter(|&&first| tag(first) > FALSE) else {
        return Ok(false);
    };
    let width = header_width(first);
    let Some(extra @ 1..=8) = out.len().checked_sub(value.len()) else {
        return Ok(false);
    };
    let wider = width + extra;
    if !matches!(wider, 2 | 3 | 5 | 9) || width > value.len() {
        return Ok(false);
    }
    let (bytes, _) = header(tag(first), value.len() - width, Some(wider))?;
    out[..wider].copy_from_slice(&bytes[..wider]);
    out[wider..].copy_from_slice(&value[width..]);
    Ok(true)
}

pub(super) fn replace_node(blob: &mut Vec<u8>, range: Range<usize>, value: &[u8]) -> DbResult<()> {
    if !overwrite(&mut blob[range.clone()], value)? {
        replace_bytes(blob, range, value)?;
    }
    Ok(())
}

fn edit(
    blob: &mut Vec<u8>,
    path: &[u8],
    operation: JsonEdit,
    value: &[u8],
) -> Result<(), JsonPathError> {
    let path = c_string(path);
    let Lookup { target, ancestors } = lookup_step(blob, path, Some(operation))?;
    let (range, insert) = match target {
        Target::Missing => return Ok(()),
        Target::Found(location) => {
            let offset = location.value;
            let end = node(blob, offset).map_or(offset, |node| node.end);
            match operation {
                JsonEdit::Insert => return Ok(()),
                JsonEdit::Remove => (
                    location.label.unwrap_or(offset)..end,
                    Cow::Borrowed(&[][..]),
                ),
                JsonEdit::ArrayInsert if location.label.is_some() || !path.ends_with(b"]") => {
                    return Err(JsonPathError::NotArray);
                }
                JsonEdit::ArrayInsert => (offset..offset, Cow::Borrowed(value)),
                JsonEdit::Replace | JsonEdit::Set => (offset..end, Cow::Borrowed(value)),
            }
        }
        Target::Append {
            offset,
            key,
            tail,
            depth,
        } => {
            let Some(insert) = edit_substructure(key, tail, depth, operation, value)? else {
                return Ok(());
            };
            (offset..offset, insert)
        }
    };
    let old_len = blob.len();
    replace_node(blob, range, &insert).map_err(JsonPathError::Sql)?;
    for Ancestor { offset, bounds } in ancestors.into_iter().rev() {
        if blob.len() == old_len {
            break;
        }
        let size = (bounds.end - bounds.payload)
            .checked_add_signed(blob.len() as isize - old_len as isize)
            .ok_or(JsonPathError::Malformed)?;
        rewrite_size(blob, offset, size).map_err(JsonPathError::Sql)?;
    }
    Ok(())
}

impl JsonCodec for NativeJsonCodec {
    fn parse_document(&self, text: &[u8]) -> Result<ParsedJson, JsonTextError> {
        parse_document(text)
    }

    fn parse_generated_value(&self, text: &[u8]) -> DbResult<Vec<u8>> {
        let mut parser = Parser::new(text);
        parser.translate()?;
        Ok(parser.blob)
    }

    fn is_jsonb(&self, blob: &[u8]) -> bool {
        is_jsonb(blob)
    }

    fn validation_error(&self, blob: &[u8]) -> usize {
        validation_error_at(blob, 0, blob.len(), 1)
    }

    fn node(&self, blob: &[u8], offset: usize) -> Option<JsonNode> {
        node(blob, offset)
    }

    fn render(
        &self,
        blob: &[u8],
        offset: usize,
        output: &mut JsonOutput,
    ) -> Result<(), JsonRenderError> {
        render(blob, offset, None, output).map(|_| ())
    }

    fn pretty(
        &self,
        blob: &[u8],
        indent: &[u8],
        output: &mut JsonOutput,
    ) -> Result<(), JsonRenderError> {
        render(blob, 0, Some(indent), output).map(|_| ())
    }

    fn lookup(&self, blob: &[u8], path: &[u8]) -> Result<Option<JsonLocation>, JsonPathError> {
        match lookup_step(blob, c_string(path), None)?.target {
            Target::Found(location) => Ok(Some(location)),
            _ => Ok(None),
        }
    }

    fn edit(
        &self,
        blob: &mut Vec<u8>,
        path: &[u8],
        operation: JsonEdit,
        value: &[u8],
    ) -> Result<(), JsonPathError> {
        edit(blob, path, operation, value)
    }

    fn scalar_value(&self, blob: &[u8], offset: usize) -> DbResult<Value> {
        scalar_value(blob, offset)
    }

    fn argument_to_jsonb(&self, arg: FunctionValue<'_>) -> DbResult<Vec<u8>> {
        argument_to_jsonb(arg)
    }

    fn labels_equal(
        &self,
        (left_kind, left): (u8, &[u8]),
        (right_kind, right): (u8, &[u8]),
    ) -> bool {
        labels_equal(left, raw_label(left_kind), right, raw_label(right_kind))
    }

    fn rewrite_payload_size(
        &self,
        blob: &mut Vec<u8>,
        offset: usize,
        payload_size: usize,
    ) -> DbResult<()> {
        rewrite_size(blob, offset, payload_size)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json::part_02::sqlite3_register_json_functions;
    use core::sqliteint::FuncDefHash;
    use core::vdbemem::{Mem, ValueSettings};
    use std::sync::Arc;

    fn parsed(text: &[u8]) -> ParsedJson {
        match NativeJsonCodec.parse_document(text) {
            Ok(parsed) => parsed,
            Err(JsonTextError::Syntax { offset }) => panic!("syntax error at byte {offset}"),
            Err(JsonTextError::Sql(error)) => panic!("{error:?}"),
        }
    }

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    fn registry() -> FuncDefHash {
        let mut registry = FuncDefHash::default();
        sqlite3_register_json_functions(&mut registry, Arc::new(NativeJsonCodec)).unwrap();
        registry
    }

    fn sql(registry: &FuncDefHash, name: &[u8], values: &[Value]) -> DbResult<Value> {
        sql_with_settings(registry, name, values, ValueSettings::default())
    }

    fn sql_with_settings(
        registry: &FuncDefHash,
        name: &[u8],
        values: &[Value],
        settings: ValueSettings,
    ) -> DbResult<Value> {
        let def = registry
            .overloads(name)
            .find(|def| def.arity == -1 || def.arity == values.len() as i16)
            .unwrap();
        let args = values
            .iter()
            .cloned()
            .map(|value| Mem::from_value(value, settings))
            .collect::<Vec<_>>();
        let args = args.iter().map(Mem::callback_value).collect::<Vec<_>>();
        let mut out = Mem::new(settings);
        out.call_scalar(def, &args, None)?;
        out.into_value()
    }

    #[test]
    fn parses_json5_and_preserves_jsonb_tags_and_sql_rendering() {
        let strict = parsed(b"[null,true,-1,\"x\"]");
        assert!(!strict.nonstandard);
        assert_eq!(strict.jsonb, b"\x7b\x00\x01\x23-1\x17x");
        assert!(NativeJsonCodec.is_jsonb(&strict.jsonb));

        let source = b"\xef\xbb\xbf{true:+0x10, a:[.5,1.e2,-Inf,QNaN,], s:'a\\x41\\\r\nb'} /*end*/";
        let parsed = parsed(source);
        assert!(parsed.nonstandard);
        assert_eq!(NativeJsonCodec.validation_error(&parsed.jsonb), 0);
        let registry = registry();
        assert_eq!(
            sql(&registry, b"json", &[Value::Blob(parsed.jsonb.clone())]).unwrap(),
            text(br#"{"true":16,"a":[0.5,1.0e2,-9e999,null],"s":"a\u0041b"}"#),
        );
        assert_eq!(
            sql(
                &registry,
                b"json_extract",
                &[Value::Blob(parsed.jsonb), text(b"$.s")]
            )
            .unwrap(),
            text(b"aAb"),
        );
        assert_eq!(
            sql(
                &registry,
                b"json_pretty",
                &[text(br#"{a:[1,{b:"x"}],c:{}}"#), text(b".")]
            )
            .unwrap(),
            text(b"{\n.\"a\": [\n..1,\n..{\n...\"b\": \"x\"\n..}\n.],\n.\"c\": {}\n}"),
        );
    }

    #[test]
    fn reports_syntax_offsets_and_retains_partial_generated_bytes() {
        for (source, at) in [
            (&b"[1,,]"[..], 3),
            (b"{a:null,{\"h\":1}:true}", 8),
            (b"\"\\01\"", 2),
            (b"[1e+]", 3),
            (b"1 // comment\r /", 14),
            (b" \t", 0),
        ] {
            assert!(
                matches!(NativeJsonCodec.parse_document(source), Err(JsonTextError::Syntax { offset }) if offset == at),
                "{source:?}: expected offset {at}"
            );
        }
        assert_eq!(
            NativeJsonCodec.parse_generated_value(b"[1,").unwrap(),
            b"\x3b\x131"
        );
        assert_eq!(
            NativeJsonCodec
                .parse_generated_value(b"true trailing")
                .unwrap(),
            [TRUE]
        );
    }

    #[test]
    fn distinguishes_shallow_jsonb_recognition_from_deep_validation() {
        let reserved = [0x2b, 0x0d, 0x00];
        assert!(NativeJsonCodec.is_jsonb(&reserved));
        assert_eq!(NativeJsonCodec.validation_error(&reserved), 2);
        assert!(!NativeJsonCodec.is_jsonb(b"[1,2,3]"));
        assert!(NativeJsonCodec.node(&reserved, 1).is_some());
        assert!(NativeJsonCodec
            .node(&[0xf7, 1, 0, 0, 0, 0, 0, 0, 0], 0)
            .is_none());
        assert_eq!(NativeJsonCodec.validation_error(&[0x1c, 0x07]), 3);

        for len in [0, 11, 12, 255, 256, 65535, 65536] {
            let mut source = vec![b'x'; len + 2];
            source[0] = b'"';
            source[len + 1] = b'"';
            let blob = parsed(&source).jsonb;
            let bounds = NativeJsonCodec.node(&blob, 0).unwrap();
            let header = if len <= 11 {
                1
            } else if len <= 255 {
                2
            } else if len <= 65535 {
                3
            } else {
                5
            };
            assert_eq!(bounds.payload, header);
            assert_eq!(bounds.end, len + header);
            assert_eq!(NativeJsonCodec.validation_error(&blob), 0);
        }
    }

    #[test]
    fn scalar_conversion_preserves_integer_boundaries_and_byte_strings() {
        for (source, expected) in [
            (&b"-0x8000000000000000"[..], Value::Integer(i64::MIN)),
            (b"9223372036854775807", Value::Integer(i64::MAX)),
            (b"9223372036854775808", Value::Real(9223372036854775808.0)),
            (b"18446744073709551800", Value::Real(18446744073709551800.0)),
            (b"1e999", Value::Real(f64::INFINITY)),
            (br#""\ud83d\ude00\u0000""#, text(b"\xf0\x9f\x98\x80\0")),
            (b"'\xff\\\n'", text(b"\xff")),
        ] {
            assert_eq!(
                NativeJsonCodec
                    .scalar_value(&parsed(source).jsonb, 0)
                    .unwrap(),
                expected
            );
        }
        let value = Mem::from_value(text(b"[1]"), ValueSettings::default());
        assert_eq!(
            NativeJsonCodec
                .argument_to_jsonb(value.callback_value())
                .unwrap(),
            b"\x3a[1]"
        );
        let mut value = value;
        value.set_subtype(Some(JSON_SUBTYPE));
        assert_eq!(
            NativeJsonCodec
                .argument_to_jsonb(value.callback_value())
                .unwrap(),
            b"\x2b\x131"
        );
        let invalid = Mem::from_value(Value::Blob(b"[1,2,3]".to_vec()), ValueSettings::default());
        assert_eq!(
            NativeJsonCodec
                .argument_to_jsonb(invalid.callback_value())
                .unwrap_err()
                .message_bytes(),
            b"JSON cannot hold BLOB values",
        );
    }

    #[test]
    fn json_extract_preserves_non_unicode_bytes_after_json5_line_continuation() {
        let input = Value::Blob(b"\x69\\\n\xdf\x80\x80\x80".to_vec());
        assert_eq!(
            sql(&registry(), b"json_extract", &[input, text(b"$")]).unwrap(),
            text(b"\xff\x80\x80\x80"),
        );
    }

    #[test]
    fn hex_integer_rendering_checks_formatted_write_bound() {
        let registry = registry();
        let render = |source, length_limit| {
            sql_with_settings(
                &registry,
                b"json",
                &[text(source)],
                ValueSettings {
                    length_limit,
                    ..ValueSettings::default()
                },
            )
        };
        for (source, limit) in [
            (&b"0x1"[..], 64),
            (b"0x8000000000000000", 64),
            (b"[0x1]", 99),
        ] {
            assert_eq!(render(source, limit).unwrap_err().code, ResultCode::TOOBIG);
        }
        assert_eq!(render(b"0x1", 99).unwrap(), text(b"1"));
        assert_eq!(render(b"[0x1]", 100).unwrap(), text(b"[1]"));
    }

    #[test]
    fn hex_integer_formatting_limit_still_checks_open_jsonb_containers() {
        let registry = registry();
        let render = |blob: &[u8]| {
            assert!(NativeJsonCodec.is_jsonb(blob));
            sql_with_settings(
                &registry,
                b"json",
                &[Value::Blob(blob.to_vec())],
                ValueSettings {
                    length_limit: 64,
                    ..ValueSettings::default()
                },
            )
        };
        for blob in [
            &b"\x4c\x340x1"[..],    // Object with a label but no value.
            b"\x6c\x4b\x340x1\x00", // The formatting failure is inside the label.
            b"\xcb\x05\x1b\x340x1", // The INT5 payload overruns the inner array.
        ] {
            let error = render(blob).unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert_eq!(error.message_bytes(), b"malformed JSON");
        }
        // The invalid sibling is not rendered once formatting fails.
        assert_eq!(
            render(b"\xcb\x05\x340x1\x0d").unwrap_err().code,
            ResultCode::TOOBIG
        );
    }

    #[test]
    fn formatting_error_is_not_discarded_by_a_null_extract_path() {
        let registry = registry();
        let mut full_label = b"\xcc\x22\xc9\x20".to_vec();
        full_label.extend(b"\\v".repeat(16));
        for (blob, limit) in [(b"\x4c\x340x1".to_vec(), 64), (full_label, 99)] {
            let input = Value::Blob(blob);
            let settings = ValueSettings {
                length_limit: limit,
                ..ValueSettings::default()
            };
            let error = sql_with_settings(
                &registry,
                b"json_extract",
                &[input.clone(), text(b"$"), Value::Null],
                settings,
            )
            .unwrap_err();
            assert_eq!(error.code, ResultCode::TOOBIG);
            let error = sql_with_settings(
                &registry,
                b"json_extract",
                &[input, text(b"$"), text(b"$")],
                settings,
            )
            .unwrap_err();
            assert_eq!(error.message_bytes(), b"malformed JSON");
        }
    }

    #[test]
    fn sql_real_and_string_rendering_reserve_the_sqlite_write_bounds() {
        let registry = registry();
        let call = |name, value, length_limit| {
            sql_with_settings(
                &registry,
                name,
                &[value],
                ValueSettings {
                    length_limit,
                    ..ValueSettings::default()
                },
            )
        };
        assert_eq!(
            call(b"json_quote", Value::Integer(1), 64).unwrap(),
            text(b"1")
        );
        for value in [Value::Real(1.5), Value::IntReal(1)] {
            assert_eq!(
                call(b"json_quote", value, 64).unwrap_err().code,
                ResultCode::TOOBIG
            );
        }
        assert_eq!(
            call(b"json_quote", Value::Real(1.5), 99).unwrap(),
            text(b"1.5")
        );

        let mut quoted = vec![b'a'; 94];
        quoted[0] = b'\n';
        assert_eq!(
            call(b"json_quote", text(&quoted[..92]), 99).unwrap(),
            text(&[&b"\"\\n"[..], &quoted[1..92], b"\""].concat())
        );
        assert_eq!(
            call(b"json_quote", text(&quoted), 99).unwrap_err().code,
            ResultCode::TOOBIG
        );

        // TEXT5 checks for seven bytes, but unlike a raw append accepts equality
        // with the buffer capacity.
        for (plain, fits) in [(92, true), (93, false)] {
            let mut jsonb = vec![0xc9, (plain + 1) as u8];
            jsonb.extend_from_slice(&quoted[1..1 + plain]);
            jsonb.push(b'\n');
            let result = call(b"json", Value::Blob(jsonb), 98);
            if fits {
                assert_eq!(
                    result.unwrap(),
                    text(&[&b"\""[..], &quoted[1..1 + plain], b"\\n\""].concat())
                );
            } else {
                assert_eq!(result.unwrap_err().code, ResultCode::TOOBIG);
            }
        }
    }

    #[test]
    fn json_pretty_checks_child_bounds_and_paired_values_after_text5_write_fails() {
        let registry = registry();
        for (blob, indent, limit) in [
            (b"\x3b\x1b\x19\n", 30, 99), // Child overruns the inner array.
            (b"\x3c\x19\n\x0d", 91, 98), // Invalid value paired with the label.
        ] {
            let error = sql_with_settings(
                &registry,
                b"json_pretty",
                &[Value::Blob(blob.to_vec()), text(&vec![b' '; indent])],
                ValueSettings {
                    length_limit: limit,
                    ..ValueSettings::default()
                },
            )
            .unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert_eq!(error.message_bytes(), b"malformed JSON");
        }
        for (blob, indent, limit) in [
            (&b"\x3b\x2b\x19\n"[..], 30, 99), // Child stays in bounds.
            (b"\x4c\x19\n\x00\x0d", 91, 98),  // The invalid sibling is not rendered.
        ] {
            let error = sql_with_settings(
                &registry,
                b"json_pretty",
                &[Value::Blob(blob.to_vec()), text(&vec![b' '; indent])],
                ValueSettings {
                    length_limit: limit,
                    ..ValueSettings::default()
                },
            )
            .unwrap_err();
            assert_eq!(error.code, ResultCode::TOOBIG);
        }
    }

    #[test]
    fn abbreviated_operator_paths_are_built_under_the_length_limit() {
        let registry = registry();
        let settings = ValueSettings {
            length_limit: 98,
            ..ValueSettings::default()
        };
        let path = [b'!'; 98];
        for name in [&b"->"[..], b"->>"] {
            let def = registry.overloads(name).next().unwrap();
            let call = |size| {
                let input = Mem::from_value(text(b"{}"), settings);
                let bound = Mem::from_bound_value(text(&path[..size]), settings);
                let mut out = Mem::new(settings);
                out.call_scalar(def, &[input.callback_value(), bound.callback_value()], None)?;
                out.into_value()
            };
            assert_eq!(call(96).unwrap(), Value::Null);
            assert_eq!(call(97).unwrap_err().code, ResultCode::TOOBIG);
            let error = call(98).unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert!(error.message_bytes().is_empty());
        }
    }

    #[test]
    fn constructors_visit_later_malformed_jsonb_after_reporting_an_invalid_blob() {
        let registry = registry();
        let invalid = Value::Blob(vec![0xff]);
        let malformed = Value::Blob(vec![0x14, 0xff]);
        for (name, args) in [
            (&b"json_array"[..], vec![invalid.clone(), malformed.clone()]),
            (
                b"json_object",
                vec![text(b"a"), invalid, text(b"b"), malformed],
            ),
        ] {
            assert_eq!(
                sql(&registry, name, &args).unwrap_err().message_bytes(),
                b"malformed JSON"
            );
        }
    }

    #[test]
    fn jsonb_root_and_merge_patch_replacements_keep_the_overwritten_width() {
        let registry = registry();
        for (name, args, expected) in [
            (
                &b"jsonb_set"[..],
                vec![text(b"12"), text(b"$"), Value::Integer(1)],
                &b"\xc3\x011"[..],
            ),
            (
                b"jsonb_replace",
                vec![text(b"12"), text(b"$"), Value::Integer(1)],
                b"\xc3\x011",
            ),
            (b"jsonb_patch", vec![text(b"12"), text(b"1")], b"\xc3\x011"),
            (
                b"jsonb_patch",
                vec![text(br#"{"a":12}"#), text(br#"{"a":1}"#)],
                b"\x5c\x17a\xc3\x011",
            ),
        ] {
            assert_eq!(
                sql(&registry, name, &args).unwrap(),
                Value::Blob(expected.to_vec())
            );
        }
    }

    #[test]
    fn path_lookup_and_edits_preserve_labels_and_jsonb_header_widths() {
        let registry = registry();
        let source = text(br#"{'a\x62c':[0,1,2],d:4}"#);
        assert_eq!(
            sql(
                &registry,
                b"json_extract",
                &[source.clone(), text(br#"$.abc[#-1]"#)]
            )
            .unwrap(),
            Value::Integer(2),
        );
        assert_eq!(
            sql(
                &registry,
                b"json_array_insert",
                &[
                    source.clone(),
                    text(br#"$."ab\u0063"[1]"#),
                    Value::Integer(8)
                ]
            )
            .unwrap(),
            text(br#"{"a\u0062c":[0,8,1,2],"d":4}"#),
        );
        assert_eq!(
            sql(
                &registry,
                b"json_set",
                &[source.clone(), text(b"$.new[0].obj"), Value::Integer(6)]
            )
            .unwrap(),
            text(br#"{"a\u0062c":[0,1,2],"d":4,"new":[{"obj":6}]}"#),
        );
        assert_eq!(
            sql(&registry, b"json_remove", &[source, text(b"$.abc")]).unwrap(),
            text(br#"{"d":4}"#),
        );
        assert_eq!(
            sql(
                &registry,
                b"jsonb_set",
                &[text(b"[123]"), text(b"$[0]"), Value::Integer(1)]
            )
            .unwrap(),
            Value::Blob(b"\x4b\xd3\x00\x011".to_vec()),
        );
        assert_eq!(
            sql(
                &registry,
                b"json_array_insert",
                &[text(b"{}"), text(b"$.new[0"), Value::Integer(5)]
            )
            .unwrap_err()
            .message_bytes(),
            b"not an array element: '$.new[0'",
        );
        assert_eq!(
            sql(
                &registry,
                b"json_set",
                &[text(b"{}"), text(b"$.new[1]"), Value::Integer(5)]
            )
            .unwrap(),
            text(b"{}"),
        );
    }

    #[test]
    fn editing_nested_values_rewrites_each_ancestor_without_losing_siblings() {
        let mut document = parsed(br#"{"a":[0],"b":1}"#).jsonb;
        let replacement = parsed(br#""abcdefghijkl""#).jsonb;
        NativeJsonCodec
            .edit(&mut document, b".a[0]", JsonEdit::Set, &replacement)
            .ok()
            .expect("replace the nested scalar");
        assert_eq!(
            document,
            b"\xcc\x16\x17a\xcb\x0e\xc7\x0cabcdefghijkl\x17b\x131"
        );
        NativeJsonCodec
            .edit(&mut document, b".a[0]", JsonEdit::Remove, &[])
            .ok()
            .expect("remove the nested scalar");
        assert_eq!(document, b"\x7c\x17a\x0b\x17b\x131");
        assert_eq!(NativeJsonCodec.validation_error(&document), 0);

        let mut root = parsed(b"123").jsonb;
        NativeJsonCodec
            .edit(&mut root, b"", JsonEdit::Replace, b"\x131")
            .ok()
            .expect("replace the root scalar");
        assert_eq!(root, b"\xd3\x00\x011");
    }

    #[test]
    fn nesting_limit_is_independent_for_parse_validation_and_pretty_print() {
        let nested = |depth| {
            let mut source = vec![b'['; depth];
            source.push(b'0');
            source.resize(depth * 2 + 1, b']');
            source
        };
        let source = nested(MAX_DEPTH);
        let binary = parsed(&source).jsonb;
        assert_ne!(NativeJsonCodec.validation_error(&binary), 0);
        let registry = registry();
        assert_eq!(
            sql(&registry, b"json", &[Value::Blob(binary.clone())]).unwrap(),
            text(&source)
        );
        assert_eq!(
            sql(&registry, b"json_pretty", &[Value::Blob(binary), text(b"")])
                .unwrap_err()
                .message_bytes(),
            b"JSON nested too deep",
        );
        assert!(matches!(
            NativeJsonCodec.parse_document(&nested(MAX_DEPTH + 1)),
            Err(JsonTextError::Syntax { offset: MAX_DEPTH })
        ));
    }
}
