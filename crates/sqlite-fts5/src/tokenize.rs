//! Built-in FTS5 tokenizers. Token text and input offsets are byte-oriented.

use crate::spine::{
    Fts5Token, Fts5TokenCallback, Fts5TokenizeInput, Fts5TokenizeMode, Fts5Tokenizer,
    Fts5TokenizerFactory,
};
use crate::types::{
    Fts5Api, Fts5LegacyTokenizer, Fts5LegacyTokenizerFactory, Fts5LegacyTokenizerRegistration,
    Fts5Pattern, Fts5Registration,
};
use crate::unicode::{
    fts5_unicode_ascii, fts5_unicode_cat_parse, fts5_unicode_category, fts5_unicode_fold,
    fts5_unicode_is_diacritic,
};
use core::sqliteint::{DbError, DbResult, ResultCode};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use core::utf::{append_one_utf8_character, utf8_read};
use core::util::stricmp;
use std::ops::ControlFlow;

const PORTER_MAX_TOKEN: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Diacritics {
    None = 0,
    Simple = 1,
    Complex = 2,
}

impl Diacritics {
    fn parse(value: &[u8]) -> DbResult<Self> {
        match value {
            b"0" => Ok(Self::None),
            b"1" => Ok(Self::Simple),
            b"2" => Ok(Self::Complex),
            _ => Err(invalid_option()),
        }
    }

    fn fold(self, codepoint: u32) -> u32 {
        fts5_unicode_fold(codepoint as i32, self as i32) as u32
    }
}

fn invalid_option() -> DbError {
    DbError::new(ResultCode::ERROR, "invalid FTS5 tokenizer arguments")
}

fn no_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "FTS5 tokenizer allocation failed")
}

fn c_arg(arg: &[u8]) -> &[u8] {
    &arg[..arg.iter().position(|&b| b == 0).unwrap_or(arg.len())]
}

fn name_eq(name: &[u8], expected: &[u8]) -> bool {
    stricmp(Some(name), Some(expected)) == 0
}

fn options<'a>(
    args: &'a [&'a [u8]],
) -> DbResult<impl DoubleEndedIterator<Item = (&'a [u8], &'a [u8])> + Clone> {
    let (pairs, remainder) = args.as_chunks::<2>();
    if !remainder.is_empty() {
        return Err(invalid_option());
    }
    Ok(pairs.iter().map(|&[name, value]| (name, c_arg(value))))
}

// The core reader uses SQLite's permissive decoding; FTS5 additionally
// replaces the two BMP noncharacters.
fn read_codepoint(text: &mut &[u8]) -> Option<u32> {
    utf8_read(text).map(|code| match code {
        0xfffe | 0xffff => 0xfffd,
        _ => code,
    })
}

fn emit_token(
    emit: &mut Fts5TokenCallback<'_>,
    text: &[u8],
    start: usize,
    end: usize,
) -> DbResult<ControlFlow<()>> {
    emit(Fts5Token {
        text,
        start,
        end,
        flags: 0,
    })
}

enum FoldBuffer {
    Inline([u8; 64]),
    Heap(Vec<u8>),
}

impl FoldBuffer {
    fn new() -> Self {
        Self::Inline([0; 64])
    }

    fn bytes(&mut self) -> &mut [u8] {
        match self {
            Self::Inline(bytes) => bytes,
            Self::Heap(bytes) => bytes,
        }
    }

    fn grow(&mut self, size: usize) -> DbResult<()> {
        if size > SQLITE_MAX_ALLOCATION_SIZE {
            return Err(no_memory());
        }
        let resize = |bytes: &mut Vec<u8>| {
            bytes
                .try_reserve_exact(size - bytes.len())
                .map_err(|_| no_memory())?;
            bytes.resize(size, 0);
            Ok(())
        };
        match self {
            Self::Inline(inline) => {
                let mut bytes = Vec::new();
                resize(&mut bytes)?;
                bytes[..inline.len()].copy_from_slice(inline);
                *self = Self::Heap(bytes);
                Ok(())
            }
            Self::Heap(bytes) => resize(bytes),
        }
    }
}

struct AsciiTokenizer {
    token_chars: [bool; 128],
}

impl AsciiTokenizer {
    fn new(args: &[&[u8]]) -> DbResult<Self> {
        let mut token_chars = std::array::from_fn(|byte| (byte as u8).is_ascii_alphanumeric());
        for (name, value) in options(args)? {
            let token = if name_eq(name, b"tokenchars") {
                true
            } else if name_eq(name, b"separators") {
                false
            } else {
                return Err(invalid_option());
            };
            for &byte in value.iter().filter(|byte| byte.is_ascii()) {
                token_chars[usize::from(byte)] = token;
            }
        }
        Ok(Self { token_chars })
    }
}

impl Fts5LegacyTokenizer for AsciiTokenizer {
    fn tokenize(
        &self,
        _: Fts5TokenizeMode,
        text: &[u8],
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        let is_token = |byte: u8| !byte.is_ascii() || self.token_chars[usize::from(byte)];
        let mut fold = FoldBuffer::new();
        let mut cursor = 0;
        while let Some(skip) = text[cursor..].iter().position(|&byte| is_token(byte)) {
            let start = cursor + skip;
            let len = text[start..]
                .iter()
                .position(|&byte| !is_token(byte))
                .unwrap_or(text.len() - start);
            if len > fold.bytes().len() {
                fold.grow(len.checked_mul(2).ok_or_else(no_memory)?)?;
            }
            let end = start + len;
            let token = &mut fold.bytes()[..len];
            token.copy_from_slice(&text[start..end]);
            token.make_ascii_lowercase();
            if emit_token(emit, token, start, end)?.is_break() {
                break;
            }
            cursor = end;
        }
        Ok(ControlFlow::Continue(()))
    }
}

struct Unicode61Tokenizer {
    token_chars: [u8; 128],
    categories: [u8; 32],
    exceptions: Vec<u32>,
    diacritics: Diacritics,
}

impl Unicode61Tokenizer {
    fn new(args: &[&[u8]]) -> DbResult<Self> {
        let pairs = options(args)?;
        let mut categories = [0; 32];
        let category_spec = pairs
            .clone()
            .rev()
            .find_map(|(name, value)| name_eq(name, b"categories").then_some(value))
            .unwrap_or(b"L* N* Co");
        for spec in category_spec
            .split(|&b| b == b' ' || b == b'\t')
            .filter(|spec| !spec.is_empty())
        {
            fts5_unicode_cat_parse(spec, &mut categories)?;
        }
        let mut tokenizer = Self {
            token_chars: fts5_unicode_ascii(&categories),
            categories,
            exceptions: Vec::new(),
            diacritics: Diacritics::Simple,
        };
        for (name, value) in pairs {
            if name_eq(name, b"remove_diacritics") {
                tokenizer.diacritics = Diacritics::parse(value)?;
            } else if name_eq(name, b"tokenchars") {
                tokenizer.add_exceptions(value, true)?;
            } else if name_eq(name, b"separators") {
                tokenizer.add_exceptions(value, false)?;
            } else if !name_eq(name, b"categories") {
                return Err(invalid_option());
            }
        }
        tokenizer.exceptions.sort_unstable();
        Ok(tokenizer)
    }

    fn add_exceptions(&mut self, mut value: &[u8], token: bool) -> DbResult<()> {
        if value.len() > SQLITE_MAX_ALLOCATION_SIZE / size_of::<u32>() - self.exceptions.len() {
            return Err(no_memory());
        }
        self.exceptions
            .try_reserve_exact(value.len())
            .map_err(|_| no_memory())?;
        while let Some(code) = read_codepoint(&mut value) {
            if code < 128 {
                self.token_chars[code as usize] = u8::from(token);
            } else if (self.categories[fts5_unicode_category(code)] != 0) != token
                && !fts5_unicode_is_diacritic(code as i32)
            {
                self.exceptions.push(code);
            }
        }
        Ok(())
    }

    fn is_token(&self, code: u32) -> bool {
        if code < 128 {
            self.token_chars[code as usize] != 0
        } else {
            (self.categories[fts5_unicode_category(code)] != 0)
                ^ self.exceptions.binary_search(&code).is_ok()
        }
    }
}

impl Fts5LegacyTokenizer for Unicode61Tokenizer {
    fn tokenize(
        &self,
        _: Fts5TokenizeMode,
        text: &[u8],
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        let mut rest = text;
        let mut fold = FoldBuffer::new();
        loop {
            let (start, mut code) = loop {
                let start = text.len() - rest.len();
                match read_codepoint(&mut rest) {
                    Some(code) if self.is_token(code) => break (start, code),
                    Some(_) => (),
                    None => return Ok(ControlFlow::Continue(())),
                }
            };
            let mut written = 0;
            let end = loop {
                let folded = self.diacritics.fold(code);
                if folded != 0 {
                    let mut encoded = [0; 4];
                    let len = append_one_utf8_character(&mut encoded, folded);
                    fold.bytes()[written..written + len].copy_from_slice(&encoded[..len]);
                    written += len;
                }
                let end = text.len() - rest.len();
                if rest.is_empty() {
                    break end;
                }
                let size = fold.bytes().len();
                if written > size - 6 {
                    fold.grow(size.checked_mul(2).ok_or_else(no_memory)?)?;
                }
                let Some(next) = read_codepoint(&mut rest) else {
                    break end;
                };
                if !self.is_token(next) && !fts5_unicode_is_diacritic(next as i32) {
                    break end;
                }
                code = next;
            };
            if emit_token(emit, &fold.bytes()[..written], start, end)?.is_break() {
                return Ok(ControlFlow::Continue(()));
            }
        }
    }
}

struct PorterTokenizer {
    base: Box<dyn Fts5Tokenizer>,
}

struct PorterFactory<Resolve>(Resolve);

impl<Resolve> Fts5TokenizerFactory for PorterFactory<Resolve>
where
    Resolve: Fn(&[u8], &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>>,
{
    fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> {
        let mut args = args;
        while let [name, rest @ ..] = args {
            if !name_eq(name, b"porter") {
                break;
            }
            args = rest;
        }
        let (name, base_args) = match args.split_first() {
            Some((name, args)) => (c_arg(name), args),
            None => (b"unicode61".as_slice(), &[][..]),
        };
        Ok(Box::new(PorterTokenizer {
            base: (self.0)(name, base_args)?,
        }))
    }
}

impl Fts5Tokenizer for PorterTokenizer {
    fn tokenize(
        &self,
        input: Fts5TokenizeInput<'_>,
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        let mut buffer = [0; PORTER_MAX_TOKEN + 1];
        self.base.tokenize(input, &mut |token| {
            if !(3..=PORTER_MAX_TOKEN).contains(&token.text.len()) {
                return emit(token);
            }
            let text = stem_porter(token.text, &mut buffer);
            emit(Fts5Token { text, ..token })
        })
    }
}

fn porter_is_vowel(c: u8, y_is_vowel: bool) -> bool {
    matches!(c, b'a' | b'e' | b'i' | b'o' | b'u') || (y_is_vowel && c == b'y')
}

fn porter_has_vowel(stem: &[u8]) -> bool {
    stem.iter()
        .enumerate()
        .any(|(i, &c)| porter_is_vowel(c, i != 0))
}

fn porter_measure(stem: &[u8]) -> usize {
    let mut previous_consonant = false;
    let mut measure = 0;
    for (i, &c) in stem.iter().enumerate() {
        let consonant = !porter_is_vowel(c, previous_consonant);
        measure += usize::from(i != 0 && !previous_consonant && consonant);
        previous_consonant = consonant;
    }
    measure
}

fn porter_ends_cvc(stem: &[u8]) -> bool {
    if stem.last().is_none_or(|&c| matches!(c, b'w' | b'x' | b'y')) {
        return false;
    }
    let mut mask = 0;
    for &c in stem {
        mask = ((mask << 1) & 7) | u8::from(!porter_is_vowel(c, mask & 1 != 0));
    }
    mask == 0b101
}

type PorterRule = (&'static [u8], &'static [u8]);

const PORTER_STEP_2: &[PorterRule] = &[
    (b"ational", b"ate"),
    (b"tional", b"tion"),
    (b"enci", b"ence"),
    (b"anci", b"ance"),
    (b"izer", b"ize"),
    (b"logi", b"log"),
    (b"bli", b"ble"),
    (b"alli", b"al"),
    (b"entli", b"ent"),
    (b"eli", b"e"),
    (b"ousli", b"ous"),
    (b"ization", b"ize"),
    (b"ation", b"ate"),
    (b"ator", b"ate"),
    (b"alism", b"al"),
    (b"iveness", b"ive"),
    (b"fulness", b"ful"),
    (b"ousness", b"ous"),
    (b"aliti", b"al"),
    (b"iviti", b"ive"),
    (b"biliti", b"ble"),
];

const PORTER_STEP_3: &[PorterRule] = &[
    (b"ical", b"ic"),
    (b"ness", b""),
    (b"icate", b"ic"),
    (b"iciti", b"ic"),
    (b"ful", b""),
    (b"ative", b""),
    (b"alize", b"al"),
];

const PORTER_STEP_4: &[&[u8]] = &[
    b"al", b"ance", b"ence", b"er", b"ic", b"able", b"ible", b"ant", b"ement", b"ment", b"ent",
    b"ion", b"ou", b"ism", b"ate", b"iti", b"ous", b"ive", b"ize",
];

fn porter_prefix_len(word: &[u8], suffix: &[u8]) -> Option<usize> {
    (word.len() > suffix.len() && word.ends_with(suffix)).then(|| word.len() - suffix.len())
}

fn porter_replace(buf: &mut [u8], len: usize, rules: &[PorterRule]) -> usize {
    for &(suffix, replacement) in rules {
        if let Some(prefix) = porter_prefix_len(&buf[..len], suffix) {
            // A matching suffix blocks shorter rules even if its measure fails.
            if porter_measure(&buf[..prefix]) > 0 {
                let end = prefix + replacement.len();
                buf[prefix..end].copy_from_slice(replacement);
                return end;
            }
            break;
        }
    }
    len
}

fn stem_porter<'a>(text: &[u8], buf: &'a mut [u8; PORTER_MAX_TOKEN + 1]) -> &'a [u8] {
    let mut len = text.len();
    buf[..len].copy_from_slice(text);

    if buf[len - 1] == b's' {
        if (len > 4 && buf[..len].ends_with(b"sses")) || (len > 3 && buf[..len].ends_with(b"ies")) {
            len -= 2;
        } else if buf[len - 2] != b's' {
            len -= 1;
        }
    }

    if let Some(prefix) = porter_prefix_len(&buf[..len], b"eed") {
        if porter_measure(&buf[..prefix]) > 0 {
            len -= 1;
        }
    } else if let Some(prefix) = porter_prefix_len(&buf[..len], b"ed")
        .or_else(|| porter_prefix_len(&buf[..len], b"ing"))
        .filter(|&prefix| porter_has_vowel(&buf[..prefix]))
    {
        len = prefix;
        let word = &buf[..len];
        let last = buf[len - 1];
        if [b"at", b"bl", b"iz"]
            .iter()
            .any(|suffix| porter_prefix_len(word, *suffix).is_some())
        {
            buf[len] = b'e';
            len += 1;
        } else if len > 1
            && last == buf[len - 2]
            && !porter_is_vowel(last, false)
            && !matches!(last, b'l' | b's' | b'z')
        {
            len -= 1;
        } else if porter_measure(word) == 1 && porter_ends_cvc(word) {
            buf[len] = b'e';
            len += 1;
        }
    }

    if buf[len - 1] == b'y' && porter_has_vowel(&buf[..len - 1]) {
        buf[len - 1] = b'i';
    }

    len = porter_replace(buf, len, PORTER_STEP_2);
    len = porter_replace(buf, len, PORTER_STEP_3);
    for &suffix in PORTER_STEP_4 {
        if let Some(prefix) = porter_prefix_len(&buf[..len], suffix) {
            if (suffix != b"ion" || matches!(buf[prefix - 1], b's' | b't'))
                && porter_measure(&buf[..prefix]) > 1
            {
                len = prefix;
            }
            break;
        }
    }

    if buf[len - 1] == b'e' {
        let stem = &buf[..len - 1];
        let measure = porter_measure(stem);
        if measure > 1 || (measure == 1 && !porter_ends_cvc(stem)) {
            len -= 1;
        }
    }
    if buf[..len].ends_with(b"ll") && porter_measure(&buf[..len - 1]) > 1 {
        len -= 1;
    }
    &buf[..len]
}

struct TrigramTokenizer {
    fold: bool,
    diacritics: Diacritics,
}

impl TrigramTokenizer {
    fn new(args: &[&[u8]]) -> DbResult<Self> {
        let mut tokenizer = Self {
            fold: true,
            diacritics: Diacritics::None,
        };
        for (name, value) in options(args)? {
            if name_eq(name, b"case_sensitive") {
                tokenizer.fold = match value {
                    b"0" => true,
                    b"1" => false,
                    _ => return Err(invalid_option()),
                };
            } else if name_eq(name, b"remove_diacritics") {
                tokenizer.diacritics = match Diacritics::parse(value)? {
                    Diacritics::None => Diacritics::None,
                    _ => Diacritics::Complex,
                };
            } else {
                return Err(invalid_option());
            }
        }
        if !tokenizer.fold && tokenizer.diacritics != Diacritics::None {
            return Err(invalid_option());
        }
        Ok(tokenizer)
    }

    fn pattern(&self) -> Fts5Pattern {
        if self.diacritics != Diacritics::None {
            Fts5Pattern::None
        } else if self.fold {
            Fts5Pattern::Like
        } else {
            Fts5Pattern::Glob
        }
    }
}

impl Fts5LegacyTokenizer for TrigramTokenizer {
    fn tokenize(
        &self,
        _: Fts5TokenizeMode,
        text: &[u8],
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        let mut rest = text;
        let mut next = || loop {
            let start = text.len() - rest.len();
            let Some(mut code) = read_codepoint(&mut rest) else {
                return (start, 0);
            };
            if self.fold {
                code = self.diacritics.fold(code);
            }
            if code != 0 {
                return (start, code);
            }
        };
        let mut window = [(0, 0); 3];
        for slot in &mut window {
            *slot = next();
            if slot.1 == 0 {
                return Ok(ControlFlow::Continue(()));
            }
        }

        loop {
            let after = next();
            let mut bytes = [0; 12];
            let mut written = 0;
            for (_, code) in window {
                let mut encoded = [0; 4];
                let len = append_one_utf8_character(&mut encoded, code);
                bytes[written..written + len].copy_from_slice(&encoded[..len]);
                written += len;
            }
            let outcome = emit_token(emit, &bytes[..written], window[0].0, after.0)?;
            if outcome.is_break() || after.1 == 0 {
                return Ok(outcome);
            }
            window = [window[1], window[2], after];
        }
    }
}

#[derive(Clone, Copy)]
enum BuiltinTokenizer {
    Unicode61,
    Ascii,
    Trigram,
}

impl Fts5LegacyTokenizerFactory for BuiltinTokenizer {
    fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Fts5LegacyTokenizer>> {
        match self {
            Self::Unicode61 => Ok(Box::new(Unicode61Tokenizer::new(args)?)),
            Self::Ascii => Ok(Box::new(AsciiTokenizer::new(args)?)),
            Self::Trigram => Ok(Box::new(TrigramTokenizer::new(args)?)),
        }
    }
}

/// Whether planning must load the named tokenizer before considering LIKE/GLOB.
pub fn tokenizer_preload(args: &[Vec<u8>]) -> bool {
    args.first().is_some_and(|name| name_eq(name, b"trigram"))
}

/// The optimization supported by a legacy registration with these constructor
/// arguments. A custom tokenizer registered as `trigram` is not the built-in.
pub fn tokenizer_pattern(
    registration: &Fts5LegacyTokenizerRegistration,
    args: &[&[u8]],
) -> DbResult<Fts5Pattern> {
    pattern_for_tokenizer(is_trigram_tokenizer(registration), args)
}

pub(super) fn is_trigram_tokenizer(registration: &Fts5LegacyTokenizerRegistration) -> bool {
    matches!(
        registration
            .user_data
            .as_deref()
            .and_then(|data| data.downcast_ref::<BuiltinTokenizer>()),
        Some(BuiltinTokenizer::Trigram)
    )
}

pub(super) fn pattern_for_tokenizer(trigram: bool, args: &[&[u8]]) -> DbResult<Fts5Pattern> {
    if trigram {
        Ok(TrigramTokenizer::new(args)?.pattern())
    } else {
        Ok(Fts5Pattern::None)
    }
}

/// Register built-ins in SQLite's order (Unicode61 is the initial default).
///
/// `resolve_v2` is the connection's live named tokenizer constructor, including
/// legacy-to-v2 adaptation. Porter uses it on each construction so later
/// registrations can supply or shadow its base tokenizer.
pub fn tokenizer_init(
    api: &mut dyn Fts5Api,
    resolve_v2: impl Fn(&[u8], &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> + Send + 'static,
) -> DbResult<()> {
    for (name, kind) in [
        (b"unicode61".as_slice(), BuiltinTokenizer::Unicode61),
        (b"ascii", BuiltinTokenizer::Ascii),
        (b"trigram", BuiltinTokenizer::Trigram),
    ] {
        api.create_tokenizer(
            name,
            Fts5Registration {
                implementation: Box::new(kind),
                user_data: Some(Box::new(kind)),
            },
        )?;
    }
    api.create_tokenizer_v2(
        b"porter",
        Fts5Registration {
            implementation: Box::new(PorterFactory(resolve_v2)),
            user_data: None,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{
        Fts5AuxiliaryRegistration, Fts5TokenizerInstance, Fts5TokenizerRegistration,
    };

    type Token = (Vec<u8>, usize, usize);

    fn tokens(tokenizer: &dyn Fts5LegacyTokenizer, text: &[u8]) -> Vec<Token> {
        let mut output = Vec::new();
        let outcome = tokenizer
            .tokenize(Fts5TokenizeMode::Document, text, &mut |token| {
                assert_eq!(token.flags, 0);
                output.push((token.text.to_vec(), token.start, token.end));
                Ok(ControlFlow::Continue(()))
            })
            .unwrap();
        assert_eq!(outcome, ControlFlow::Continue(()));
        output
    }

    #[test]
    fn ascii_options_fold_only_ascii_and_keep_raw_high_bytes() {
        let tokenizer =
            AsciiTokenizer::new(&[b"TOKENCHARS", b"_\0-", b"separators", b"A\xff"]).unwrap();
        assert_eq!(
            tokens(&tokenizer, b"A hi_-\xffZ\0End"),
            [
                (b"hi_".to_vec(), 2, 5),
                (b"\xffz".to_vec(), 6, 8),
                (b"end".to_vec(), 9, 12),
            ]
        );
        assert_eq!(tokens(&tokenizer, &[b'B'; 65]), [(vec![b'b'; 65], 0, 65)]);
        assert!(AsciiTokenizer::new(&[b"tokenchars"]).is_err());
        assert!(AsciiTokenizer::new(&[b"categories", b"L*"]).is_err());
    }

    #[test]
    fn unicode_options_use_last_categories_and_category_relative_exceptions() {
        let alnum = Unicode61Tokenizer::new(&[
            b"categories",
            b"invalid",
            b"tokenchars",
            b"-",
            b"CATEGORIES",
            b" \tLu Ndextra ",
        ])
        .unwrap();
        assert_eq!(
            tokens(&alnum, "aABC-é4".as_bytes()),
            [(b"abc-".to_vec(), 1, 5), (b"4".to_vec(), 7, 8)]
        );
        let excluded = Unicode61Tokenizer::new(&[
            b"separators",
            "Xé".as_bytes(),
            b"tokenchars",
            "Xé".as_bytes(),
        ])
        .unwrap();
        assert_eq!(
            tokens(&excluded, "XéX".as_bytes()),
            [(b"x".to_vec(), 0, 1), (b"x".to_vec(), 3, 4)]
        );
        assert!(Unicode61Tokenizer::new(&[b"categories", b"Lu\n Nd Qx"]).is_err());
        assert!(Unicode61Tokenizer::new(&[b"remove_diacritics", b"02"]).is_err());
    }

    #[test]
    fn unicode_modes_combining_offsets_and_permissive_utf8() {
        let input = "Éộe\u{301}!\u{301}A";
        for (mode, first) in [(b"0", "éộe\u{301}"), (b"1", "eộe"), (b"2", "eoe")] {
            let tokenizer = Unicode61Tokenizer::new(&[b"remove_diacritics", mode]).unwrap();
            assert_eq!(
                tokens(&tokenizer, input.as_bytes()),
                [(first.as_bytes().to_vec(), 0, 8), (b"a".to_vec(), 11, 12)]
            );
        }
        let tokenizer = Unicode61Tokenizer::new(&[b"categories", b"L* So"]).unwrap();
        assert_eq!(
            tokens(&tokenizer, b"A\xef\xbf\xbf!\x80Z"),
            [
                ("a\u{fffd}".as_bytes().to_vec(), 0, 4),
                (b"z".to_vec(), 6, 7)
            ]
        );
        assert_eq!(
            tokens(&tokenizer, b"A\xef\xbf\xbf\x80Z"),
            [(b"a\xf7\xbf\xbf\x80z".to_vec(), 0, 6)]
        );
        let long = "Ä".repeat(130);
        assert_eq!(
            tokens(&tokenizer, long.as_bytes()),
            [(vec![b'a'; 130], 0, long.len())]
        );
    }

    #[test]
    fn trigram_slides_over_codepoints_and_spans_skipped_bytes() {
        let folded = TrigramTokenizer::new(&[]).unwrap();
        assert_eq!(
            tokens(&folded, b"\0\xc3\x84B\0C\xd0\x94"),
            [
                ("äbc".as_bytes().to_vec(), 1, 6),
                ("bcд".as_bytes().to_vec(), 3, 8)
            ]
        );
        let sensitive = TrigramTokenizer::new(&[b"case_sensitive", b"1"]).unwrap();
        assert_eq!(tokens(&sensitive, b"A\0BC"), [(b"ABC".to_vec(), 0, 4)]);
        assert!(tokens(&sensitive, b"A\0B").is_empty());
        for mode in [b"1", b"2"] {
            let accentless = TrigramTokenizer::new(&[b"remove_diacritics", mode]).unwrap();
            assert_eq!(
                tokens(
                    &accentless,
                    "\u{301}\u{1ed9}B\u{301}C\u{301}D\u{301}".as_bytes()
                ),
                [(b"obc".to_vec(), 2, 11), (b"bcd".to_vec(), 5, 14)]
            );
        }
        assert!(TrigramTokenizer::new(&[b"case_sensitive", b"2"]).is_err());
        assert!(
            TrigramTokenizer::new(&[b"case_sensitive", b"1", b"remove_diacritics", b"1"]).is_err()
        );
    }

    #[test]
    fn unicode_and_trigram_share_supplementary_plane_folding() {
        let input = "!\u{10400}AB";
        let unicode = Unicode61Tokenizer::new(&[]).unwrap();
        let trigram = TrigramTokenizer::new(&[]).unwrap();
        let folded = "\u{10428}ab".as_bytes();
        assert_eq!(
            tokens(&unicode, input.as_bytes()),
            [(folded.to_vec(), 1, 7)]
        );
        assert_eq!(
            tokens(&trigram, input.as_bytes()),
            [
                ("!\u{10428}a".as_bytes().to_vec(), 0, 6),
                (folded.to_vec(), 1, 7)
            ]
        );
    }

    #[test]
    fn callbacks_stop_immediately_and_propagate_errors() {
        let ascii = AsciiTokenizer::new(&[]).unwrap();
        let unicode = Unicode61Tokenizer::new(&[]).unwrap();
        let trigram = TrigramTokenizer::new(&[]).unwrap();
        let error = DbError::new(ResultCode(ResultCode::IOERR.0 | (1 << 8)), "callback");
        for (tokenizer, expected) in [
            (
                &ascii as &dyn Fts5LegacyTokenizer,
                ControlFlow::Continue(()),
            ),
            (&unicode, ControlFlow::Continue(())),
            (&trigram, ControlFlow::Break(())),
        ] {
            let mut visits = 0;
            let result = tokenizer
                .tokenize(Fts5TokenizeMode::Auxiliary, b"abc def", &mut |_| {
                    visits += 1;
                    Ok(ControlFlow::Break(()))
                })
                .unwrap();
            assert_eq!((result, visits), (expected, 1));
            visits = 0;
            let result = tokenizer.tokenize(Fts5TokenizeMode::Query, b"abc def", &mut |_| {
                visits += 1;
                Err(error.clone())
            });
            assert_eq!((result, visits), (Err(error.clone()), 1));
        }
    }

    #[test]
    fn porter_stems_in_source_rule_order() {
        let mut buf = [0; PORTER_MAX_TOKEN + 1];
        for (word, stem) in [
            ("sses", "sse"),
            ("caresses", "caress"),
            ("ponies", "poni"),
            ("eed", "e"),
            ("eeded", "eed"),
            ("agreed", "agre"),
            ("hopping", "hop"),
            ("filing", "file"),
            ("yyed", "y"),
            ("happy", "happi"),
            ("relational", "relat"),
            ("conflated", "conflat"),
            ("triplicate", "triplic"),
            ("adoption", "adopt"),
            ("million", "million"),
            ("replacement", "replac"),
            ("controll", "control"),
        ] {
            assert_eq!(
                stem_porter(word.as_bytes(), &mut buf),
                stem.as_bytes(),
                "{word}"
            );
        }
    }

    #[derive(Default)]
    struct Registry {
        legacy: Vec<(Vec<u8>, Fts5LegacyTokenizerRegistration)>,
        porter: Option<Fts5TokenizerRegistration>,
        reject: Option<&'static [u8]>,
    }

    impl Fts5Api for Registry {
        fn create_tokenizer(
            &mut self,
            name: &[u8],
            registration: Fts5LegacyTokenizerRegistration,
        ) -> DbResult<()> {
            if self.reject == Some(name) {
                return Err(DbError::new(ResultCode::NOMEM, "register tokenizer"));
            }
            self.legacy.push((name.to_vec(), registration));
            Ok(())
        }

        fn find_tokenizer(
            &self,
            name: Option<&[u8]>,
        ) -> DbResult<&Fts5LegacyTokenizerRegistration> {
            match name {
                Some(name) => self.legacy.iter().rev().find(|(key, _)| name_eq(key, name)),
                None => self.legacy.first(),
            }
            .map(|(_, registration)| registration)
            .ok_or_else(invalid_option)
        }

        fn create_function(&mut self, _: &[u8], _: Fts5AuxiliaryRegistration) -> DbResult<()> {
            Err(invalid_option())
        }

        fn create_tokenizer_v2(
            &mut self,
            name: &[u8],
            registration: Fts5TokenizerRegistration,
        ) -> DbResult<()> {
            assert_eq!(name, b"porter");
            self.porter = Some(registration);
            Ok(())
        }

        fn find_tokenizer_v2(&self, name: Option<&[u8]>) -> DbResult<&Fts5TokenizerRegistration> {
            self.porter
                .as_ref()
                .filter(|_| name == Some(b"porter"))
                .ok_or_else(invalid_option)
        }
    }

    struct Custom;

    impl Fts5Tokenizer for Custom {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            assert_eq!(input.locale, Some(b"x\0\xff".as_slice()));
            assert_eq!(input.mode, Fts5TokenizeMode::QueryPrefix);
            emit(Fts5Token {
                text: input.text,
                start: 5,
                end: 5 + input.text.len(),
                flags: Fts5Token::COLOCATED,
            })
        }
    }

    fn resolve(name: &[u8], args: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> {
        if name == b"custom" {
            assert_eq!(args, &[b"\xffarg".as_slice()]);
            Ok(Box::new(Custom))
        } else if name == b"unicode61" {
            let base = BuiltinTokenizer::Unicode61.create(args)?;
            Ok(Box::new(Fts5TokenizerInstance::Legacy(base)))
        } else {
            Err(DbError::new(ResultCode::ERROR, "base tokenizer not found"))
        }
    }

    #[test]
    fn registration_order_pattern_identity_and_preload() {
        let mut registry = Registry::default();
        tokenizer_init(&mut registry, resolve).unwrap();
        let names: Vec<_> = registry
            .legacy
            .iter()
            .map(|(name, _)| name.as_slice())
            .collect();
        assert_eq!(names, [b"unicode61".as_slice(), b"ascii", b"trigram"]);
        let trigram = registry.find_tokenizer(Some(b"TRIGRAM")).unwrap();
        for (args, expected) in [
            (&[][..], Fts5Pattern::Like),
            (&[b"case_sensitive".as_slice(), b"1"][..], Fts5Pattern::Glob),
            (
                &[b"remove_diacritics".as_slice(), b"1"][..],
                Fts5Pattern::None,
            ),
        ] {
            assert_eq!(tokenizer_pattern(trigram, args), Ok(expected));
        }
        registry
            .create_tokenizer(
                b"trigram",
                Fts5Registration {
                    implementation: Box::new(BuiltinTokenizer::Ascii),
                    user_data: None,
                },
            )
            .unwrap();
        let replacement = registry.find_tokenizer(Some(b"trigram")).unwrap();
        assert_eq!(tokenizer_pattern(replacement, &[]), Ok(Fts5Pattern::None));
        assert!(tokenizer_preload(&[b"TrIgRaM".to_vec()]));
        assert!(!tokenizer_preload(&[]));
        assert!(!tokenizer_preload(&[
            b"porter".to_vec(),
            b"trigram".to_vec()
        ]));
        assert!(registry.find_tokenizer_v2(Some(b"porter")).is_ok());

        let mut rejected = Registry {
            reject: Some(b"ascii"),
            ..Registry::default()
        };
        assert_eq!(
            tokenizer_init(&mut rejected, resolve).unwrap_err().code,
            ResultCode::NOMEM
        );
        assert_eq!(rejected.legacy.len(), 1);
        assert!(rejected.porter.is_none());
    }

    #[test]
    fn porter_preserves_v2_metadata_stop_outcome_and_size_limits() {
        let factory = PorterFactory(resolve);
        let tokenizer = factory
            .create(&[b"PoRtEr", b"porter", b"custom", b"\xffarg"])
            .unwrap();
        for (len, expected_len) in [(2, 2), (PORTER_MAX_TOKEN, PORTER_MAX_TOKEN - 1), (65, 65)] {
            let mut word = vec![b'a'; len];
            word[len - 1] = b's';
            let outcome = tokenizer
                .tokenize(
                    Fts5TokenizeInput {
                        mode: Fts5TokenizeMode::QueryPrefix,
                        text: &word,
                        locale: Some(b"x\0\xff"),
                    },
                    &mut |token| {
                        assert_eq!(token.text, &word[..expected_len]);
                        assert_eq!((token.start, token.end), (5, 5 + len));
                        assert_eq!(token.flags, Fts5Token::COLOCATED);
                        Ok(ControlFlow::Break(()))
                    },
                )
                .unwrap();
            assert_eq!(outcome, ControlFlow::Break(()));
        }
        let default = factory.create(&[b"PORTER"]).unwrap();
        let mut visits = 0;
        let result = default.tokenize(
            Fts5TokenizeInput {
                mode: Fts5TokenizeMode::Document,
                text: "CAFÉS HOPPING".as_bytes(),
                locale: None,
            },
            &mut |token| {
                assert_eq!(token.text, b"cafe");
                visits += 1;
                Ok(ControlFlow::Break(()))
            },
        );
        assert_eq!((result, visits), (Ok(ControlFlow::Continue(())), 1));
        assert_eq!(
            factory.create(&[b"missing"]).err(),
            Some(DbError::new(ResultCode::ERROR, "base tokenizer not found"))
        );
    }
}
