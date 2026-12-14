//! SQLite's byte tokenizer and the input driver for the Lemon grammar.

use crate::keywordhash::sqlite3_keyword_code;
use crate::parse::part_01::{
    token_diagnostic, GrammarActions, Lookahead, Minor, ParseError, ParseFailure, ParseStep,
    Parser, ParserTrace, Reduction, ReductionDiagnostic, Rule, StackEntry,
};
use crate::parse::part_02::sqlite3_parser_fallback;
use crate::parse::TokenKind::{
    self, As, BitAnd, BitNot, BitOr, Blob, Comma, Comment, Concat, Dot, Eq, Filter, Float, Ge, Gt,
    Id, Illegal, Integer, JoinKw, LShift, Le, Lp, Lt, Minus, Ne, Over, Plus, Ptr, QNumber, RShift,
    Rem, Rp, Semi, Slash, Space, Star, String, Variable, Window,
};
use core::global::{is_digit, is_space, is_xdigit, SQLITE3_CTYPE_MAP};
use core::malloc::ConnectionMemory;
use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{DbError, InterruptFlag, ResultCode, Token, SQLITE_DIGIT_SEPARATOR};
use core::sqlitelimit::{SQLITE_MAX_LENGTH, SQLITE_MAX_PARSER_DEPTH, SQLITE_MAX_SQL_LENGTH};
use std::ops::Range;

pub(crate) use core::global::to_lower as char_map;

#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum CharClass {
    X,
    KeywordStart,
    Keyword,
    Digit,
    Dollar,
    VarAlpha,
    VarNum,
    Space,
    Quote,
    Bracket,
    Pipe,
    Minus,
    Lt,
    Gt,
    Eq,
    Bang,
    Slash,
    Lp,
    Rp,
    Semi,
    Plus,
    Star,
    Percent,
    Comma,
    And,
    Tilde,
    Dot,
    Id,
    Illegal,
    Nul,
    Bom,
}

const fn class_table() -> [CharClass; 256] {
    use CharClass::*;
    let mut table = [Illegal; 256];
    let mut n = 0;
    while n < table.len() {
        table[n] = match n as u8 {
            b'x' | b'X' => X,
            b'y'..=b'z' | b'Y'..=b'Z' | b'_' => Keyword,
            b'a'..=b'w' | b'A'..=b'W' => KeywordStart,
            b'0'..=b'9' => Digit,
            b'$' => Dollar,
            b'@' | b'#' | b':' => VarAlpha,
            b'?' => VarNum,
            b' ' | b'\t' | b'\n' | b'\x0c' | b'\r' => Space,
            b'\'' | b'"' | b'`' => Quote,
            b'[' => Bracket,
            b'|' => Pipe,
            b'-' => Minus,
            b'<' => Lt,
            b'>' => Gt,
            b'=' => Eq,
            b'!' => Bang,
            b'/' => Slash,
            b'(' => Lp,
            b')' => Rp,
            b';' => Semi,
            b'+' => Plus,
            b'*' => Star,
            b'%' => Percent,
            b',' => Comma,
            b'&' => And,
            b'~' => Tilde,
            b'.' => Dot,
            0xef => Bom,
            0x80..=0xff => Id,
            0 => Nul,
            _ => Illegal,
        };
        n += 1;
    }
    table
}

const CHAR_CLASS: [CharClass; 256] = class_table();

const fn id_char(byte: u8) -> bool {
    SQLITE3_CTYPE_MAP[byte as usize] & 0x46 != 0
}

pub const fn sqlite3_is_id_char(byte: u8) -> bool {
    id_char(byte)
}

fn byte_at(bytes: &[u8], index: usize) -> u8 {
    bytes.get(index).copied().unwrap_or(0)
}

/// Return the kind and byte length of the first token. NUL and end of slice
/// are equivalent and return `(Illegal, 0)`. Bytes are never decoded as UTF-8.
pub fn sqlite3_get_token(bytes: &[u8]) -> (TokenKind, usize) {
    let at = |i| byte_at(bytes, i);
    let first = at(0);
    let second = at(1);
    let class = |b| CHAR_CLASS[usize::from(b)];
    let mut end = 1;
    let kind = match class(first) {
        CharClass::Space => {
            while is_space(at(end)) {
                end += 1;
            }
            Space
        }
        CharClass::Minus => match second {
            b'-' => {
                end = 2;
                while !matches!(at(end), 0 | b'\n') {
                    end += 1;
                }
                Comment
            }
            b'>' => return (Ptr, 2 + usize::from(at(2) == b'>')),
            _ => Minus,
        },
        CharClass::Slash if second == b'*' && at(2) != 0 => {
            end = 2;
            while at(end) != 0 {
                if at(end) == b'*' && at(end + 1) == b'/' {
                    return (Comment, end + 2);
                }
                end += 1;
            }
            Comment
        }
        CharClass::Slash => Slash,
        CharClass::Lt => match second {
            b'=' => return (Le, 2),
            b'>' => return (Ne, 2),
            b'<' => return (LShift, 2),
            _ => Lt,
        },
        CharClass::Gt => match second {
            b'=' => return (Ge, 2),
            b'>' => return (RShift, 2),
            _ => Gt,
        },
        CharClass::Eq => return (Eq, 1 + usize::from(second == b'=')),
        CharClass::Bang if second == b'=' => return (Ne, 2),
        CharClass::Pipe if second == b'|' => return (Concat, 2),
        CharClass::Pipe => BitOr,
        CharClass::Lp => Lp,
        CharClass::Rp => Rp,
        CharClass::Semi => Semi,
        CharClass::Plus => Plus,
        CharClass::Star => Star,
        CharClass::Percent => Rem,
        CharClass::Comma => Comma,
        CharClass::And => BitAnd,
        CharClass::Tilde => BitNot,
        CharClass::Quote => loop {
            match at(end) {
                0 => return (Illegal, end),
                c if c == first => {
                    end += 1;
                    if at(end) != first {
                        return (if first == b'\'' { String } else { Id }, end);
                    }
                    end += 1;
                }
                _ => end += 1,
            }
        },
        CharClass::Bracket => {
            while !matches!(at(end), 0 | b']') {
                end += 1;
            }
            return if at(end) == b']' {
                (Id, end + 1)
            } else {
                (Illegal, end)
            };
        }
        CharClass::Dot if !is_digit(second) => Dot,
        CharClass::Dot | CharClass::Digit => return number(bytes),
        CharClass::VarNum => {
            while is_digit(at(end)) {
                end += 1;
            }
            Variable
        }
        CharClass::Dollar | CharClass::VarAlpha => return named_variable(bytes),
        CharClass::KeywordStart => {
            while class(at(end)) <= CharClass::Keyword {
                end += 1;
            }
            if !id_char(at(end)) {
                return (sqlite3_keyword_code(&bytes[..end]), end);
            }
            Id
        }
        CharClass::X if second == b'\'' => {
            end = 2;
            while is_xdigit(at(end)) {
                end += 1;
            }
            if at(end) == b'\'' && end % 2 == 0 {
                return (Blob, end + 1);
            }
            while !matches!(at(end), 0 | b'\'') {
                end += 1;
            }
            return (Illegal, end + usize::from(at(end) == b'\''));
        }
        CharClass::Bom if second == 0xbb && at(2) == 0xbf => return (Space, 3),
        CharClass::Keyword | CharClass::X | CharClass::Id | CharClass::Bom => Id,
        CharClass::Nul => return (Illegal, 0),
        CharClass::Illegal | CharClass::Bang => Illegal,
    };
    if kind == Id {
        while id_char(at(end)) {
            end += 1;
        }
    }
    (kind, end)
}

fn digit_run(bytes: &[u8], mut n: usize, digit: fn(u8) -> bool, kind: &mut TokenKind) -> usize {
    loop {
        let byte = byte_at(bytes, n);
        if byte == SQLITE_DIGIT_SEPARATOR {
            *kind = QNumber;
        } else if !digit(byte) {
            return n;
        }
        n += 1;
    }
}

fn number(bytes: &[u8]) -> (TokenKind, usize) {
    let at = |i| byte_at(bytes, i);
    let mut kind = Integer;
    let mut end;
    if at(0) == b'0' && matches!(at(1), b'x' | b'X') && is_xdigit(at(2)) {
        end = digit_run(bytes, 3, is_xdigit, &mut kind);
    } else {
        end = digit_run(bytes, 0, is_digit, &mut kind);
        if at(end) == b'.' {
            if kind == Integer {
                kind = Float;
            }
            end = digit_run(bytes, end + 1, is_digit, &mut kind);
        }
        if matches!(at(end), b'e' | b'E') {
            let exp = end + 1 + usize::from(matches!(at(end + 1), b'+' | b'-'));
            if is_digit(at(exp)) {
                if kind == Integer {
                    kind = Float;
                }
                end = digit_run(bytes, exp + 1, is_digit, &mut kind);
            }
        }
    }
    while id_char(at(end)) {
        kind = Illegal;
        end += 1;
    }
    (kind, end)
}

fn named_variable(bytes: &[u8]) -> (TokenKind, usize) {
    let at = |i| byte_at(bytes, i);
    let mut end = 1;
    let mut has_name = false;
    loop {
        match at(end) {
            c if id_char(c) => {
                has_name = true;
                end += 1;
            }
            b':' if at(end + 1) == b':' => end += 2,
            b'(' if has_name => {
                end += 1;
                while !matches!(at(end), 0 | b')') && !is_space(at(end)) {
                    end += 1;
                }
                return if at(end) == b')' {
                    (Variable, end + 1)
                } else {
                    (Illegal, end)
                };
            }
            _ => return (if has_name { Variable } else { Illegal }, end),
        }
    }
}

fn get_token(input: &mut &[u8]) -> TokenKind {
    loop {
        let (kind, len) = sqlite3_get_token(input);
        *input = &input[len..];
        match kind {
            Space | Comment => {}
            Id | String | JoinKw | Window | Over => return Id,
            other => return sqlite3_parser_fallback(other).unwrap_or(other),
        }
    }
}

fn analyze_window_keyword(mut tail: &[u8]) -> TokenKind {
    if get_token(&mut tail) == Id && get_token(&mut tail) == As {
        Window
    } else {
        Id
    }
}

fn analyze_over_keyword(mut tail: &[u8], last: Option<TokenKind>) -> TokenKind {
    if last == Some(Rp) && matches!(get_token(&mut tail), Lp | Id) {
        Over
    } else {
        Id
    }
}

fn analyze_filter_keyword(mut tail: &[u8], last: Option<TokenKind>) -> TokenKind {
    if last == Some(Rp) && get_token(&mut tail) == Lp {
        Filter
    } else {
        Id
    }
}

pub const SQLITE_PREPARE_DONT_LOG: u8 = 0x10;

/// Connection policy relevant to lexing and parsing. The compiler owns its
/// semantic parse context, including nested parse scopes and cleanup.
#[derive(Clone, Copy)]
pub struct ParseOptions<'a> {
    pub sql_length_limit: usize,
    pub parser_depth_limit: i32,
    pub error_length_limit: u32,
    pub comments_enabled: bool,
    pub schema_reparse: bool,
    pub prep_flags: u8,
    pub interrupt: Option<&'a InterruptFlag>,
    pub active_vms: bool,
    /// A nested compiler parse runs through EOF rather than stopping at `cmdx`.
    pub nested: bool,
}

impl Default for ParseOptions<'_> {
    fn default() -> Self {
        Self {
            sql_length_limit: SQLITE_MAX_SQL_LENGTH as usize,
            parser_depth_limit: SQLITE_MAX_PARSER_DEPTH,
            error_length_limit: SQLITE_MAX_LENGTH as u32,
            comments_enabled: true,
            schema_reparse: false,
            prep_flags: 0,
            interrupt: None,
            active_vms: false,
            nested: false,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StatementStatus {
    Empty,
    Statement,
}

#[derive(Debug)]
pub struct ParseOutput<'sql> {
    pub consumed: Range<usize>,
    pub tail: &'sql [u8],
    pub last_token: Option<Token<'sql>>,
    /// Span of the first error, even if a later diagnostic replaces its text.
    pub first_error_span: Option<Range<usize>>,
    pub result: Result<StatementStatus, ParseError>,
}

struct RunActions<'a, A> {
    actions: &'a mut A,
    has_statement: bool,
}

impl<'sql, A: GrammarActions<'sql>> GrammarActions<'sql> for RunActions<'_, A> {
    type Value = A::Value;

    fn reduce(
        &mut self,
        reduction: Reduction<'sql>,
        rhs: &mut [StackEntry<'sql, Self::Value>],
    ) -> Result<Minor<'sql, Self::Value>, ParseError> {
        let value = self.actions.reduce(reduction, rhs)?;
        self.has_statement |= reduction.rule == Rule::FINISH_STATEMENT;
        Ok(value)
    }

    fn take_reduction_diagnostic(&mut self) -> Option<ReductionDiagnostic<'sql>> {
        self.actions.take_reduction_diagnostic()
    }

    fn trace(&mut self, event: ParserTrace) {
        self.actions.trace(event);
    }

    fn fault(&mut self, probe: i32) -> ResultCode {
        self.actions.fault(probe)
    }

    fn connection_memory(&self) -> Option<&ConnectionMemory> {
        self.actions.connection_memory()
    }
}

/// Parse through the first statement (or EOF when nested). A parser failure
/// consumes its lookahead, while a lexer failure leaves the tail at the
/// offending token. Offsets always refer to the original input slice.
pub fn sqlite3_run_parser<'sql>(
    sql: &'sql [u8],
    options: ParseOptions<'_>,
    actions: &mut impl GrammarActions<'sql>,
) -> ParseOutput<'sql> {
    if let Some(interrupt) = options.interrupt.filter(|_| !options.active_vms) {
        interrupt.store(false);
    }

    let mut parser = Parser::new(options.parser_depth_limit);
    let mut actions = RunActions {
        actions,
        has_statement: false,
    };
    let started_with_oom = actions
        .connection_memory()
        .is_some_and(ConnectionMemory::malloc_failed);
    let mut offset = 0;
    let mut last_kind = None;
    let mut last_token = None;
    let mut result = loop {
        let (kind, len) = sqlite3_get_token(&sql[offset..]);
        let end = offset + len;
        if end > options.sql_length_limit {
            break Err(ParseFailure::finalized(
                DbError::new(ResultCode::TOOBIG, "string or blob too big").into(),
            ));
        }
        let token = Token {
            bytes: &sql[offset..end],
            offset,
        };
        let kind = if kind.code() >= Window.code() {
            if options.interrupt.is_some_and(InterruptFlag::load) {
                break Err(ParseFailure::finalized(
                    DbError::new(ResultCode::INTERRUPT, "interrupted").into(),
                ));
            }
            match kind {
                Space => {
                    offset = end;
                    continue;
                }
                Illegal if len == 0 => (last_kind != Some(Semi)).then_some(Semi),
                Window => Some(analyze_window_keyword(&sql[end..])),
                Over => Some(analyze_over_keyword(&sql[end..], last_kind)),
                Filter => Some(analyze_filter_keyword(&sql[end..], last_kind)),
                Comment if options.comments_enabled || options.schema_reparse => {
                    offset = end;
                    continue;
                }
                QNumber => Some(QNumber),
                Comment | Illegal => {
                    break Err(token_diagnostic(
                        token,
                        b"unrecognized token: \"",
                        b"\"",
                        options.error_length_limit,
                        actions.connection_memory(),
                    ));
                }
                _ => unreachable!("non-lexer token in SQL input"),
            }
        } else {
            Some(kind)
        };

        last_kind = kind;
        last_token = Some(token);
        let step = parser.step_with_diagnostics(
            Lookahead { kind, token },
            &mut actions,
            options.error_length_limit,
        );
        offset = end;
        match step {
            Err(error) => break Err(error),
            Ok(_)
                if !started_with_oom
                    && actions
                        .connection_memory()
                        .is_some_and(ConnectionMemory::malloc_failed) =>
            {
                break Err(ParseFailure::finalized(
                    DbError::new(ResultCode::NOMEM, "out of memory").into(),
                ));
            }
            Ok(ParseStep::Accepted) => {
                break Ok(if actions.has_statement {
                    StatementStatus::Statement
                } else {
                    StatementStatus::Empty
                });
            }
            Ok(ParseStep::Shifted) if actions.has_statement && !options.nested => {
                break Ok(StatementStatus::Statement);
            }
            Ok(ParseStep::Shifted) => {}
        }
    };

    parser.finalize(&mut actions);
    if let Some(memory) = actions.connection_memory() {
        if result
            .as_ref()
            .is_err_and(|e| e.error.error.code == ResultCode::NOMEM)
        {
            memory.oom_fault();
        }
        if memory.malloc_failed() {
            result = Err(match result {
                Ok(_) => {
                    ParseFailure::finalized(DbError::new(ResultCode::NOMEM, "out of memory").into())
                }
                Err(mut failure) => {
                    let error = &mut failure.error.error;
                    if !started_with_oom && error.code != ResultCode::NOMEM {
                        // A newly latched OOM replaces the diagnostic without allocating text.
                        *error = DbError::new(ResultCode::NOMEM, "out of memory");
                        failure.error.span = None;
                        failure.has_diagnostic = false;
                    } else {
                        error.code = ResultCode::NOMEM;
                    }
                    failure
                }
            });
        }
    }
    if let Err(failure) = &result {
        if options.prep_flags & SQLITE_PREPARE_DONT_LOG == 0 {
            let error = &failure.error.error;
            // SQLite cannot allocate fallback text after OOM has been latched.
            let message = (failure.has_diagnostic || error.code != ResultCode::NOMEM)
                .then(|| error.message_bytes());
            sqlite3_log(
                error.code,
                b"%s in \"%s\"",
                &[PrintfArg::Text(message), PrintfArg::Text(Some(sql))],
                &mut PrintfContext::default(),
            )
            .expect("fixed SQL diagnostic format");
        }
    }
    ParseOutput {
        consumed: 0..offset,
        tail: &sql[offset..],
        last_token,
        first_error_span: result
            .as_ref()
            .err()
            .and_then(|failure| failure.first_error_span.clone()),
        result: result.map_err(|failure| failure.error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::TokenKind::Select;
    use core::global::SQLITE3_CONFIG;
    use core::malloc::{DbMemory, Heap};
    use core::sqliteint::LogSink;
    use std::sync::{Arc, Mutex};

    fn tokens(input: &[u8], cases: &[(TokenKind, &[u8])]) {
        let mut tail = input;
        for &(kind, bytes) in cases {
            let (actual, len) = sqlite3_get_token(tail);
            assert_eq!((actual, &tail[..len]), (kind, bytes), "{tail:?}");
            tail = &tail[len..];
        }
        assert_eq!(sqlite3_get_token(tail), (Illegal, 0), "{tail:?}");
    }

    #[test]
    fn lexer_distinguishes_operators_trivia_and_nul_terminated_comments() {
        tokens(
            b"\x0b \x0b--x\r\n/**/->>->==!=<><=<<>=>>||&~\0ignored",
            &[
                (Illegal, b"\x0b"),
                (Space, b" \x0b"),
                (Comment, b"--x\r"),
                (Space, b"\n"),
                (Comment, b"/**/"),
                (Ptr, b"->>"),
                (Ptr, b"->"),
                (Eq, b"=="),
                (Ne, b"!="),
                (Ne, b"<>"),
                (Le, b"<="),
                (LShift, b"<<"),
                (Ge, b">="),
                (RShift, b">>"),
                (Concat, b"||"),
                (BitAnd, b"&"),
                (BitNot, b"~"),
            ],
        );
        tokens(b"/*", &[(Slash, b"/"), (Star, b"*")]);
        tokens(b"/*/\0end", &[(Comment, b"/*/")]);
        tokens(b"--tail", &[(Comment, b"--tail")]);
        for byte in 1..=u8::MAX {
            assert_eq!(sqlite3_get_token(&[byte]).1, 1, "{byte:#04x}");
        }
    }

    #[test]
    fn lexer_preserves_identifier_and_literal_bytes_and_stops_at_exact_boundaries() {
        tokens(
                        b"\xef\xbb\xbfSELECT select9 select$ select\xef\xbb\xbf \xff\xef\xbb _x 'a''b' \"z\"\"\" `b``c` [a]]\0",
                        &[
                            (Space, b"\xef\xbb\xbf"),
                            (Select, b"SELECT"),
                            (Space, b" "),
                            (Id, b"select9"),
                            (Space, b" "),
                            (Id, b"select$"),
                            (Space, b" "),
                            (Id, b"select\xef\xbb\xbf"),
                            (Space, b" "),
                            (Id, b"\xff\xef\xbb"),
                            (Space, b" "),
                            (Id, b"_x"),
                            (Space, b" "),
                            (String, b"'a''b'"),
                            (Space, b" "),
                            (Id, b"\"z\"\"\""),
                            (Space, b" "),
                            (Id, b"`b``c`"),
                            (Space, b" "),
                            (Id, b"[a]"),
                            (Illegal, b"]"),
                        ],
                    );
        for input in [&b"\"unterminated"[..], b"[x", b"'x''"] {
            tokens(input, &[(Illegal, input)]);
        }
        assert!(sqlite3_is_id_char(b'$') && sqlite3_is_id_char(0xff));
        assert!(sqlite3_is_id_char(b'2') && !sqlite3_is_id_char(b'#'));
    }

    #[test]
    fn lexer_distinguishes_malformed_numbers_blobs_and_parameters() {
        for (input, expected) in [
            (&b".42e-10,"[..], (Float, 7)),
            (b".e", (Dot, 1)),
            (b"10e+2_", (QNumber, 6)),
            (b"0XA_F,", (QNumber, 5)),
            (b"0x1.2", (Integer, 3)),
            (b"0x_1", (Illegal, 4)),
            (b"1e+_2", (Illegal, 2)),
            (b"2.\xff+", (Illegal, 3)),
            (b"x''*", (Blob, 3)),
            (b"X'aB00'!", (Blob, 7)),
            (b"x'abc'x", (Illegal, 6)),
            (b"x'0g'x", (Illegal, 5)),
            (b"x'0\0'", (Illegal, 3)),
            (b"?02x", (Variable, 3)),
            (b"$::foo(bar)tail", (Variable, 11)),
            (b"@x(v t)", (Illegal, 4)),
            (b"#1", (Variable, 2)),
            (b"$::", (Illegal, 3)),
            (b"@", (Illegal, 1)),
        ] {
            assert_eq!(sqlite3_get_token(input), expected, "{input:?}");
        }
    }

    #[derive(Default)]
    struct Recorder<'sql> {
        tokens: Vec<(TokenKind, Token<'sql>)>,
        finishes: usize,
        memory: Option<ConnectionMemory>,
        reject_registers: bool,
        diagnostic: Option<ReductionDiagnostic<'sql>>,
        oom_on_first_plus: bool,
        oom_on_result_column: bool,
    }

    impl<'sql> GrammarActions<'sql> for Recorder<'sql> {
        type Value = ();

        fn reduce(
            &mut self,
            reduction: Reduction<'sql>,
            rhs: &mut [StackEntry<'sql, ()>],
        ) -> Result<Minor<'sql, ()>, ParseError> {
            for entry in rhs.iter() {
                if let (Some(kind), Minor::Token(token)) =
                    (entry.symbol().terminal(), entry.minor())
                {
                    self.tokens.push((kind, *token));
                }
            }
            self.finishes += usize::from(reduction.rule == Rule::FINISH_STATEMENT);
            match reduction.rule.number() {
                186 if self.reject_registers => {
                    if let Minor::Token(token) = *rhs[0].minor() {
                        if matches!(token.bytes, [b'#', b'0'..=b'9', ..]) {
                            self.diagnostic = Some(ReductionDiagnostic::Syntax(token));
                        }
                    }
                }
                185 if self.oom_on_first_plus && reduction.lookahead.kind == Some(Plus) => {
                    self.oom_on_first_plus = false;
                    assert!(self.memory.as_ref().unwrap().oom_fault());
                    return Ok(Minor::Nonterminal(()));
                }
                102 if self.oom_on_result_column && reduction.lookahead.kind == Some(Semi) => {
                    assert!(self.memory.as_ref().unwrap().oom_fault());
                }
                _ => {}
            }
            Ok(Minor::Empty)
        }

        fn take_reduction_diagnostic(&mut self) -> Option<ReductionDiagnostic<'sql>> {
            self.diagnostic.take()
        }

        fn connection_memory(&self) -> Option<&ConnectionMemory> {
            self.memory.as_ref()
        }
    }

    fn quiet() -> ParseOptions<'static> {
        ParseOptions {
            prep_flags: SQLITE_PREPARE_DONT_LOG,
            ..ParseOptions::default()
        }
    }

    #[test]
    fn driver_disambiguates_window_tokens_after_trivia_and_preserves_provenance() {
        let mut actions = Recorder::default();
        assert_eq!(analyze_window_keyword(b" /*a*/ AFTER --b\n AS"), Window);
        assert_eq!(analyze_window_keyword(b" filter AS"), Id);
        assert_eq!(analyze_window_keyword(b" 'w' AS"), Window);
        assert_eq!(analyze_over_keyword(b" FULL", Some(Rp)), Over);
        assert_eq!(analyze_over_keyword(b" w", Some(Id)), Id);
        assert_eq!(analyze_filter_keyword(b" w", Some(Rp)), Id);
        let sql = b"SELECT sum(x) FILTER /* comment */ (WHERE x) OVER [w] WINDOW [w] AS ()";
        let parsed = sqlite3_run_parser(sql, quiet(), &mut actions);
        assert_eq!(parsed.result.unwrap(), StatementStatus::Statement);
        for (kind, text) in [
            (Filter, &b"FILTER"[..]),
            (Over, b"OVER"),
            (Window, b"WINDOW"),
        ] {
            let (_, token) = actions.tokens.iter().find(|(k, _)| *k == kind).unwrap();
            assert_eq!(token.bytes, text);
            assert_eq!(&sql[token.offset..token.offset + text.len()], text);
        }

        let mut actions = Recorder::default();
        let aliases = b"SELECT over, filter, window, 1_000";
        let parsed = sqlite3_run_parser(aliases, quiet(), &mut actions);
        assert_eq!(parsed.result.unwrap(), StatementStatus::Statement);
        assert!(actions
            .tokens
            .iter()
            .any(|&(kind, token)| kind == QNumber && token.bytes == b"1_000"));
        for alias in [&b"over"[..], b"filter", b"window"] {
            assert!(actions
                .tokens
                .iter()
                .any(|&(kind, token)| kind == Id && token.bytes == alias));
        }
    }

    #[test]
    fn driver_stops_after_a_trigger_or_implicit_semicolon_without_consuming_the_tail() {
        let sql = b"; CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1; SELECT 2; END; /* tail */ SELECT 3;";
        let mut actions = Recorder::default();
        let parsed = sqlite3_run_parser(sql, quiet(), &mut actions);
        assert_eq!(parsed.result.unwrap(), StatementStatus::Statement);
        assert_eq!(parsed.tail, b" /* tail */ SELECT 3;");
        assert_eq!(parsed.consumed, 0..sql.len() - parsed.tail.len());
        assert_eq!(actions.finishes, 1);
        assert_eq!(parsed.last_token.unwrap().bytes, b";");

        let parsed = sqlite3_run_parser(b"SELECT 1\0more", quiet(), &mut Recorder::default());
        assert_eq!(parsed.result.unwrap(), StatementStatus::Statement);
        assert_eq!(parsed.tail, b"\0more");
        assert_eq!(
            parsed.last_token.unwrap(),
            Token {
                bytes: b"",
                offset: 8
            }
        );

        let parsed = sqlite3_run_parser(b" ; --only trivia\n", quiet(), &mut Recorder::default());
        assert_eq!(parsed.result.unwrap(), StatementStatus::Empty);
        assert!(parsed.tail.is_empty());

        let parsed = sqlite3_run_parser(
            sql,
            ParseOptions {
                nested: true,
                ..quiet()
            },
            &mut actions,
        );
        assert_eq!(parsed.result.unwrap(), StatementStatus::Statement);
        assert!(parsed.tail.is_empty());
        assert_eq!(actions.finishes, 3);
    }

    #[test]
    fn driver_reports_exact_lexer_and_grammar_error_spans_and_distinct_tails() {
        for (sql, expected, span, tail) in [
            (
                &b"select '\xff\0rest"[..],
                &b"unrecognized token: \"'\xff\""[..],
                Some(7..9),
                &b"'\xff\0rest"[..],
            ),
            (
                b"select FrOm x",
                b"near \"FrOm\": syntax error",
                Some(7..11),
                b" x",
            ),
            (b"select \0rest", b"incomplete input", None, b"\0rest"),
        ] {
            let parsed = sqlite3_run_parser(sql, quiet(), &mut Recorder::default());
            let error = parsed.result.unwrap_err();
            assert_eq!(error.error.code, ResultCode::ERROR);
            assert_eq!(error.error.message_bytes(), expected);
            assert_eq!(error.span, span);
            assert_eq!(parsed.tail, tail);
        }
    }

    #[test]
    fn reduction_diagnostic_allows_the_current_token_to_finish() {
        for (sql, message, span) in [
            (
                &b"SELECT #1; tail"[..],
                &b"near \"#1\": syntax error"[..],
                7..9,
            ),
            (b"SELECT #1 ) tail", b"near \")\": syntax error", 10..11),
        ] {
            let mut actions = Recorder {
                reject_registers: true,
                ..Recorder::default()
            };
            let parsed = sqlite3_run_parser(sql, quiet(), &mut actions);
            let error = parsed.result.unwrap_err();
            assert_eq!(error.error.code, ResultCode::ERROR);
            assert_eq!(error.error.message_bytes(), message);
            assert_eq!(error.span, Some(span));
            assert_eq!(parsed.first_error_span, Some(7..9));
            assert_eq!(parsed.tail, b" tail");
            assert_eq!(actions.finishes, 1);
        }
    }

    #[test]
    fn driver_stops_at_the_token_that_latches_oom_during_a_reduction() {
        let db = DbMemory::new(Heap::new(true), Default::default());
        let mut actions = Recorder {
            memory: Some(db.memory()),
            oom_on_first_plus: true,
            ..Recorder::default()
        };
        let parsed = sqlite3_run_parser(b"SELECT 1 + 2 + 3;", quiet(), &mut actions);
        let error = parsed.result.unwrap_err();
        assert_eq!(error.error.code, ResultCode::NOMEM);
        assert!(db.malloc_failed());
        assert_eq!(parsed.consumed, 0..10);
        assert_eq!(parsed.tail, b" 2 + 3;");
        assert_eq!(
            parsed.last_token,
            Some(Token {
                bytes: b"+",
                offset: 9
            })
        );
        assert_eq!(actions.finishes, 0);
        assert_eq!(
            actions
                .tokens
                .iter()
                .filter(|(kind, _)| *kind == Integer)
                .map(|(_, token)| token.bytes)
                .collect::<Vec<_>>(),
            [b"1"],
        );
    }

    #[test]
    fn grammar_diagnostics_respect_the_length_limit_without_connection_memory() {
        let token = format!("'{}'", "x".repeat(80));
        let sql = format!("; {token} tail");
        let message = format!("near \"{token}\": syntax error");
        let db = DbMemory::new(Heap::new(true), Default::default());
        let mut connected = Recorder {
            memory: Some(db.memory()),
            ..Recorder::default()
        };
        for (error_length_limit, expected) in [
            (message.len() as u32, "SQL logic error"),
            (message.len() as u32 + 1, message.as_str()),
        ] {
            let options = ParseOptions {
                error_length_limit,
                ..quiet()
            };
            for actions in [&mut Recorder::default(), &mut connected] {
                let parsed = sqlite3_run_parser(sql.as_bytes(), options, actions);
                let error = parsed.result.unwrap_err();
                assert_eq!(error.error.code, ResultCode::ERROR);
                assert_eq!(error.error.message_bytes(), expected.as_bytes());
                assert_eq!(error.span, Some(2..84));
                assert_eq!(parsed.tail, b" tail");
            }
        }
    }

    #[test]
    fn driver_orders_limits_interrupt_and_comments_like_sqlite() {
        let sql = b"select 1 /* comment */;";
        let disabled = ParseOptions {
            comments_enabled: false,
            ..quiet()
        };
        let parsed = sqlite3_run_parser(sql, disabled, &mut Recorder::default());
        assert_eq!(parsed.result.unwrap_err().span, Some(9..22));
        assert_eq!(parsed.tail, b"/* comment */;");
        let schema = ParseOptions {
            schema_reparse: true,
            ..disabled
        };
        assert_eq!(
            sqlite3_run_parser(sql, schema, &mut Recorder::default())
                .result
                .unwrap(),
            StatementStatus::Statement
        );

        let interrupt = InterruptFlag::default();
        interrupt.store(true);
        let active = ParseOptions {
            active_vms: true,
            interrupt: Some(&interrupt),
            ..quiet()
        };
        let parsed = sqlite3_run_parser(sql, active, &mut Recorder::default());
        assert_eq!(parsed.result.unwrap_err().error.code, ResultCode::INTERRUPT);
        assert_eq!(parsed.tail, &sql[6..]);
        let limited = ParseOptions {
            sql_length_limit: 6,
            ..active
        };
        let parsed = sqlite3_run_parser(sql, limited, &mut Recorder::default());
        assert_eq!(parsed.result.unwrap_err().error.code, ResultCode::TOOBIG);
        assert_eq!(parsed.tail, &sql[6..]);
        let inactive = ParseOptions {
            active_vms: false,
            sql_length_limit: sql.len(),
            ..active
        };
        assert!(sqlite3_run_parser(sql, inactive, &mut Recorder::default())
            .result
            .is_ok());
        assert!(!interrupt.load());
    }

    #[test]
    fn connection_formatter_keeps_error_bytes_and_reports_sticky_oom() {
        let mut oversized = [b'x'; 110];
        oversized[..8].copy_from_slice(b"select '");
        let heap = Heap::new(true);
        let db = DbMemory::new(heap.clone(), Default::default());
        let mut actions = Recorder {
            memory: Some(db.memory()),
            ..Recorder::default()
        };
        let sql = b"select '\xff";
        let error = sqlite3_run_parser(sql, quiet(), &mut actions)
            .result
            .unwrap_err();
        assert_eq!(
            error.error.message_bytes(),
            b"unrecognized token: \"'\xff\""
        );
        assert_eq!(error.span, Some(7..9));

        let error = sqlite3_run_parser(
            &oversized,
            ParseOptions {
                error_length_limit: 70,
                ..quiet()
            },
            &mut actions,
        )
        .result
        .unwrap_err();
        assert_eq!(error.error.code, ResultCode::ERROR);
        assert_eq!(error.error.message_bytes(), b"SQL logic error");
        assert!(!db.malloc_failed());

        heap.hard_heap_limit(1);
        let parsed = sqlite3_run_parser(b"select from", quiet(), &mut actions);
        let error = parsed.result.unwrap_err();
        assert_eq!(error.error.code, ResultCode::NOMEM);
        assert_eq!(error.span, Some(7..11));
        assert!(db.malloc_failed());
    }

    #[test]
    fn driver_logs_bounded_diagnostics_and_omits_text_when_oom_latches() {
        let owner = std::thread::current().id();
        let messages = Arc::new(Mutex::new(Vec::new()));
        let sink: LogSink = Arc::new({
            let messages = messages.clone();
            move |code, message| {
                if std::thread::current().id() == owner {
                    messages.lock().unwrap().push((code, message.to_vec()));
                }
            }
        });
        let old_log = SQLITE3_CONFIG.write().unwrap().log.replace(sink);
        let run = |sql, prep_flags, heap_limit| {
            let heap = Heap::new(true);
            heap.hard_heap_limit(heap_limit);
            let db = DbMemory::new(heap, Arc::default());
            let options = ParseOptions {
                prep_flags,
                ..ParseOptions::default()
            };
            let mut actions = Recorder {
                memory: Some(db.memory()),
                ..Recorder::default()
            };
            let parsed = sqlite3_run_parser(sql, options, &mut actions);
            let log = std::mem::take(&mut *messages.lock().unwrap());
            (parsed.result, db.malloc_failed(), log)
        };
        let (normal, _, normal_log) = run(b"select from", 0, 0);
        let (oom, latched, oom_log) = run(b"select from", 0, 1);
        let (quiet_oom, quiet_latched, quiet_log) = run(b"select from", SQLITE_PREPARE_DONT_LOG, 1);
        let (lex_oom, lex_latched, lex_log) = run(b"select '\xff", 0, 1);
        let sql = format!("SELECT #{};", "1".repeat(90));
        let db = DbMemory::new(Heap::new(true), Default::default());
        let mut reduction_errors = Vec::new();
        for memory in [None, Some(db.memory())] {
            let mut actions = Recorder {
                memory,
                reject_registers: true,
                ..Recorder::default()
            };
            let parsed = sqlite3_run_parser(
                sql.as_bytes(),
                ParseOptions {
                    error_length_limit: 70,
                    ..ParseOptions::default()
                },
                &mut actions,
            );
            let log = std::mem::take(&mut *messages.lock().unwrap());
            reduction_errors.push((parsed, log));
        }
        let oom_db = DbMemory::new(Heap::new(true), Default::default());
        let mut actions = Recorder {
            memory: Some(oom_db.memory()),
            reject_registers: true,
            oom_on_result_column: true,
            ..Recorder::default()
        };
        let superseded =
            sqlite3_run_parser(b"SELECT #1; tail", ParseOptions::default(), &mut actions);
        let superseded_log = std::mem::take(&mut *messages.lock().unwrap());
        SQLITE3_CONFIG.write().unwrap().log = old_log;

        assert_eq!(normal.unwrap_err().error.code, ResultCode::ERROR);
        assert_eq!(
            normal_log,
            [(
                ResultCode::ERROR,
                b"near \"from\": syntax error in \"select from\"".to_vec()
            )],
        );
        for (result, latched, span) in [
            (oom, latched, 7..11),
            (quiet_oom, quiet_latched, 7..11),
            (lex_oom, lex_latched, 7..9),
        ] {
            let error = result.unwrap_err();
            assert!(latched);
            assert_eq!(error.error.code, ResultCode::NOMEM);
            assert_eq!(error.error.message_bytes(), b"out of memory");
            assert_eq!(error.span, Some(span));
        }
        assert_eq!(
            oom_log,
            [(ResultCode::NOMEM, b" in \"select from\"".to_vec())]
        );
        assert!(quiet_log.is_empty());
        assert_eq!(
            lex_log,
            [(ResultCode::NOMEM, b" in \"select '\xff\"".to_vec())]
        );
        for (parsed, log) in reduction_errors {
            let error = parsed.result.unwrap_err();
            assert_eq!(error.error.code, ResultCode::ERROR);
            assert_eq!(error.error.message_bytes(), b"SQL logic error");
            assert_eq!(error.span, Some(7..sql.len() - 1));
            assert_eq!(parsed.first_error_span, error.span);
            assert!(parsed.tail.is_empty());
            assert_eq!(
                log,
                [(
                    ResultCode::ERROR,
                    format!("SQL logic error in \"{sql}\"").into_bytes()
                )],
            );
        }
        let error = superseded.result.unwrap_err();
        assert!(oom_db.malloc_failed());
        assert_eq!(error.error.code, ResultCode::NOMEM);
        assert_eq!(error.error.message_bytes(), b"out of memory");
        assert_eq!(error.span, None);
        assert_eq!(superseded.first_error_span, Some(7..9));
        assert_eq!(superseded.consumed, 0..10);
        assert_eq!(superseded.tail, b" tail");
        assert_eq!(
            superseded_log,
            [(ResultCode::NOMEM, b" in \"SELECT #1; tail\"".to_vec())]
        );
    }
}
