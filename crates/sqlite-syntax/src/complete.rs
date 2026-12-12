//! SQLite's statement completeness check, independent of the SQL grammar.

use crate::tokenize::sqlite3_is_id_char;
use core::sqliteint::{DbError, DbResult, ResultCode, SQLITE_UTF16NATIVE};
use core::sqlitelimit::SQLITE_MAX_LENGTH;
use core::utf::utf16_to_utf8;

#[derive(Clone, Copy)]
enum State {
    Nothing,
    Start,
    Normal,
    AfterExplain,
    AfterCreate,
    TriggerBody,
    TriggerSemi,
    TriggerEnd,
}

enum Token {
    Semi,
    Whitespace,
    Other,
    Explain,
    Create,
    Temp,
    Trigger,
    End,
}

impl Token {
    fn identifier(bytes: &[u8]) -> Self {
        match bytes[0].to_ascii_lowercase() {
            b'c' if bytes.eq_ignore_ascii_case(b"create") => Self::Create,
            b'e' if bytes.eq_ignore_ascii_case(b"end") => Self::End,
            b'e' if bytes.eq_ignore_ascii_case(b"explain") => Self::Explain,
            b't' if bytes.eq_ignore_ascii_case(b"trigger") => Self::Trigger,
            b't' if bytes.eq_ignore_ascii_case(b"temp")
                || bytes.eq_ignore_ascii_case(b"temporary") =>
            {
                Self::Temp
            }
            _ => Self::Other,
        }
    }
}

impl State {
    fn advance(self, token: Token) -> Self {
        use State::*;
        use Token::*;
        match (self, token) {
            (_, Whitespace) => self,
            (TriggerBody | TriggerSemi, Semi) => TriggerSemi,
            (TriggerSemi, End) => TriggerEnd,
            (_, Semi) => Start,
            (TriggerBody | TriggerSemi | TriggerEnd, _) => TriggerBody,
            (Nothing | Start, Explain) | (AfterExplain, Other) => AfterExplain,
            (Nothing | Start | AfterExplain, Create) | (AfterCreate, Temp) => AfterCreate,
            (AfterCreate, Trigger) => TriggerBody,
            _ => Normal,
        }
    }

    fn needed(self) -> i64 {
        match self {
            Self::Nothing | Self::Start => 0,
            Self::TriggerSemi => 2,
            Self::TriggerBody => 3,
            _ => 1,
        }
    }
}

/// Returns SQLite's packed completeness diagnostic for bytes up to the first NUL.
///
/// The low byte is the result code. The next byte describes what statement
/// terminator is needed (1: `;`, 2: `END;`, 3: `;END;`). The third byte is
/// the pending delimiter, and the high 32 bits hold the signed parenthesis balance.
pub fn sqlite3_incomplete(sql: Option<&[u8]>) -> i64 {
    let Some(sql) = sql else {
        return i64::from(ResultCode::MISUSE.0);
    };
    let mut sql = &sql[..sql.iter().position(|&byte| byte == 0).unwrap_or(sql.len())];
    let mut state = State::Nothing;
    let mut parens = 0_i32;

    let pending = loop {
        let Some((&first, rest)) = sql.split_first() else {
            break 0;
        };
        let (token, skip) = match first {
            b';' => (Token::Semi, 0),
            b' ' | b'\r' | b'\t' | b'\n' | b'\x0c' => (Token::Whitespace, 0),
            b'/' if rest.starts_with(b"*") => {
                let Some(end) = rest[1..].windows(2).position(|pair| pair == b"*/") else {
                    break b'/';
                };
                (Token::Whitespace, end + 3)
            }
            b'-' if rest.starts_with(b"-") => {
                let Some(end) = rest.iter().position(|&byte| byte == b'\n') else {
                    break b'-';
                };
                (Token::Whitespace, end + 1)
            }
            b'[' | b'`' | b'"' | b'\'' => {
                let delimiter = if first == b'[' { b']' } else { first };
                let Some(end) = rest.iter().position(|&byte| byte == delimiter) else {
                    break delimiter;
                };
                (Token::Other, end + 1)
            }
            b'(' => {
                parens = parens.wrapping_add(1);
                (Token::Other, 0)
            }
            b')' => {
                parens = parens.wrapping_sub(1);
                (Token::Other, 0)
            }
            byte if sqlite3_is_id_char(byte) => {
                let end = rest
                    .iter()
                    .position(|&byte| !sqlite3_is_id_char(byte))
                    .unwrap_or(rest.len());
                (Token::identifier(&sql[..=end]), end)
            }
            _ => (Token::Other, 0),
        };
        state = state.advance(token);
        sql = &rest[skip..];
    };

    let needed = state.needed();
    let code = match (state, pending) {
        (State::Nothing, 0) => ResultCode::EMPTY,
        (State::Start, 0) => ResultCode::OK,
        _ => ResultCode::ERROR,
    };
    if matches!(state, State::Start) {
        parens = 0;
    }
    (i64::from(parens) << 32) | (i64::from(pending) << 16) | (needed << 8) | i64::from(code.0)
}

/// Returns whether the byte SQL is complete, without checking its syntax.
pub fn sqlite3_complete(sql: Option<&[u8]>) -> bool {
    sqlite3_incomplete(sql) == 0
}

/// Checks native-endian UTF-16 SQL up to the first aligned NUL or the end of the
/// slice. The C API is responsible for library initialization before calling this.
pub fn sqlite3_complete16(sql: Option<&[u8]>) -> DbResult<bool> {
    let sql = sql.ok_or_else(|| DbError::new(ResultCode::NOMEM, "no UTF-16 SQL text"))?;
    let limit = SQLITE_MAX_LENGTH as usize;
    let len = sql
        .as_chunks::<2>()
        .0
        .iter()
        .take(limit / 2 + 1)
        .take_while(|&&word| word != [0, 0])
        .count()
        * 2;
    // An oversized input leaves the source's temporary value NULL, yielding NOMEM.
    if len > limit {
        return Err(DbError::new(ResultCode::NOMEM, "UTF-16 SQL text too large"));
    }
    let utf8 = utf16_to_utf8(&sql[..len], SQLITE_UTF16NATIVE).map_err(|mut error| {
        error.code = ResultCode::NOMEM;
        error
    })?;
    Ok(sqlite3_complete(Some(&utf8)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completeness_is_not_sql_validation() {
        let cases: &[(&[u8], bool)] = &[
            (b"", false),
            (b" \t\r\n\x0c /* ; */ -- ;\n", false),
            (b";;\t\r\n\x0c /* comment */ -- comment\n", true),
            (b"not SQL );", true),
            (b"SELECT ';', \"x;\", `a;b`, [;], 'a''b';", true),
            (b"SELECT ';', \"x;\", `a;b`, [;], 'a''b'", false),
            (b"SELECT 1 /* ; */ -- ;\n", false),
            (b"SELECT 1; -- no newline\r", false),
            (b"SELECT 1;\x0b", false),
            (b";\0ignored", true),
            (b"SELECT 1\0;", false),
        ];
        for &(sql, expected) in cases {
            assert_eq!(sqlite3_complete(Some(sql)), expected, "{sql:?}");
        }
        assert_eq!(sqlite3_incomplete(None), 21);
        assert_eq!(sqlite3_incomplete(Some(b" /**/ -- empty\n")), 16);
    }

    #[test]
    fn diagnostics_pack_pending_delimiters_and_signed_parentheses() {
        let cases: &[(&[u8], i64)] = &[
            (b"/*/", 0x002f_0001),
            (b"[", 0x005d_0001),
            (b"SELECT 'x", 0x0027_0101),
            (b"SELECT 'a''", 0x0027_0101),
            (b"SELECT \"(", 0x0022_0101),
            (b"SELECT `)", 0x0060_0101),
            (b"SELECT (--(\0\n)", 0x0000_0001_002d_0101),
            (b"SELECT (1; SELECT ))", -0x1_0000_0000 + 0x0101),
            (b"SELECT (;; /*", 0x002f_0001),
        ];
        for &(sql, expected) in cases {
            assert_eq!(sqlite3_incomplete(Some(sql)), expected, "{sql:?}");
        }
    }

    #[test]
    fn triggers_require_semicolon_end_semicolon_with_keyword_boundaries() {
        let cases: &[(&[u8], i64)] = &[
            (b"CREATE TRIGGER t BEGIN SELECT 1", 0x0301),
            (b"CREATE TRIGGER t BEGIN SELECT 1;", 0x0201),
            (b"CREATE TRIGGER t BEGIN SELECT CASE END;", 0x0201),
            (
                b"CREATE TRIGGER t BEGIN SELECT 1;; /* comment */ END",
                0x0101,
            ),
            (b"CREATE TRIGGER t BEGIN SELECT 1; END +", 0x0301),
            (b"CREATE TRIGGER t BEGIN SELECT 1; END$;", 0x0201),
            (b"CREATE TRIGGER t BEGIN SELECT 1; END\xff;", 0x0201),
            (b"CREATE TRIGGER t BEGIN SELECT 1; [END];", 0x0201),
            (b"EXPLAIN QUERY PLAN CrEaTe TeMpOrArY TrIgGeR t; eNd;", 0),
            (b"CREATE TEMP TRIGGER t;END; SELECT 1", 0x0101),
            (b"CREATE TEMP$ TRIGGER t;", 0),
            (b"CREATE TRIGGERED t;", 0),
            (b"; CREATE TRIGGER t;", 0x0201),
        ];
        for &(sql, expected) in cases {
            assert_eq!(sqlite3_incomplete(Some(sql)), expected, "{sql:?}");
        }
    }

    #[test]
    fn utf16_uses_bom_and_nul_before_scanning_sql() {
        let native: Vec<_> = "SELECT '\u{1f980}';\0unterminated '"
            .encode_utf16()
            .flat_map(u16::to_ne_bytes)
            .collect();
        assert!(sqlite3_complete16(Some(&native)).unwrap());

        let with_bom: Vec<_> = "\u{feff}CREATE TRIGGER t; END;\0"
            .encode_utf16()
            .flat_map(|word| word.swap_bytes().to_ne_bytes())
            .collect();
        assert!(sqlite3_complete16(Some(&with_bom)).unwrap());

        let missing_end: Vec<_> = "\u{feff}CREATE TRIGGER t;"
            .encode_utf16()
            .flat_map(u16::to_ne_bytes)
            .collect();
        assert!(!sqlite3_complete16(Some(&missing_end)).unwrap());

        // In this profile SQLite consumes the next word even for a malformed pair.
        let malformed: Vec<_> = [0xd800, u16::from(b';'), 0]
            .into_iter()
            .flat_map(u16::to_ne_bytes)
            .collect();
        assert!(!sqlite3_complete16(Some(&malformed)).unwrap());
        assert!(!sqlite3_complete16(Some(&[0, 0])).unwrap());
        assert_eq!(
            sqlite3_complete16(None).unwrap_err().code,
            ResultCode::NOMEM
        );
    }
}
