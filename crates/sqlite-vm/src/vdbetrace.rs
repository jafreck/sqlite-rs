//! Byte-preserving expansion of bound parameters for statement tracing.

use crate::vdbe::{SqlExpander, VmState};
use core::global::{is_digit, is_space, is_xdigit, json_id_continue as is_id_char};
use core::printf::{
    sqlite3_str_accum_finish, sqlite3_str_append, sqlite3_str_appendall, sqlite3_str_appendf,
    PrintfArg, PrintfContext,
};
use core::sqliteint::{DbError, DbResult, Encoding, ResultCode, StrAccum, SQLITE_DIGIT_SEPARATOR};
use core::utf::utf16_to_utf8;
use core::util::{get_int32, vlist_name_to_num, VList};
use core::vdbemem::{Mem, ValueRef};

/// Per-invocation inputs; execution depth belongs to the connection.
pub struct TraceExpander<'a> {
    pub names: &'a VList,
    pub execution_depth: usize,
    pub length_limit: u32,
    pub trace_size_limit: Option<usize>,
}

impl SqlExpander for TraceExpander<'_> {
    fn expand_sql(&self, statement: &VmState, sql: &[u8]) -> DbResult<Vec<u8>> {
        expand_sql(sql, statement.bindings(), self)
    }
}

impl VmState {
    pub fn expand_trace_sql(
        &self,
        sql: &[u8],
        execution_depth: usize,
        length_limit: u32,
    ) -> DbResult<Vec<u8>> {
        let options = TraceExpander {
            names: self.variable_names(),
            execution_depth,
            length_limit,
            trace_size_limit: None,
        };
        options.expand_sql(self, sql)
    }
}

fn find_next_host_parameter(sql: &[u8]) -> (usize, usize) {
    // The input is NUL-free. Skip only the token boundaries that can hide
    // parameter markers; parsing and token classification belong to syntax.
    let mut offset = 0;
    loop {
        let rest = &sql[offset..];
        let width = match rest {
            [] => return (offset, 0),
            [b'?', tail @ ..] => return (offset, 1 + prefix_len(tail, is_digit)),
            [b'$' | b'@' | b':' | b'#', ..] => {
                let (width, is_parameter) = named_parameter(rest);
                if is_parameter {
                    return (offset, width);
                }
                width
            }
            [b'-', b'-', tail @ ..] => 2 + prefix_len(tail, |byte| byte != b'\n'),
            [b'/', b'*', tail @ ..] => {
                2 + tail
                    .windows(2)
                    .position(|pair| pair == b"*/")
                    .map_or(tail.len(), |i| i + 2)
            }
            [b'[', tail @ ..] => 1 + through_delimiter(tail, b']'),
            [b'x' | b'X', b'\'', tail @ ..] => 2 + through_delimiter(tail, b'\''),
            [quote @ (b'\'' | b'"' | b'`'), tail @ ..] => 1 + quoted_width(tail, *quote),
            [0xef, 0xbb, 0xbf, ..] => 3,
            [b'0'..=b'9', ..] | [b'.', b'0'..=b'9', ..] => number_width(rest),
            [byte, tail @ ..] if is_id_char(*byte) => 1 + prefix_len(tail, is_id_char),
            _ => 1,
        };
        offset += width;
    }
}

fn prefix_len(bytes: &[u8], matches: impl Fn(u8) -> bool) -> usize {
    bytes.iter().take_while(|&&byte| matches(byte)).count()
}

fn through_delimiter(bytes: &[u8], delim: u8) -> usize {
    bytes
        .iter()
        .position(|&byte| byte == delim)
        .map_or(bytes.len(), |i| i + 1)
}

fn quoted_width(bytes: &[u8], quote: u8) -> usize {
    let mut end = 0;
    while end < bytes.len() {
        let byte = bytes[end];
        end += 1;
        if byte == quote {
            if bytes.get(end) != Some(&quote) {
                break;
            }
            end += 1;
        }
    }
    end
}

fn named_parameter(sql: &[u8]) -> (usize, bool) {
    let mut end = 1;
    let mut has_name = false;
    loop {
        match &sql[end..] {
            [byte, ..] if is_id_char(*byte) => {
                has_name = true;
                end += 1;
            }
            [b':', b':', ..] => end += 2,
            [b'(', tail @ ..] if has_name => {
                let suffix = prefix_len(tail, |byte| byte != b')' && !is_space(byte));
                let closed = tail.get(suffix) == Some(&b')');
                return (end + 1 + suffix + usize::from(closed), closed);
            }
            _ => return (end, has_name),
        }
    }
}

fn number_width(sql: &[u8]) -> usize {
    let digit = |byte| is_digit(byte) || byte == SQLITE_DIGIT_SEPARATOR;
    let end = match sql {
        [b'0', b'x' | b'X', first, tail @ ..] if is_xdigit(*first) => {
            3 + prefix_len(tail, |byte| {
                is_xdigit(byte) || byte == SQLITE_DIGIT_SEPARATOR
            })
        }
        _ => {
            let mut end = prefix_len(sql, digit);
            if let [b'.', tail @ ..] = &sql[end..] {
                end += 1 + prefix_len(tail, digit);
            }
            if let [b'e' | b'E', tail @ ..] = &sql[end..] {
                let sign = usize::from(matches!(tail.first(), Some(b'+' | b'-')));
                if tail.get(sign).copied().is_some_and(is_digit) {
                    end += 1 + sign + prefix_len(&tail[sign..], digit);
                }
            }
            end
        }
    };
    end + prefix_len(&sql[end..], is_id_char)
}

pub fn expand_sql(
    sql: &[u8],
    bindings: &[Mem<'_>],
    options: &TraceExpander<'_>,
) -> DbResult<Vec<u8>> {
    let before_nul = || sql.split(|&byte| byte == 0).next().unwrap_or_default();
    let mut out = StrAccum::new(options.length_limit, 0);
    if options.execution_depth > 1 {
        for line in before_nul().split_inclusive(|&byte| byte == b'\n') {
            sqlite3_str_append(&mut out, b"-- ")?;
            sqlite3_str_append(&mut out, line)?;
        }
    } else if bindings.is_empty() {
        sqlite3_str_appendall(&mut out, Some(sql))?;
    } else {
        let mut sql = before_nul();
        let mut next_index = 1;
        while !sql.is_empty() {
            let (prefix, token) = find_next_host_parameter(sql);
            sqlite3_str_append(&mut out, &sql[..prefix])?;
            if token == 0 {
                break;
            }
            let parameter = &sql[prefix..prefix + token];
            let index = match parameter {
                b"?" => Some(next_index),
                [b'?', digits @ ..] => get_int32(digits).and_then(|n| usize::try_from(n).ok()),
                name => {
                    vlist_name_to_num(options.names, name).and_then(|n| usize::try_from(n).ok())
                }
            };
            let index = index.ok_or_else(bad_parameter)?;
            let value = index
                .checked_sub(1)
                .and_then(|slot| bindings.get(slot))
                .ok_or_else(bad_parameter)?;
            append_literal(&mut out, value, options)?;
            next_index = next_index.max(index + 1);
            sql = &sql[prefix + token..];
        }
    }
    let Some(text) = sqlite3_str_accum_finish(out)? else {
        return Ok(Vec::new());
    };
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(text.len())?;
    bytes.extend_from_slice(&text);
    Ok(bytes)
}

fn bad_parameter() -> DbError {
    DbError::new(ResultCode::RANGE, "trace parameter has no binding slot")
}

fn append_literal(
    out: &mut StrAccum,
    value: &Mem<'_>,
    options: &TraceExpander<'_>,
) -> DbResult<()> {
    use PrintfArg::{Integer, Real, Text, Unsigned};
    let size_limit = options.trace_size_limit;
    let mut printf = PrintfContext::default();
    match value.value_ref()? {
        ValueRef::Null | ValueRef::NoChange => sqlite3_str_append(out, b"NULL"),
        ValueRef::Integer(n) | ValueRef::IntReal(n) => {
            sqlite3_str_appendf(out, b"%lld", &[Integer(n)], &mut printf)
        }
        ValueRef::Real(n) => sqlite3_str_appendf(out, b"%!.15g", &[Real(n)], &mut printf),
        ValueRef::Text(bytes, enc) => {
            let utf8;
            let bytes = if enc == Encoding::Utf8 {
                bytes
            } else if bytes.len() > options.length_limit as usize {
                b""
            } else {
                utf8 = utf16_to_utf8(bytes, enc)?;
                &utf8[..utf8.len() - 1]
            };
            let mut shown = size_limit.unwrap_or(bytes.len()).min(bytes.len());
            while bytes.get(shown).is_some_and(|byte| byte & 0xc0 == 0x80) {
                shown += 1;
            }
            sqlite3_str_appendf(
                out,
                b"'%.*q'",
                &[Integer(shown as i64), Text(Some(bytes))],
                &mut printf,
            )?;
            append_omitted(out, bytes.len() - shown, &mut printf)
        }
        ValueRef::Blob { zero_tail, .. } if value.callback_value().borrowed_blob().is_none() => {
            sqlite3_str_appendf(out, b"zeroblob(%llu)", &[Unsigned(zero_tail)], &mut printf)
        }
        ValueRef::Blob { prefix, .. } => {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            let shown = size_limit.unwrap_or(prefix.len()).min(prefix.len());
            sqlite3_str_append(out, b"x'")?;
            for &byte in &prefix[..shown] {
                sqlite3_str_append(out, &[HEX[(byte >> 4) as usize], HEX[(byte & 15) as usize]])?;
            }
            sqlite3_str_append(out, b"'")?;
            append_omitted(out, prefix.len() - shown, &mut printf)
        }
    }
}

fn append_omitted(
    out: &mut StrAccum,
    omitted: usize,
    printf: &mut PrintfContext<'_>,
) -> DbResult<()> {
    if omitted != 0 {
        sqlite3_str_appendf(
            out,
            b"/*+%llu bytes*/",
            &[PrintfArg::Unsigned(omitted as u64)],
            printf,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::malloc::DbMemory;
    use core::sqliteint::Value;
    use core::util::vlist_add;
    use core::vdbemem::ValueSettings;

    fn cell(value: Value) -> Mem<'static> {
        Mem::from_value(value, ValueSettings::default())
    }

    #[test]
    fn expansion_checks_utf16_bytes_against_the_current_limit() {
        let mut options = TraceExpander {
            names: &VList::default(),
            execution_depth: 1,
            length_limit: 64,
            trace_size_limit: None,
        };
        let bytes = b"abcdefghijklmnopqrst"
            .iter()
            .flat_map(|&byte| [byte, 0])
            .collect();
        let bindings = [cell(Value::Text {
            bytes,
            encoding: Encoding::Utf16Le,
        })];
        assert_eq!(
            expand_sql(b"SELECT ?", &bindings, &options).unwrap(),
            b"SELECT 'abcdefghijklmnopqrst'"
        );
        options.length_limit = 34;
        assert_eq!(
            expand_sql(b"SELECT ?", &bindings, &options).unwrap(),
            b"SELECT ''"
        );
    }
    #[test]
    fn expands_numbered_named_and_anonymous_parameters_without_touching_other_tokens() {
        let mut names = VList::default();
        let mut db = DbMemory::default();
        vlist_add(&mut db.allocator(), &mut names, b"$ns::p(a?)", 4).unwrap();
        let options = TraceExpander {
            names: &names,
            execution_depth: 1,
            length_limit: 200,
            trace_size_limit: None,
        };
        let bindings = [
            cell(Value::Null),
            cell(Value::IntReal(i64::MAX)),
            cell(Value::Blob(vec![0, 0xab])),
            cell(Value::Text {
                bytes: b"O'Reilly\0hidden".to_vec(),
                encoding: Encoding::Utf8,
            }),
            cell(Value::ZeroBlob(0)),
        ];
        let sql = b"SELECT '?', [@a], \"a\"\"?\", `?`, ?2, ?, $ns::p(a?), ?, ?1 /* ? */ -- ?\n";
        assert_eq!(
            expand_sql(sql, &bindings, &options).unwrap(),
            b"SELECT '?', [@a], \"a\"\"?\", `?`, 9223372036854775807, x'00ab', 'O''Reilly', zeroblob(0), NULL /* ? */ -- ?\n",
        );
    }

    #[test]
    fn finds_parameters_at_sqlite_token_boundaries() {
        for (prefix, token, tail) in [
            (
                &b"abc$hidden,\xff$hidden,1.$hidden,0xF_F."[..],
                &b"$visible"[..],
                &b")"[..],
            ),
            (b"/* ? */ -- :hidden\n\xef\xbb\xbf", b"?0012", b"+3"),
            (b"X'ff','a''?',[a@b],`a``?`,", b"#\xff::p(?@:#$)", b" + ?"),
            (b": @(, $p(?bad ", b":visible", b""),
            (b"-- ?\r@hidden", b"", b""),
            (b"/* @hidden", b"", b""),
        ] {
            let sql = [prefix, token, tail].concat();
            assert_eq!(
                find_next_host_parameter(&sql),
                (prefix.len(), token.len()),
                "{sql:?}"
            );
        }
    }

    #[test]
    fn reports_missing_bindings_without_scanning_past_nul() {
        let names = VList::default();
        let options = TraceExpander {
            names: &names,
            execution_depth: 1,
            length_limit: 200,
            trace_size_limit: None,
        };
        let bindings = [cell(Value::Integer(7))];
        for sql in [&b"SELECT ?0"[..], b"SELECT ?2", b"SELECT @missing"] {
            assert_eq!(
                expand_sql(sql, &bindings, &options).unwrap_err().code,
                ResultCode::RANGE
            );
        }
        assert_eq!(
            expand_sql(b"SELECT ?\0, ?2", &bindings, &options).unwrap(),
            b"SELECT 7",
        );
    }

    #[test]
    fn truncation_keeps_utf8_characters_and_nested_sql_is_commented_instead() {
        let names = VList::default();
        let mut options = TraceExpander {
            names: &names,
            execution_depth: 1,
            length_limit: 200,
            trace_size_limit: Some(1),
        };
        let bindings = [
            cell(Value::Text {
                bytes: vec![0xe9, 0, b'A', 0],
                encoding: Encoding::Utf16Le,
            }),
            cell(Value::Blob(vec![0xde, 0xad])),
            cell(Value::Real(1.0)),
        ];
        assert_eq!(
            expand_sql(b"SELECT ?,?,?", &bindings, &options).unwrap(),
            "SELECT 'é'/*+1 bytes*/,x'de'/*+1 bytes*/,1.0".as_bytes(),
        );
        options.execution_depth = 2;
        assert_eq!(
            expand_sql(b"SELECT ?\n\n-- before\n", &bindings, &options).unwrap(),
            b"-- SELECT ?\n-- \n-- -- before\n",
        );
        options.length_limit = 5;
        assert_eq!(
            expand_sql(b"SELECT ?", &bindings, &options)
                .unwrap_err()
                .code,
            ResultCode::TOOBIG,
        );
    }

    #[test]
    fn trace_distinguishes_empty_blobs_zero_tails_and_truncated_quoted_text() {
        let names = VList::default();
        let options = TraceExpander {
            names: &names,
            execution_depth: 1,
            length_limit: 100,
            trace_size_limit: Some(2),
        };
        let bindings = [
            cell(Value::Blob(Vec::new())),
            cell(Value::BlobWithZeros {
                prefix: vec![0x12],
                tail: 3,
            }),
            cell(Value::Text {
                bytes: b"'\xff\0rest".to_vec(),
                encoding: Encoding::Utf8,
            }),
        ];
        assert_eq!(
            expand_sql(b"SELECT ?,?,?", &bindings, &options).unwrap(),
            b"SELECT x'',zeroblob(3),'''\xff'/*+5 bytes*/",
        );
    }
}
