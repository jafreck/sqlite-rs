//! The FTS3/4 unicode61 tokenizer, including SQLite's permissive UTF-8 rules.

use crate::fts3_tokenizer::{
    c_string, Token, Tokenizer, TokenizerCursor, TokenizerInput, TokenizerInstance,
    TokenizerModule, TokenizerModuleRef,
};
use crate::fts3_unicode2::{fts_unicode_fold, fts_unicode_is_alnum, fts_unicode_is_diacritic};
use core::sqliteint::{DbError, DbResult, ResultCode};
use std::sync::{Arc, OnceLock};

const UTF8_TRANS1: [u8; 64] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5,
    6, 7, 0, 1, 2, 3, 0, 1, 0, 0,
];

fn read_utf8(input: &[u8], offset: &mut usize) -> i32 {
    let lead = input[*offset];
    *offset += 1;
    if lead < 0xc0 {
        return i32::from(lead);
    }
    let mut c = u32::from(UTF8_TRANS1[usize::from(lead - 0xc0)]);
    while let Some(&next) = input.get(*offset).filter(|&&byte| byte & 0xc0 == 0x80) {
        c = (c << 6) | u32::from(next & 0x3f);
        *offset += 1;
    }
    if c < 0x80 || c & 0xffff_f800 == 0xd800 || c & 0xffff_fffe == 0xfffe {
        0xfffd
    } else {
        c as i32
    }
}

fn write_utf8(output: &mut Vec<u8>, c: i32) -> DbResult<()> {
    let continuation = |shift| 0x80 | ((c >> shift) as u8 & 0x3f);
    let (bytes, len) = if c < 0x80 {
        ([c as u8, 0, 0, 0], 1)
    } else if c < 0x800 {
        ([0xc0 | ((c >> 6) as u8 & 0x1f), continuation(0), 0, 0], 2)
    } else if c < 0x10000 {
        (
            [
                0xe0 | ((c >> 12) as u8 & 0x0f),
                continuation(6),
                continuation(0),
                0,
            ],
            3,
        )
    } else {
        (
            [
                0xf0 | ((c >> 18) as u8 & 7),
                continuation(12),
                continuation(6),
                continuation(0),
            ],
            4,
        )
    };
    output.try_reserve(len)?;
    output.extend_from_slice(&bytes[..len]);
    Ok(())
}

struct UnicodeTokenizerModule;

pub fn fts3_unicode_tokenizer() -> TokenizerModuleRef {
    static MODULE: OnceLock<TokenizerModuleRef> = OnceLock::new();
    Arc::clone(MODULE.get_or_init(|| Arc::new(UnicodeTokenizerModule)))
}

struct UnicodeOptions {
    remove_diacritics: i32,
    exceptions: Vec<i32>,
}

impl UnicodeOptions {
    fn add_exceptions(&mut self, input: &[u8], alnum: bool) -> DbResult<()> {
        let mut offset = 0;
        while offset < input.len() {
            let c = read_utf8(input, &mut offset);
            if fts_unicode_is_alnum(c) != alnum && !fts_unicode_is_diacritic(c) {
                self.exceptions.try_reserve(1)?;
                self.exceptions.push(c);
            }
        }
        Ok(())
    }

    fn is_alnum(&self, c: i32) -> bool {
        fts_unicode_is_alnum(c) ^ self.exceptions.binary_search(&c).is_ok()
    }
}

struct UnicodeTokenizer(Arc<UnicodeOptions>);

impl TokenizerModule for UnicodeTokenizerModule {
    fn create(&self, arguments: &[&[u8]]) -> DbResult<TokenizerInstance> {
        let mut options = UnicodeOptions {
            remove_diacritics: 1,
            exceptions: Vec::new(),
        };
        for arg in arguments {
            match c_string(arg) {
                b"remove_diacritics=0" => options.remove_diacritics = 0,
                b"remove_diacritics=1" => options.remove_diacritics = 1,
                b"remove_diacritics=2" => options.remove_diacritics = 2,
                arg if arg.starts_with(b"tokenchars=") => {
                    options.add_exceptions(&arg[11..], true)?;
                }
                arg if arg.starts_with(b"separators=") => {
                    options.add_exceptions(&arg[11..], false)?;
                }
                _ => return Err(DbError::new(ResultCode::ERROR, "invalid unicode61 option")),
            }
        }
        options.exceptions.sort_unstable();
        Ok(Box::new(UnicodeTokenizer(Arc::new(options))))
    }
}

impl Tokenizer for UnicodeTokenizer {
    fn open(&self, input: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
        Ok(Box::new(UnicodeCursor {
            input,
            options: Arc::clone(&self.0),
            offset: 0,
            position: 0,
            token: Vec::new(),
        }))
    }
}

struct UnicodeCursor {
    input: TokenizerInput,
    options: Arc<UnicodeOptions>,
    offset: usize,
    position: i32,
    token: Vec<u8>,
}

impl TokenizerCursor for UnicodeCursor {
    fn next(&mut self) -> DbResult<Option<Token<'_>>> {
        let input = self.input.bytes().unwrap_or_default();
        let mut offset = self.offset;
        let (start, mut c) = loop {
            if offset == input.len() {
                self.offset = offset;
                return Ok(None);
            }
            let start = offset;
            let c = read_utf8(input, &mut offset);
            if self.options.is_alnum(c) {
                break (start, c);
            }
        };
        self.token.clear();
        let end = loop {
            let folded = fts_unicode_fold(c, self.options.remove_diacritics);
            if folded != 0 {
                write_utf8(&mut self.token, folded)?;
            }
            let end = offset;
            if offset == input.len() {
                break end;
            }
            c = read_utf8(input, &mut offset);
            if !self.options.is_alnum(c) && !fts_unicode_is_diacritic(c) {
                break end;
            }
        };
        self.offset = offset;
        let position = self.position;
        self.position += 1;
        Ok(Some(Token {
            text: &self.token,
            start: start as i32,
            end: end as i32,
            position,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_utf8_preserves_sqlite_token_bytes_and_offsets() {
        let tokenizer = fts3_unicode_tokenizer().create(&[]).unwrap();
        for (input, expected) in [
            (
                b"A\xb5B C".as_slice(),
                [(b"a\xce\xbcb".as_slice(), 0, 3), (b"c".as_slice(), 4, 5)],
            ),
            (
                b"A\xc0\xafB",
                [(b"a".as_slice(), 0, 1), (b"b".as_slice(), 3, 4)],
            ),
        ] {
            let mut cursor = tokenizer
                .open(TokenizerInput::from_bytes(Some(input)).unwrap())
                .unwrap();
            for (position, (text, start, end)) in expected.into_iter().enumerate() {
                assert_eq!(
                    cursor.next().unwrap(),
                    Some(Token {
                        text,
                        start,
                        end,
                        position: position as i32
                    })
                );
            }
            assert_eq!(cursor.next().unwrap(), None);
        }
    }

    #[test]
    fn options_combine_with_folding_and_byte_offsets() {
        let tokenizer = fts3_unicode_tokenizer()
            .create(&[b"tokenchars=-", b"separators=X", b"remove_diacritics=2"])
            .unwrap();
        let mut cursor = tokenizer
            .open(TokenizerInput::from_bytes(Some(b"\xcc\x81\xc3\x89-\xe1\xbb\x99Xz\0")).unwrap())
            .unwrap();
        assert_eq!(
            cursor.next().unwrap(),
            Some(Token {
                text: b"e-o",
                start: 2,
                end: 8,
                position: 0
            })
        );
        assert_eq!(cursor.next().unwrap().unwrap().text, b"z");
        assert_eq!(cursor.next().unwrap(), None);
        assert!(fts3_unicode_tokenizer()
            .create(&[b"remove_diacritics=3"])
            .is_err());
    }
}
