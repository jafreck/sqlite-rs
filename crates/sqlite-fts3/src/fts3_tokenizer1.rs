use crate::fts3_tokenizer::{
    c_string, ByteTokenizerCursor, Token, Tokenizer, TokenizerCursor, TokenizerInput,
    TokenizerInstance, TokenizerModule, TokenizerModuleRef,
};
use core::sqliteint::{DbError, DbResult, ResultCode};
use std::sync::{Arc, OnceLock};

#[derive(Clone, Copy, Debug)]
pub struct SimpleTokenizerModule;

pub const SIMPLE_TOKENIZER_MODULE: SimpleTokenizerModule = SimpleTokenizerModule;

pub fn fts3_simple_tokenizer_module() -> TokenizerModuleRef {
    static MODULE: OnceLock<TokenizerModuleRef> = OnceLock::new();
    Arc::clone(MODULE.get_or_init(|| Arc::new(SIMPLE_TOKENIZER_MODULE)))
}

struct SimpleTokenizer {
    delimiters: [bool; 128],
}

impl TokenizerModule for SimpleTokenizerModule {
    fn create(&self, arguments: &[&[u8]]) -> DbResult<TokenizerInstance> {
        let mut delimiters = [false; 128];
        if let Some(argument) = arguments.get(1) {
            for &byte in c_string(argument) {
                if !byte.is_ascii() {
                    return Err(DbError::new(
                        ResultCode::ERROR,
                        "non-ASCII simple tokenizer delimiter",
                    ));
                }
                delimiters[usize::from(byte)] = true;
            }
        } else {
            for byte in 1u8..128 {
                delimiters[usize::from(byte)] = !byte.is_ascii_alphanumeric();
            }
        }
        Ok(Box::new(SimpleTokenizer { delimiters }))
    }
}

impl Tokenizer for SimpleTokenizer {
    fn open(&self, input: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
        Ok(Box::new(SimpleCursor {
            delimiters: self.delimiters,
            cursor: ByteTokenizerCursor::new(input),
        }))
    }
}

struct SimpleCursor {
    delimiters: [bool; 128],
    cursor: ByteTokenizerCursor,
}

impl TokenizerCursor for SimpleCursor {
    fn next(&mut self) -> DbResult<Option<Token<'_>>> {
        self.cursor.next(
            |byte| {
                self.delimiters
                    .get(usize::from(byte))
                    .copied()
                    .unwrap_or(false)
            },
            |raw, output| output.extend(raw.iter().map(u8::to_ascii_lowercase)),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_delimiters_preserve_nul_and_non_ascii_bytes() {
        let tokenizer = SIMPLE_TOKENIZER_MODULE.create(&[]).unwrap();
        let input = b"_A\0B \xc3\x89Z_\xff";
        let mut cursor = tokenizer
            .open(TokenizerInput::from_bytes(Some(input)).unwrap())
            .unwrap();
        let mut next = |text, start, end, position| {
            assert_eq!(
                cursor.next().unwrap(),
                Some(Token {
                    text,
                    start,
                    end,
                    position
                })
            );
        };
        next(b"a\0b", 1, 4, 0);
        next(b"\xc3\x89z", 5, 8, 1);
        next(b"\xff", 9, 10, 2);
        assert!(cursor.next().unwrap().is_none());
        assert!(cursor.next().unwrap().is_none());

        let mut terminated = tokenizer
            .open(TokenizerInput::from_c_string(Some(input)).unwrap())
            .unwrap();
        assert_eq!(terminated.next().unwrap().unwrap().text, b"a");
        assert!(terminated.next().unwrap().is_none());
    }

    #[test]
    fn only_second_argument_replaces_delimiters() {
        let tokenizer = SIMPLE_TOKENIZER_MODULE
            .create(&[b"ignored", b"a;"])
            .unwrap();
        let mut cursor = tokenizer
            .open(TokenizerInput::from_bytes(Some(b"A a_;Y")).unwrap())
            .unwrap();
        assert_eq!(cursor.next().unwrap().unwrap().text, b"a ");
        assert_eq!(cursor.next().unwrap().unwrap().text, b"_");
        assert_eq!(cursor.next().unwrap().unwrap().text, b"y");
        assert!(cursor.next().unwrap().is_none());
        assert!(matches!(
            SIMPLE_TOKENIZER_MODULE.create(&[b"", b"\x80"]),
            Err(error) if error.code == ResultCode::ERROR
        ));
    }
}
