use crate::fts3_tokenizer::{
    ByteTokenizerCursor, Token, Tokenizer, TokenizerCursor, TokenizerInput, TokenizerInstance,
    TokenizerModule, TokenizerModuleRef,
};
use core::sqliteint::DbResult;
use std::sync::{Arc, OnceLock};

#[derive(Clone, Copy, Debug)]
pub struct PorterTokenizerModule;

pub const PORTER_TOKENIZER_MODULE: PorterTokenizerModule = PorterTokenizerModule;

pub fn fts3_porter_tokenizer_module() -> TokenizerModuleRef {
    static MODULE: OnceLock<TokenizerModuleRef> = OnceLock::new();
    Arc::clone(MODULE.get_or_init(|| Arc::new(PORTER_TOKENIZER_MODULE)))
}

struct PorterTokenizer;

impl TokenizerModule for PorterTokenizerModule {
    fn create(&self, _arguments: &[&[u8]]) -> DbResult<TokenizerInstance> {
        Ok(Box::new(PorterTokenizer))
    }
}

impl Tokenizer for PorterTokenizer {
    fn open(&self, input: TokenizerInput) -> DbResult<Box<dyn TokenizerCursor>> {
        Ok(Box::new(PorterCursor(ByteTokenizerCursor::new(input))))
    }
}

struct PorterCursor(ByteTokenizerCursor);

impl TokenizerCursor for PorterCursor {
    fn next(&mut self) -> DbResult<Option<Token<'_>>> {
        self.0.next(
            |byte| byte.is_ascii() && byte != b'_' && !byte.is_ascii_alphanumeric(),
            porter_stemmer,
        )
    }
}

fn copy_stemmer(input: &[u8], output: &mut Vec<u8>) {
    let keep = if input.iter().any(u8::is_ascii_digit) {
        3
    } else {
        10
    };
    if input.len() > 2 * keep {
        output.extend(input[..keep].iter().map(u8::to_ascii_lowercase));
        output.extend(
            input[input.len() - keep..]
                .iter()
                .map(u8::to_ascii_lowercase),
        );
    } else {
        output.extend(input.iter().map(u8::to_ascii_lowercase));
    }
}

fn vowels(word: &[u8]) -> impl Iterator<Item = bool> + '_ {
    word.iter().scan(true, |previous, &byte| {
        let vowel = match byte {
            b'a' | b'e' | b'i' | b'o' | b'u' => true,
            b'y' => !*previous,
            _ => false,
        };
        *previous = vowel;
        Some(vowel)
    })
}

fn measure(word: &[u8]) -> usize {
    let mut previous = false;
    vowels(word)
        .filter(|&vowel| std::mem::replace(&mut previous, vowel) && !vowel)
        .count()
}

fn has_vowel(word: &[u8]) -> bool {
    vowels(word).any(|vowel| vowel)
}

fn double_consonant(word: &[u8]) -> bool {
    let [.., a, b] = word else { return false };
    a == b && vowels(word).last() == Some(false)
}

fn star_oh(word: &[u8]) -> bool {
    let [.., last] = word else { return false };
    if word.len() < 3 || matches!(last, b'w' | b'x' | b'y') {
        return false;
    }
    vowels(word).skip(word.len() - 3).eq([false, true, false])
}

fn stem(
    word: &mut Vec<u8>,
    suffixes: &[(&[u8], &[u8])],
    condition: impl Fn(&[u8]) -> bool,
) -> bool {
    for (from, to) in suffixes {
        if let Some(prefix) = word.strip_suffix(*from) {
            if condition(prefix) {
                word.truncate(prefix.len());
                word.extend_from_slice(to);
            }
            return true;
        }
    }
    false
}

fn porter_stemmer(input: &[u8], word: &mut Vec<u8>) {
    if !(3..=20).contains(&input.len()) || !input.iter().all(u8::is_ascii_alphabetic) {
        copy_stemmer(input, word);
        return;
    }
    word.extend(input.iter().map(u8::to_ascii_lowercase));

    stem(
        word,
        &[
            (b"sses", b"ss"),
            (b"ies", b"i"),
            (b"ss", b"ss"),
            (b"s", b""),
        ],
        |_| true,
    );

    if !stem(word, &[(b"eed", b"ee")], |prefix| measure(prefix) > 0) {
        let old_len = word.len();
        if stem(word, &[(b"ing", b""), (b"ed", b"")], has_vowel)
            && word.len() != old_len
            && !stem(
                word,
                &[(b"at", b"ate"), (b"bl", b"ble"), (b"iz", b"ize")],
                |_| true,
            )
        {
            if double_consonant(word) && !matches!(word.last(), Some(b'l' | b's' | b'z')) {
                word.pop();
            } else if measure(word) == 1 && star_oh(word) {
                word.push(b'e');
            }
        }
    }
    stem(word, &[(b"y", b"i")], has_vowel);

    stem(
        word,
        &[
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
        ],
        |prefix| measure(prefix) > 0,
    );
    stem(
        word,
        &[
            (b"icate", b"ic"),
            (b"ative", b""),
            (b"alize", b"al"),
            (b"iciti", b"ic"),
            (b"ical", b"ic"),
            (b"ful", b""),
            (b"ness", b""),
        ],
        |prefix| measure(prefix) > 0,
    );
    if !stem(
        word,
        &[
            (b"al", b""),
            (b"ance", b""),
            (b"ence", b""),
            (b"er", b""),
            (b"ic", b""),
            (b"able", b""),
            (b"ible", b""),
            (b"ant", b""),
            (b"ement", b""),
            (b"ment", b""),
            (b"ent", b""),
            (b"ou", b""),
            (b"ism", b""),
            (b"ate", b""),
            (b"iti", b""),
            (b"ous", b""),
            (b"ive", b""),
            (b"ize", b""),
        ],
        |prefix| measure(prefix) > 1,
    ) {
        stem(word, &[(b"ion", b"")], |prefix| {
            matches!(prefix.last(), Some(b's' | b't')) && measure(prefix) > 1
        });
    }

    stem(word, &[(b"e", b"")], |prefix| {
        let m = measure(prefix);
        m > 1 || (m == 1 && !star_oh(prefix))
    });
    if word.ends_with(b"ll") && measure(word) > 1 {
        word.pop();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_sqlite_porter_suffix_rules() {
        for (input, expected) in [
            ("caresses", "caress"),
            ("PONIES", "poni"),
            ("feed", "feed"),
            ("agreed", "agre"),
            ("plastered", "plaster"),
            ("bled", "bled"),
            ("motoring", "motor"),
            ("sing", "sing"),
            ("conflated", "conflat"),
            ("troubled", "troubl"),
            ("hopping", "hop"),
            ("falling", "fall"),
            ("filing", "file"),
            ("happy", "happi"),
            ("sky", "sky"),
            ("relational", "relat"),
            ("sensibiliti", "sensibl"),
            ("analogies", "analog"),
            ("communism", "commun"),
            ("replacement", "replac"),
            ("adoption", "adopt"),
            ("million", "million"),
            ("controll", "control"),
        ] {
            let mut output = Vec::new();
            porter_stemmer(input.as_bytes(), &mut output);
            assert_eq!(output, expected.as_bytes(), "{input}");
        }
    }

    #[test]
    fn fallback_truncates_bytes_and_retains_source_offsets() {
        let tokenizer = PORTER_TOKENIZER_MODULE.create(&[b"ignored"]).unwrap();
        let mut cursor = tokenizer
            .open(
                TokenizerInput::from_bytes(Some(b"_AB12345CD abcdefghijklmnopqrstU\x00\xffYS"))
                    .unwrap(),
            )
            .unwrap();
        assert_eq!(
            cursor.next().unwrap().unwrap(),
            Token {
                text: b"_ab5cd",
                start: 0,
                end: 10,
                position: 0,
            }
        );
        assert_eq!(
            cursor.next().unwrap().unwrap(),
            Token {
                text: b"abcdefghijlmnopqrstu",
                start: 11,
                end: 32,
                position: 1,
            }
        );
        assert_eq!(
            cursor.next().unwrap().unwrap(),
            Token {
                text: b"\xffys",
                start: 33,
                end: 36,
                position: 2,
            }
        );
        assert!(cursor.next().unwrap().is_none());
    }
}
