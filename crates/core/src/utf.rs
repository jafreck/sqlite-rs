//! SQLite's byte-oriented Unicode readers and encoding conversion.

use crate::sqliteint::{DbError, DbResult, Encoding, ResultCode, SQLITE_UTF16NATIVE};

const UTF8_TRANS1: [u8; 64] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5,
    6, 7, 0, 1, 2, 3, 0, 1, 0, 0,
];

pub fn append_one_utf8_character(out: &mut [u8; 4], value: u32) -> usize {
    let tail = |shift| 0x80 | ((value >> shift) & 0x3f_u32) as u8;
    match value {
        0..=0x7f => {
            out[0] = value as u8;
            1
        }
        0x80..=0x7ff => {
            out[..2].copy_from_slice(&[0xc0 | (value >> 6) as u8, tail(0)]);
            2
        }
        0x800..=0xffff => {
            out[..3].copy_from_slice(&[0xe0 | (value >> 12) as u8, tail(6), tail(0)]);
            3
        }
        _ => {
            *out = [0xf0 | ((value >> 18) & 7) as u8, tail(12), tail(6), tail(0)];
            4
        }
    }
}

fn read_utf8(input: &mut &[u8], max_bytes: usize, replace: bool) -> Option<u32> {
    let (&first, rest) = input.split_first()?;
    *input = rest;
    if first < 0xc0 {
        return Some(u32::from(first));
    }
    let mut value = u32::from(UTF8_TRANS1[usize::from(first - 0xc0)]);
    for _ in 1..max_bytes {
        match input.split_first() {
            Some((&byte, rest)) if byte & 0xc0 == 0x80 => {
                value = (value << 6) | u32::from(byte & 0x3f);
                *input = rest;
            }
            _ => break,
        }
    }
    if replace && (value < 0x80 || value & 0xffff_f800 == 0xd800) {
        value = 0xfffd;
    }
    Some(value)
}

pub fn utf8_read(input: &mut &[u8]) -> Option<u32> {
    read_utf8(input, usize::MAX, true)
}

pub fn utf8_read_limited(input: &[u8]) -> Option<(u32, usize)> {
    let mut rest = input;
    let value = read_utf8(&mut rest, 4, false)?;
    Some((value, input.len() - rest.len()))
}

pub fn utf8_char_len(input: &[u8], byte_limit: Option<usize>) -> usize {
    let mut position = 0;
    let mut count = 0;
    let end = byte_limit.unwrap_or(input.len()).min(input.len());
    while position < end && input[position] != 0 {
        let first = input[position];
        position += 1;
        if first >= 0xc0 {
            while input.get(position).is_some_and(|byte| byte & 0xc0 == 0x80) {
                position += 1;
            }
        }
        count += 1;
    }
    count
}

pub fn utf16_byte_len(input: &[u8], chars: usize) -> usize {
    let high = usize::from(SQLITE_UTF16NATIVE == Encoding::Utf16Le);
    let mut position = 0;
    for _ in 0..chars {
        let Some(&first) = input.get(position + high) else {
            break;
        };
        position += 2;
        if (0xd8..0xdc).contains(&first)
            && input
                .get(position + high)
                .is_some_and(|byte| (0xdc..0xe0).contains(byte))
        {
            position += 2;
        }
    }
    position
}

pub(crate) fn utf16_bom(input: &[u8]) -> Option<Encoding> {
    match input {
        [0xfe, 0xff, ..] => Some(Encoding::Utf16Be),
        [0xff, 0xfe, ..] => Some(Encoding::Utf16Le),
        _ => None,
    }
}

fn write_utf16(append: &mut impl FnMut(&[u8]), value: u32, encoding: Encoding) {
    let mut write = |word: u16| {
        append(&match encoding {
            Encoding::Utf16Le => word.to_le_bytes(),
            _ => word.to_be_bytes(),
        });
    };
    if value <= 0xffff {
        write(value as u16);
    } else {
        write(0xd800 | (((value - 0x10000) >> 10) & 0x3ff) as u16);
        write(0xdc00 | (value & 0x3ff) as u16);
    }
}

pub(crate) fn translate<B: AsMut<[u8]>>(
    input: &[u8],
    from: Encoding,
    to: Encoding,
    allocate: impl FnOnce(usize) -> DbResult<B>,
) -> DbResult<(B, usize)> {
    let term = if to == Encoding::Utf8 { 1 } else { 2 };
    let growth = if from == to || (from != Encoding::Utf8 && to != Encoding::Utf8) {
        1
    } else {
        2
    };
    let allocation_error = || DbError::new(ResultCode::NOMEM, "text encoding allocation failed");
    let input = if from != Encoding::Utf8 && to == Encoding::Utf8 {
        &input[..input.len() & !1]
    } else {
        input
    };
    let capacity = input
        .len()
        .checked_mul(growth)
        .and_then(|len| len.checked_add(term))
        .ok_or_else(allocation_error)?;
    let mut out = allocate(capacity)?;
    let buffer = out.as_mut();
    let mut used = 0;
    let mut append = |bytes: &[u8]| {
        buffer[used..used + bytes.len()].copy_from_slice(bytes);
        used += bytes.len();
    };
    if from == to {
        append(input);
    } else if from == Encoding::Utf8 {
        let mut rest = input;
        while let Some(value) = utf8_read(&mut rest) {
            write_utf16(&mut append, value, to);
        }
    } else if to == Encoding::Utf8 {
        let mut words = input.as_chunks::<2>().0.iter().map(|&bytes| {
            u32::from(if from == Encoding::Utf16Le {
                u16::from_le_bytes(bytes)
            } else {
                u16::from_be_bytes(bytes)
            })
        });
        let mut bytes = [0; 4];
        while let Some(mut value) = words.next() {
            // The default profile pairs any surrogate with the next word, if present.
            if (0xd800..0xe000).contains(&value) {
                if let Some(next) = words.next() {
                    value = 0x10000 + ((value & 0x3ff) << 10) + (next & 0x3ff);
                }
            }
            let len = append_one_utf8_character(&mut bytes, value);
            append(&bytes[..len]);
        }
    } else {
        let (words, tail) = input.as_chunks::<2>();
        for &[a, b] in words {
            append(&[b, a]);
        }
        append(tail);
    }
    buffer[used..used + term].fill(0);
    Ok((out, used + term))
}

/// Converts a length-delimited UTF-16 value and returns its UTF-8 bytes with a trailing NUL.
pub fn utf16_to_utf8(input: &[u8], encoding: Encoding) -> DbResult<Vec<u8>> {
    let (input, encoding) = if let Some(bom) = utf16_bom(input) {
        (&input[2..], bom)
    } else {
        (input, encoding)
    };
    let (buffer, len) = translate(input, encoding, Encoding::Utf8, |size| {
        crate::malloc::global_heap().allocate(size)
    })?;
    let mut result = Vec::new();
    result.try_reserve_exact(len)?;
    result.extend_from_slice(&buffer.as_ref()[..len]);
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_utf8_readers_have_different_replacement_and_length_rules() {
        let mut bytes = &[0xc0, 0x80, 0x80, 0x80, 0x80, b'X'][..];
        assert_eq!(utf8_read_limited(bytes), Some((0, 4)));
        assert_eq!(utf8_read(&mut bytes), Some(0xfffd));
        assert_eq!(bytes, b"X");
        let mut bytes = &[0x80, 0xed, 0xa0, 0x80][..];
        assert_eq!(utf8_read(&mut bytes), Some(0x80));
        assert_eq!(utf8_read(&mut bytes), Some(0xfffd));
        assert_eq!(
            utf8_char_len(&[0xf0, 0x80, 0x80, b'X', 0, b'Y'], Some(2)),
            1
        );
        assert_eq!(utf8_char_len(b"X\0Y", None), 1);
    }

    #[test]
    fn utf16_bom_surrogates_and_odd_byte() {
        let _heap = crate::malloc::GLOBAL_HEAP_TEST.lock().unwrap();
        assert_eq!(
            utf16_to_utf8(
                &[0xfe, 0xff, 0xd8, 0x3d, 0xde, 0x00, 0xff],
                Encoding::Utf16Le
            )
            .unwrap(),
            b"\xf0\x9f\x98\x80\0"
        );
        assert_eq!(
            utf16_to_utf8(&[0xd8, 0x00, 0, b'A', 0xd8, 0], Encoding::Utf16Be).unwrap(),
            b"\xf0\x90\x81\x81\xed\xa0\x80\0"
        );
        let bytes: Vec<_> = [0xd83du16, 0xde00, 0x0041]
            .into_iter()
            .flat_map(u16::to_ne_bytes)
            .collect();
        assert_eq!(utf16_byte_len(&bytes, 1), 4);
        assert_eq!(utf16_byte_len(&bytes, 2), 6);
    }
}
