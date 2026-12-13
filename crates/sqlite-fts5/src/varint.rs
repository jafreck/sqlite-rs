//! FTS5 varints use the SQLite wire format, with a distinct 32-bit decode rule.

use core::sqliteint::{DbResult, ResultCode};
use core::util;

const FTS5_CORRUPT: ResultCode = ResultCode(ResultCode::CORRUPT.0 | (1 << 8));

/// Decode one varint, returning its value and the number of bytes consumed.
pub fn fts5_get_varint(input: &[u8]) -> DbResult<(u64, u8)> {
    util::get_varint(input).map_err(|mut error| {
        if error.code == ResultCode::CORRUPT {
            error.code = FTS5_CORRUPT;
        }
        error
    })
}

/// Decode one varint, keeping only the low 31 bits without discarding any bytes.
pub fn fts5_get_varint32(input: &[u8]) -> DbResult<(u32, u8)> {
    let (value, len) = fts5_get_varint(input)?;
    Ok(((value & 0x7fff_ffff) as u32, len))
}

/// Write one varint, returning its width. A short output slice is not modified.
pub fn fts5_put_varint(output: &mut [u8], value: u64) -> DbResult<u8> {
    util::put_varint(output, value)
}

/// Return the width of a multi-byte varint for a 32-bit value.
///
/// The caller handles values below 128. Debug builds assert that precondition;
/// release builds return 2 for those values, matching the source helper.
pub fn fts5_get_varint_len(value: u32) -> u8 {
    debug_assert!(value >= 128);
    util::varint_len(u64::from(value)).max(2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wire_format_at_each_width_boundary() {
        let cases: &[(u64, &[u8])] = &[
            (0, &[0x00]),
            (127, &[0x7f]),
            (128, &[0x81, 0x00]),
            ((1 << 14) - 1, &[0xff, 0x7f]),
            (1 << 14, &[0x81, 0x80, 0x00]),
            ((1 << 21) - 1, &[0xff, 0xff, 0x7f]),
            (1 << 21, &[0x81, 0x80, 0x80, 0x00]),
            ((1 << 28) - 1, &[0xff, 0xff, 0xff, 0x7f]),
            (1 << 28, &[0x81, 0x80, 0x80, 0x80, 0x00]),
            ((1 << 35) - 1, &[0xff, 0xff, 0xff, 0xff, 0x7f]),
            (1 << 35, &[0x81, 0x80, 0x80, 0x80, 0x80, 0x00]),
            ((1 << 42) - 1, &[0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]),
            (1 << 42, &[0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
            ((1 << 49) - 1, &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]),
            (1 << 49, &[0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
            (
                (1 << 56) - 1,
                &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f],
            ),
            (
                (1 << 56) | 0x81,
                &[0x80, 0xc0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x81],
            ),
            (u64::MAX, &[0xff; 9]),
        ];
        for &(value, expected) in cases {
            let width = expected.len();
            let mut output = [0x2a; 10];
            assert_eq!(fts5_put_varint(&mut output, value), Ok(width as u8));
            assert_eq!(&output[..width], expected);
            assert_eq!(&output[width..], &[0x2a; 10][width..]);
            assert_eq!(fts5_get_varint(&output), Ok((value, width as u8)));
            if let Ok(value @ 128..) = u32::try_from(value) {
                assert_eq!(fts5_get_varint_len(value), width as u8);
            }
        }
        assert_eq!(fts5_get_varint_len(u32::MAX), 5);
    }

    #[test]
    fn decodes_overlong_encodings_and_masks_large_values() {
        assert_eq!(fts5_get_varint32(&[0x80, 0x00]), Ok((0, 2)));
        assert_eq!(fts5_get_varint32(&[0xff, 0xff, 0x7f]), Ok((0x1f_ffff, 3)));
        assert_eq!(
            fts5_get_varint32(&[0x87, 0xff, 0xff, 0xff, 0x7f]),
            Ok((0x7fff_ffff, 5))
        );
        assert_eq!(
            fts5_get_varint32(&[0x88, 0x80, 0x80, 0x80, 0x03]),
            Ok((3, 5))
        );
        let bytes = [0xc0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x81, 0xff, 0x2a];
        assert_eq!(fts5_get_varint32(&bytes), Ok((511, 9)));
        assert_eq!(
            fts5_get_varint(&[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0xff]),
            Ok((255, 9))
        );
    }

    #[test]
    fn short_slices_report_errors_without_partial_writes() {
        for len in 0..9 {
            let mut bytes = [0xff; 9];
            let input = &mut bytes[..len];
            assert_eq!(fts5_get_varint(input).unwrap_err().code, ResultCode(267));
            assert_eq!(fts5_get_varint32(input).unwrap_err().code, ResultCode(267));
            assert_eq!(
                fts5_put_varint(input, 1 << 56).unwrap_err().code,
                ResultCode::TOOBIG
            );
            assert_eq!(bytes, [0xff; 9]);
        }
    }

    #[test]
    #[cfg_attr(debug_assertions, should_panic(expected = "value >= 128"))]
    fn multibyte_length_for_single_byte_value_matches_source_profile() {
        assert_eq!(fts5_get_varint_len(127), 2);
    }
}
