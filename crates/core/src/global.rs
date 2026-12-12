//! Process-wide configuration and constant tables for the native profile.

use crate::sqliteint::{Affinity, DbResult, FuncDefHash, ResultCode, Sqlite3Config, StrAccum};
use std::cmp::Ordering;
use std::sync::atomic::AtomicU32;
use std::sync::{LazyLock, OnceLock, RwLock};

pub const SQLITE_USE_URI: bool = false;
pub const SQLITE_ALLOW_COVERING_INDEX_SCAN: bool = true;
pub const SQLITE_SORTER_PMASZ: u32 = 250;
pub const SQLITE_STMTJRNL_SPILL: i32 = 64 * 1024;
pub const SQLITE_DEFAULT_LOOKASIDE: (u16, u32) = (1200, 40);
pub const SQLITE_MEMDB_DEFAULT_MAXSIZE: i64 = 1_073_741_824;

pub const PENDING_BYTE: u32 = 0x4000_0000;
pub const RESERVED_BYTE: u32 = PENDING_BYTE + 1;
pub const SHARED_FIRST: u32 = PENDING_BYTE + 2;
pub const SHARED_SIZE: u32 = 510;
pub const WAL_LOCK_COUNT: usize = 8;

pub static SQLITE3_PENDING_BYTE: AtomicU32 = AtomicU32::new(PENDING_BYTE);
pub static SQLITE3_TREE_TRACE: AtomicU32 = AtomicU32::new(0);
pub static SQLITE3_WHERE_TRACE: AtomicU32 = AtomicU32::new(0);
pub static SQLITE3_CONFIG: LazyLock<RwLock<Sqlite3Config>> =
    LazyLock::new(|| RwLock::new(Sqlite3Config::default()));
pub static SQLITE3_BUILTIN_FUNCTIONS: OnceLock<FuncDefHash> = OnceLock::new();
pub static SQLITE3_OOM_STR: StrAccum = StrAccum::failed(ResultCode::NOMEM);
pub const SQLITE3_STR_BINARY: &[u8; 6] = b"BINARY";

pub const SQLITE3_STD_TYPE: [&[u8]; 6] = [b"ANY", b"BLOB", b"INT", b"INTEGER", b"REAL", b"TEXT"];
pub const SQLITE3_STD_TYPE_LEN: [u8; 6] = [3, 4, 3, 7, 4, 4];
pub const SQLITE3_STD_TYPE_AFFINITY: [Affinity; 6] = [
    Affinity::Numeric,
    Affinity::Blob,
    Affinity::Integer,
    Affinity::Integer,
    Affinity::Real,
    Affinity::Text,
];

pub const SQLITE3_A_LT_B: [u8; 6] = [1, 0, 0, 1, 1, 0];
pub const SQLITE3_A_EQ_B: [u8; 6] = [0, 1, 0, 1, 0, 1];
pub const SQLITE3_A_GT_B: [u8; 6] = [1, 0, 1, 0, 0, 1];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Comparison {
    Ne,
    Eq,
    Gt,
    Le,
    Lt,
    Ge,
}

impl Comparison {
    pub const fn matches(self, order: Ordering) -> bool {
        let table = match order {
            Ordering::Less => SQLITE3_A_LT_B,
            Ordering::Equal => SQLITE3_A_EQ_B,
            Ordering::Greater => SQLITE3_A_GT_B,
        };
        table[self as usize] != 0
    }
}

const fn lowercase_table() -> [u8; 256] {
    let mut bytes = [0; 256];
    let mut i = 0;
    while i < bytes.len() {
        bytes[i] = (i as u8).to_ascii_lowercase();
        i += 1;
    }
    bytes
}

const fn ctype_table() -> [u8; 256] {
    let mut bytes = [0; 256];
    let mut i = 0;
    while i < bytes.len() {
        let b = i as u8;
        bytes[i] = (matches!(b, b' ' | b'\t'..=b'\r') as u8)
            | ((b.is_ascii_alphabetic() as u8) << 1)
            | ((b.is_ascii_digit() as u8) << 2)
            | ((b.is_ascii_hexdigit() as u8) << 3)
            | ((b.is_ascii_lowercase() as u8) << 5)
            | (((b >= 0x80 || matches!(b, b'_' | b'$')) as u8) << 6)
            | ((matches!(b, b'"' | b'\'' | b'[' | b'`') as u8) << 7);
        i += 1;
    }
    bytes
}

pub const SQLITE3_UPPER_TO_LOWER: [u8; 256] = lowercase_table();
pub const SQLITE3_CTYPE_MAP: [u8; 256] = ctype_table();

pub const fn to_lower(byte: u8) -> u8 {
    SQLITE3_UPPER_TO_LOWER[byte as usize]
}

pub const fn to_upper(byte: u8) -> u8 {
    byte & !(SQLITE3_CTYPE_MAP[byte as usize] & 0x20)
}

macro_rules! char_class {
    ($($name:ident = $mask:literal),+ $(,)?) => {$(
        pub const fn $name(byte: u8) -> bool {
            SQLITE3_CTYPE_MAP[byte as usize] & $mask != 0
        }
    )+};
}

char_class!(
    is_space = 0x01,
    is_alpha = 0x02,
    is_digit = 0x04,
    is_alnum = 0x06,
    is_xdigit = 0x08,
    is_quote = 0x80,
    json_id_start = 0x42,
    json_id_continue = 0x46,
);

/// The VM owns the generated property table and opcode numbering.
pub fn opcode_property(properties: &[u8], opcode: u8) -> DbResult<u8> {
    properties
        .get(usize::from(opcode))
        .copied()
        .ok_or_else(|| crate::sqliteint::DbError::new(ResultCode::CORRUPT, "invalid opcode"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lexer_and_json_use_sqlite_byte_classes() {
        assert!(is_space(b'\x0b'));
        assert!(is_quote(b'['));
        assert!(!is_quote(b']'));
        assert!(json_id_start(b'$') && json_id_start(0xff));
        assert!(!json_id_start(b'9') && json_id_continue(b'9'));
        assert_eq!(to_lower(0xc0), 0xc0);
        assert_eq!(to_upper(b'z'), b'Z');
        assert!(is_xdigit(b'F') && !is_xdigit(b'G'));
    }

    #[test]
    fn comparison_truth_table_treats_equality_as_a_boundary() {
        assert!(Comparison::Le.matches(Ordering::Equal));
        assert!(Comparison::Ge.matches(Ordering::Equal));
        assert!(!Comparison::Ne.matches(Ordering::Equal));
        assert!(!Comparison::Lt.matches(Ordering::Equal));
        assert!(!Comparison::Gt.matches(Ordering::Equal));
        assert!(Comparison::Ne.matches(Ordering::Less));
        assert!(Comparison::Ne.matches(Ordering::Greater));
    }

    #[test]
    fn allocation_failure_accumulator_rejects_text() {
        let mut acc = StrAccum::failed(ResultCode::NOMEM);
        assert_eq!(acc.append(b"discard").unwrap_err().code, ResultCode::NOMEM);
        assert_eq!(acc.finish().unwrap_err().code, ResultCode::NOMEM);
        assert_eq!(SQLITE3_OOM_STR.error(), Some(ResultCode::NOMEM));
    }
}
