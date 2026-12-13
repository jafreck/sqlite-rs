//! Safe equivalents of the FTS5 public and internal header contracts.
//!
//! The spine already owns the configuration, table and tokenizer traits.
//! Connection and statement access goes through `SqlHost`; errors carry their
//! messages instead of writing through an aliased vtab error slot. CAPI owns
//! the ABI tables and any foreign callback state.
//!
//! The opaque forward declarations for the expression, index, hash, storage,
//! registry and integrity-check objects belong to the modules defining those
//! objects. They are not separate Rust data types with a second owner.

use crate::spine::{
    Fts5Auxiliary, Fts5Content, Fts5Detail, Fts5Posting, Fts5Token, Fts5TokenCallback,
    Fts5TokenizeInput, Fts5TokenizeMode, Fts5Tokenizer, Fts5TokenizerFactory,
};
use core::sqliteint::{DbError, DbResult, ResultCode};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use core::util;
use std::any::Any;
use std::cmp::Ordering;
use std::ops::{BitOr, ControlFlow, Range};

pub const FTS5_MAX_TOKEN_SIZE: usize = 32_768;
pub const FTS5_MAX_PREFIX_INDEXES: usize = 31;
pub const FTS5_MAX_SEGMENT: usize = 2_000;
pub const FTS5_DEFAULT_NEARDIST: i32 = 10;
pub const FTS5_DEFAULT_RANK: &[u8] = b"bm25";
pub const FTS5_RANK_NAME: &[u8] = b"rank";
pub const FTS5_ROWID_NAME: &[u8] = b"rowid";
pub const FTS5_CORRUPT: ResultCode = ResultCode(ResultCode::CORRUPT.0 | (1 << 8));

pub(crate) fn standard_error(code: ResultCode) -> DbError {
    let message = match code.0 {
        516 => "abort due to ROLLBACK",
        100 => "another row available",
        101 => "no more rows available",
        _ => match code.primary().0 {
            0 => "not an error",
            1 => "SQL logic error",
            3 => "access permission denied",
            4 => "query aborted",
            5 => "database is locked",
            6 => "database table is locked",
            7 => "out of memory",
            8 => "attempt to write a readonly database",
            9 => "interrupted",
            10 => "disk I/O error",
            11 => "database disk image is malformed",
            12 => "unknown operation",
            13 => "database or disk is full",
            14 => "unable to open database file",
            15 => "locking protocol",
            17 => "database schema has changed",
            18 => "string or blob too big",
            19 => "constraint failed",
            20 => "datatype mismatch",
            21 => "bad parameter or other API misuse",
            23 => "authorization denied",
            25 => "column index out of range",
            26 => "file is not a database",
            27 => "notification message",
            28 => "warning message",
            _ => "unknown error",
        },
    };
    DbError::new(code, message)
}

pub const FTS5_CURRENT_VERSION: u32 = 4;
pub const FTS5_CURRENT_VERSION_SECUREDELETE: u32 = 5;

pub const FTS5_CONTENT_NORMAL: Fts5Content = Fts5Content::Normal;
pub const FTS5_CONTENT_NONE: Fts5Content = Fts5Content::None;
pub const FTS5_CONTENT_EXTERNAL: Fts5Content = Fts5Content::External;
pub const FTS5_CONTENT_UNINDEXED: Fts5Content = Fts5Content::Unindexed;
pub const FTS5_DETAIL_FULL: Fts5Detail = Fts5Detail::Full;
pub const FTS5_DETAIL_NONE: Fts5Detail = Fts5Detail::None;
pub const FTS5_DETAIL_COLUMNS: Fts5Detail = Fts5Detail::Columns;

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
#[repr(i32)]
pub enum Fts5Pattern {
    #[default]
    None = 0,
    Like = 65,
    Glob = 66,
}

pub const FTS5_PATTERN_NONE: Fts5Pattern = Fts5Pattern::None;
pub const FTS5_PATTERN_LIKE: Fts5Pattern = Fts5Pattern::Like;
pub const FTS5_PATTERN_GLOB: Fts5Pattern = Fts5Pattern::Glob;

pub const FTS5_STMT_SCAN_ASC: usize = 0;
pub const FTS5_STMT_SCAN_DESC: usize = 1;
pub const FTS5_STMT_LOOKUP: usize = 2;

pub const FTS5_TOKENIZE_QUERY: i32 = Fts5TokenizeMode::Query as i32;
pub const FTS5_TOKENIZE_PREFIX: i32 = 0x02;
pub const FTS5_TOKENIZE_DOCUMENT: i32 = Fts5TokenizeMode::Document as i32;
pub const FTS5_TOKENIZE_AUX: i32 = Fts5TokenizeMode::Auxiliary as i32;
pub const FTS5_TOKEN_COLOCATED: i32 = Fts5Token::COLOCATED;

pub const FTS5_EXTENSION_API_VERSION: i32 = 4;
pub const FTS5_REGISTRATION_API_VERSION: i32 = 3;
pub const FTS5_TOKENIZER_V2_VERSION: i32 = 2;

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Fts5IndexQueryFlags(u16);

impl Fts5IndexQueryFlags {
    pub const fn bits(self) -> u16 {
        self.0
    }

    pub const fn contains(self, flags: Self) -> bool {
        self.0 & flags.0 == flags.0
    }
}

impl BitOr for Fts5IndexQueryFlags {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

pub const FTS5INDEX_QUERY_PREFIX: Fts5IndexQueryFlags = Fts5IndexQueryFlags(0x0001);
pub const FTS5INDEX_QUERY_DESC: Fts5IndexQueryFlags = Fts5IndexQueryFlags(0x0002);
pub const FTS5INDEX_QUERY_TEST_NOIDX: Fts5IndexQueryFlags = Fts5IndexQueryFlags(0x0004);
pub const FTS5INDEX_QUERY_SCAN: Fts5IndexQueryFlags = Fts5IndexQueryFlags(0x0008);
pub const FTS5INDEX_QUERY_SKIPEMPTY: Fts5IndexQueryFlags = Fts5IndexQueryFlags(0x0010);
pub const FTS5INDEX_QUERY_NOOUTPUT: Fts5IndexQueryFlags = Fts5IndexQueryFlags(0x0020);
pub const FTS5INDEX_QUERY_SKIPHASH: Fts5IndexQueryFlags = Fts5IndexQueryFlags(0x0040);
pub const FTS5INDEX_QUERY_NOTOKENDATA: Fts5IndexQueryFlags = Fts5IndexQueryFlags(0x0080);
pub const FTS5INDEX_QUERY_SCANONETERM: Fts5IndexQueryFlags = Fts5IndexQueryFlags(0x0100);

/// View of the index iterator's current posting. An empty list may be a
/// current posting (for example with `detail=none`); only `None` is EOF.
pub type Fts5IndexIter<'row> = Option<Fts5Posting<'row>>;

pub const fn fts5_iter_eof(iter: &Fts5IndexIter<'_>) -> bool {
    iter.is_none()
}

/// The columns eligible to match a phrase or NEAR group, in ascending order.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Fts5Colset {
    pub columns: Vec<i32>,
}

/// Size of the C header and its entries rounded to eight bytes. The native
/// column set owns a vector and does not depend on this layout.
pub const fn fts5_colset_size(columns: usize) -> Option<usize> {
    (columns / 2 + 1).checked_mul(size_of::<i64>())
}

/// State specific to configuration loading and query preparation. The
/// long-lived declaration and shadow-table settings stay in `Fts5Config`.
#[derive(Default)]
pub struct Fts5ConfigState {
    pub contentless_unindexed: bool,
    pub preparing: bool,
    pub inst_token_query: bool,
    pub tokenizer: Fts5TokenizerConfig,
}

#[derive(Default)]
pub struct Fts5TokenizerConfig {
    /// `None` until the configured tokenizer has been instantiated.
    pub instance: Option<Fts5TokenizerInstance>,
    pub pattern: Fts5Pattern,
}

pub trait Fts5LegacyTokenizer: Send {
    fn tokenize(
        &self,
        mode: Fts5TokenizeMode,
        text: &[u8],
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>>;
}

pub trait Fts5LegacyTokenizerFactory {
    fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Fts5LegacyTokenizer>>;
}

/// An instance uses exactly one tokenizer API. Its destructor runs on drop;
/// constructor arguments belong to `Fts5Config`, and locale to each call.
pub enum Fts5TokenizerInstance {
    Legacy(Box<dyn Fts5LegacyTokenizer>),
    V2(Box<dyn Fts5Tokenizer>),
}

impl Fts5Tokenizer for Fts5TokenizerInstance {
    fn tokenize(
        &self,
        input: Fts5TokenizeInput<'_>,
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>> {
        match self {
            Self::Legacy(tokenizer) => tokenizer.tokenize(input.mode, input.text, emit),
            Self::V2(tokenizer) => tokenizer.tokenize(input, emit),
        }
    }
}

pub type Fts5UserData = dyn Any + Send;
pub type Fts5Context<'cursor> = dyn Fts5ExtensionApi + 'cursor;
pub type Fts5ExtensionFunction = dyn for<'cursor> Fts5Auxiliary<Fts5Context<'cursor>> + Send;
pub type Fts5QueryPhraseCallback<'call> =
    dyn FnMut(&mut Fts5Context<'_>) -> DbResult<ControlFlow<()>> + 'call;

/// A registration owns its implementation and optional client data.
pub struct Fts5Registration<T: ?Sized> {
    pub implementation: Box<T>,
    pub user_data: Option<Box<Fts5UserData>>,
}

pub type Fts5LegacyTokenizerRegistration = Fts5Registration<dyn Fts5LegacyTokenizerFactory + Send>;
pub type Fts5TokenizerRegistration = Fts5Registration<dyn Fts5TokenizerFactory + Send>;
pub type Fts5AuxiliaryRegistration = Fts5Registration<Fts5ExtensionFunction>;

/// Native registration interface over the connection's FTS5 registry.
/// Both find methods can find either tokenizer version, adapting as required.
/// `None` selects the stored default registration; a named lookup (including
/// `Some(b"")`) does not. Registering the same name can shadow named lookups
/// without replacing the stored default.
pub trait Fts5Api {
    fn create_tokenizer(
        &mut self,
        name: &[u8],
        registration: Fts5LegacyTokenizerRegistration,
    ) -> DbResult<()>;
    fn find_tokenizer(&self, name: Option<&[u8]>) -> DbResult<&Fts5LegacyTokenizerRegistration>;
    fn create_function(
        &mut self,
        name: &[u8],
        registration: Fts5AuxiliaryRegistration,
    ) -> DbResult<()>;
    fn create_tokenizer_v2(
        &mut self,
        name: &[u8],
        registration: Fts5TokenizerRegistration,
    ) -> DbResult<()>;
    fn find_tokenizer_v2(&self, name: Option<&[u8]>) -> DbResult<&Fts5TokenizerRegistration>;
}

/// Offsets into a phrase's list for the current cursor row. The offsets do
/// not pin row data or remain valid after the cursor moves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fts5PhraseIter {
    pub phrase: i32,
    pub remaining: Range<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fts5PhrasePosition {
    pub column: i32,
    pub offset: i32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fts5PhraseInstance {
    pub phrase: i32,
    pub position: Fts5PhrasePosition,
}

/// Operations provided by a live auxiliary-function cursor. Returned byte
/// slices are scoped to the borrow and may contain NUL or non-UTF-8 bytes.
pub trait Fts5ExtensionApi {
    fn user_data(&self) -> Option<&Fts5UserData>;
    fn column_count(&self) -> i32;
    fn row_count(&mut self) -> DbResult<i64>;
    /// A negative column selects the total across all columns.
    fn column_total_size(&mut self, column: i32) -> DbResult<i64>;
    /// Tokenize in auxiliary mode with no explicit locale; `None` is SQL NULL,
    /// not an empty byte string. Preserve the tokenizer's completion code.
    fn tokenize(
        &mut self,
        text: Option<&[u8]>,
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>>;
    fn phrase_count(&self) -> i32;
    /// An invalid phrase has size zero.
    fn phrase_size(&self, phrase: i32) -> i32;
    fn inst_count(&mut self) -> DbResult<i32>;
    fn inst(&mut self, index: i32) -> DbResult<Fts5PhraseInstance>;
    fn rowid(&self) -> i64;
    fn column_text(&mut self, column: i32) -> DbResult<Option<&[u8]>>;
    /// A negative column selects the total across the current row.
    fn column_size(&mut self, column: i32) -> DbResult<i32>;
    /// Visit matching rows in rowid order. `Break` stops the scan without error.
    fn query_phrase(
        &mut self,
        phrase: i32,
        user_data: Option<&Fts5UserData>,
        visit: &mut Fts5QueryPhraseCallback<'_>,
    ) -> DbResult<()>;
    /// Replacement, query completion and a failed set drop the owned data.
    fn set_aux_data(&mut self, data: Option<Box<Fts5UserData>>) -> DbResult<()>;
    fn aux_data(&self) -> Option<&Fts5UserData>;
    /// Clearing via this method transfers ownership without dropping the data.
    fn take_aux_data(&mut self) -> Option<Box<Fts5UserData>>;
    /// Enumerate matches in ascending (column, offset) order.
    fn phrase_first(
        &mut self,
        phrase: i32,
    ) -> DbResult<(Fts5PhraseIter, Option<Fts5PhrasePosition>)>;
    fn phrase_next(
        &self,
        iter: &mut Fts5PhraseIter,
        previous: Fts5PhrasePosition,
    ) -> DbResult<Option<Fts5PhrasePosition>>;
    fn phrase_first_column(&mut self, phrase: i32) -> DbResult<(Fts5PhraseIter, Option<i32>)>;
    fn phrase_next_column(&self, iter: &mut Fts5PhraseIter, previous: i32)
        -> DbResult<Option<i32>>;
    fn query_token(&self, phrase: i32, token: i32) -> DbResult<&[u8]>;
    /// A valid token coordinate can lack an entry in the token-data map.
    fn inst_token(&mut self, index: i32, token: i32) -> DbResult<Option<&[u8]>>;
    fn column_locale(&mut self, column: i32) -> DbResult<Option<&[u8]>>;
    fn tokenize_v2(
        &mut self,
        text: Option<&[u8]>,
        locale: Option<&[u8]>,
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>>;
}

/// Shared storage for incrementally built blobs, poslists and strings.
#[derive(Debug, Default)]
pub struct Fts5Buffer {
    pub(crate) bytes: Vec<u8>,
}

impl Fts5Buffer {
    /// Reserve room for `additional` bytes without advancing the logical end.
    pub fn grow(&mut self, additional: usize) -> DbResult<()> {
        let out_of_memory = || DbError::new(ResultCode::NOMEM, "FTS5 buffer is too large");
        let len = self.bytes.len();
        let current = self.bytes.capacity();
        let required = len.checked_add(additional).ok_or_else(out_of_memory)?;
        if required <= current {
            return Ok(());
        }

        let mut capacity = if current == 0 { 64 } else { current };
        while capacity < required {
            capacity = capacity
                .checked_mul(2)
                .filter(|&size| size <= SQLITE_MAX_ALLOCATION_SIZE)
                .ok_or_else(out_of_memory)?;
        }
        self.bytes.try_reserve_exact(capacity - len)?;
        Ok(())
    }

    pub fn append_varint<Ops: Fts5BufferOps>(&mut self, value: i64) -> DbResult<()> {
        Ops::append_varint(self, value)
    }

    pub fn append_blob<Ops: Fts5BufferOps>(&mut self, data: &[u8]) -> DbResult<()> {
        Ops::append_blob(self, data)
    }

    pub fn set<Ops: Fts5BufferOps>(&mut self, data: &[u8]) -> DbResult<()> {
        Ops::set(self, data)
    }

    pub fn zero<Ops: Fts5BufferOps>(&mut self) {
        Ops::zero(self);
    }

    pub fn free<Ops: Fts5BufferOps>(&mut self) {
        Ops::free(self);
    }
}

/// Out-of-line implementations of the buffer aliases. The buffer module
/// supplies the provider; callers invoke the aliases on the shared buffer.
pub trait Fts5BufferOps {
    fn append_varint(buffer: &mut Fts5Buffer, value: i64) -> DbResult<()>;
    fn append_blob(buffer: &mut Fts5Buffer, data: &[u8]) -> DbResult<()>;
    fn set(buffer: &mut Fts5Buffer, data: &[u8]) -> DbResult<()>;
    fn zero(buffer: &mut Fts5Buffer);
    fn free(buffer: &mut Fts5Buffer);
}

#[derive(Debug, Default)]
pub struct Fts5PoslistReader<'list> {
    pub bytes: &'list [u8],
    pub cursor: usize,
    pub flag: bool,
    pub eof: bool,
    pub position: i64,
}

#[derive(Debug, Default)]
pub struct Fts5PoslistWriter {
    pub previous: i64,
}

pub const fn fts5_pos2column(position: i64) -> i32 {
    ((position >> 32) & i32::MAX as i64) as i32
}

pub const fn fts5_pos2offset(position: i64) -> i32 {
    (position & i32::MAX as i64) as i32
}

pub fn fts5_memcmp(lhs: &[u8], rhs: &[u8], len: i32) -> DbResult<Ordering> {
    if len <= 0 {
        return Ok(Ordering::Equal);
    }
    let len = len as usize;
    match (lhs.get(..len), rhs.get(..len)) {
        (Some(lhs), Some(rhs)) => Ok(lhs.cmp(rhs)),
        _ => Err(DbError::new(FTS5_CORRUPT, "truncated FTS5 comparison")),
    }
}

pub fn fts5_get_varint(input: &[u8]) -> DbResult<(u64, u8)> {
    util::get_varint(input).map_err(|mut error| {
        if error.code == ResultCode::CORRUPT {
            error.code = FTS5_CORRUPT;
        }
        error
    })
}

pub fn fts5_get_varint32(input: &[u8]) -> DbResult<(u32, u8)> {
    // Unlike core's saturating 32-bit decoder, FTS5 keeps the low 31 bits.
    let (value, len) = fts5_get_varint(input)?;
    Ok(((value & i32::MAX as u64) as u32, len))
}

/// Decode a position-list varint, advancing the cursor only on success.
pub fn fts5_fast_get_varint32(input: &[u8], cursor: &mut usize) -> DbResult<u32> {
    match input.get(*cursor..) {
        Some([first, ..]) if *first < 0x80 => {
            *cursor += 1;
            Ok(u32::from(*first))
        }
        Some(tail) => {
            let (value, width) = fts5_get_varint32(tail)?;
            *cursor += usize::from(width);
            Ok(value)
        }
        None => Err(DbError::new(
            FTS5_CORRUPT,
            "FTS5 varint offset out of bounds",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn varint32_masks_long_values_and_only_advances_on_success() {
        let bytes = [0x7f, 0x81, 0x00, 0x88, 0x80, 0x80, 0x80, 0x03, 0x80];
        let mut cursor = 0;
        for (value, end) in [(127, 1), (128, 3), (3, 8)] {
            assert_eq!(fts5_fast_get_varint32(&bytes, &mut cursor), Ok(value));
            assert_eq!(cursor, end);
        }
        assert_eq!(
            fts5_fast_get_varint32(&bytes, &mut cursor)
                .unwrap_err()
                .code,
            FTS5_CORRUPT
        );
        assert_eq!(cursor, 8);
        assert_eq!(fts5_get_varint(&[0xff; 9]), Ok((u64::MAX, 9)));
        assert_eq!(fts5_get_varint32(&[0xff; 9]), Ok((i32::MAX as u32, 9)));
    }

    #[test]
    fn exported_fast_varint32_consumes_all_nine_bytes_but_not_the_next_value() {
        let bytes = [0xc0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x81, 0xff, 0x2a];
        let mut cursor = 0;
        assert_eq!(crate::fts5_fast_get_varint32(&bytes, &mut cursor), Ok(511));
        assert_eq!(cursor, 9);
        assert_eq!(crate::fts5_fast_get_varint32(&bytes, &mut cursor), Ok(42));
        assert_eq!(cursor, bytes.len());
    }

    #[test]
    fn exported_fast_varint32_keeps_cursor_on_corruption() {
        let bytes = [0x2a, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80];
        for start in [1, bytes.len(), usize::MAX] {
            let mut cursor = start;
            assert_eq!(
                crate::fts5_fast_get_varint32(&bytes, &mut cursor)
                    .unwrap_err()
                    .code,
                FTS5_CORRUPT
            );
            assert_eq!(cursor, start);
        }
    }

    #[test]
    fn buffer_growth_preserves_bytes_and_rejects_excess_capacity() {
        let mut buffer = Fts5Buffer::default();
        buffer.grow(0).unwrap();
        assert_eq!(buffer.bytes.capacity(), 0);
        buffer.grow(2).unwrap();
        buffer.bytes.extend_from_slice(b"\x00\xff");
        buffer.grow(63).unwrap();
        let capacity = buffer.bytes.capacity();
        assert!(capacity >= 65);
        for size in [i32::MAX as usize, usize::MAX] {
            assert_eq!(buffer.grow(size).unwrap_err().code, ResultCode::NOMEM);
            assert_eq!(buffer.bytes.capacity(), capacity);
            assert_eq!(buffer.bytes, b"\x00\xff");
        }
    }

    #[test]
    fn buffer_aliases_forward_the_same_buffer_arguments_and_error() {
        struct Ops;
        impl Fts5BufferOps for Ops {
            fn append_varint(buffer: &mut Fts5Buffer, value: i64) -> DbResult<()> {
                assert_eq!(buffer.bytes, b"start");
                assert_eq!(value, i64::MIN);
                Err(DbError::new(ResultCode::NOMEM, "buffer provider"))
            }

            fn append_blob(buffer: &mut Fts5Buffer, data: &[u8]) -> DbResult<()> {
                assert_eq!(buffer.bytes, b"start");
                assert_eq!(data, b"\0\xff");
                buffer.bytes.push(1);
                Ok(())
            }

            fn set(buffer: &mut Fts5Buffer, data: &[u8]) -> DbResult<()> {
                assert_eq!(buffer.bytes, b"start\x01");
                assert_eq!(data, b"\xff\0");
                buffer.bytes.push(2);
                Ok(())
            }

            fn zero(buffer: &mut Fts5Buffer) {
                buffer.bytes.push(3);
            }

            fn free(buffer: &mut Fts5Buffer) {
                buffer.bytes.push(4);
            }
        }

        let mut buffer = Fts5Buffer {
            bytes: b"start".to_vec(),
        };
        assert_eq!(
            buffer.append_varint::<Ops>(i64::MIN),
            Err(DbError::new(ResultCode::NOMEM, "buffer provider"))
        );
        buffer.append_blob::<Ops>(b"\0\xff").unwrap();
        buffer.set::<Ops>(b"\xff\0").unwrap();
        buffer.zero::<Ops>();
        buffer.free::<Ops>();
        assert_eq!(buffer.bytes, b"start\x01\x02\x03\x04");
    }

    #[test]
    fn packed_position_masks_each_sign_bit() {
        let position = 0x8000_0014_ffff_ffff_u64 as i64;
        assert_eq!(fts5_pos2column(position), 20);
        assert_eq!(fts5_pos2offset(position), i32::MAX);
    }

    #[test]
    fn empty_postings_are_distinct_from_eof() {
        assert!(!fts5_iter_eof(&Some(Fts5Posting {
            rowid: i64::MIN,
            poslist: &[],
        })));
        assert!(fts5_iter_eof(&None));
    }

    #[test]
    fn colset_size_includes_header_and_eight_byte_padding() {
        assert_eq!(
            [0, 1, 2, 3].map(fts5_colset_size),
            [Some(8), Some(8), Some(16), Some(16)]
        );
        assert_eq!(fts5_colset_size(usize::MAX), None);
    }

    #[test]
    fn memcmp_does_not_read_nonpositive_lengths_or_compare_past_prefix() {
        assert_eq!(fts5_memcmp(&[], &[], i32::MIN), Ok(Ordering::Equal));
        assert_eq!(fts5_memcmp(b"a\0", b"a\xff", 1), Ok(Ordering::Equal));
        assert_eq!(fts5_memcmp(b"\xff", b"\0", 1), Ok(Ordering::Greater));
        assert_eq!(fts5_memcmp(b"a", b"ax", 2).unwrap_err().code, FTS5_CORRUPT);
    }

    struct Echo;

    impl Fts5LegacyTokenizer for Echo {
        fn tokenize(
            &self,
            mode: Fts5TokenizeMode,
            text: &[u8],
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            assert_eq!(mode, Fts5TokenizeMode::QueryPrefix);
            emit(Fts5Token {
                text,
                start: 0,
                end: text.len(),
                flags: 0,
            })
        }
    }

    impl Fts5Tokenizer for Echo {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            assert_eq!(input.locale, Some(b"x\0\xff".as_slice()));
            Fts5LegacyTokenizer::tokenize(self, input.mode, input.text, emit)
        }
    }

    impl Fts5LegacyTokenizerFactory for Echo {
        fn create(&self, _: &[&[u8]]) -> DbResult<Box<dyn Fts5LegacyTokenizer>> {
            Ok(Box::new(Self))
        }
    }

    impl Fts5TokenizerFactory for Echo {
        fn create(&self, _: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> {
            Ok(Box::new(Self))
        }
    }

    #[derive(Default)]
    struct LookupFixture {
        legacy: Vec<(Vec<u8>, Fts5LegacyTokenizerRegistration)>,
        v2: Vec<(Vec<u8>, Fts5TokenizerRegistration)>,
    }

    fn fixture_lookup<'a, T>(entries: &'a [(Vec<u8>, T)], name: Option<&[u8]>) -> DbResult<&'a T> {
        match name {
            None => entries.first(),
            Some(name) => entries.iter().rev().find(|(key, _)| key == name),
        }
        .map(|(_, registration)| registration)
        .ok_or_else(|| DbError::new(ResultCode::ERROR, "tokenizer not found"))
    }

    impl Fts5Api for LookupFixture {
        fn create_tokenizer(
            &mut self,
            name: &[u8],
            registration: Fts5LegacyTokenizerRegistration,
        ) -> DbResult<()> {
            self.legacy.push((name.to_vec(), registration));
            Ok(())
        }

        fn find_tokenizer(
            &self,
            name: Option<&[u8]>,
        ) -> DbResult<&Fts5LegacyTokenizerRegistration> {
            fixture_lookup(&self.legacy, name)
        }

        fn create_function(&mut self, _: &[u8], _: Fts5AuxiliaryRegistration) -> DbResult<()> {
            Err(DbError::new(ResultCode::MISUSE, "tokenizer-only fixture"))
        }

        fn create_tokenizer_v2(
            &mut self,
            name: &[u8],
            registration: Fts5TokenizerRegistration,
        ) -> DbResult<()> {
            self.v2.push((name.to_vec(), registration));
            Ok(())
        }

        fn find_tokenizer_v2(&self, name: Option<&[u8]>) -> DbResult<&Fts5TokenizerRegistration> {
            fixture_lookup(&self.v2, name)
        }
    }

    #[test]
    fn both_lookup_contracts_distinguish_default_from_shadowed_and_empty_names() {
        let mut registry = LookupFixture::default();
        let api: &mut dyn Fts5Api = &mut registry;
        for (name, id) in [(b"tokenizer".as_slice(), 1u8), (b"tokenizer", 2), (b"", 3)] {
            api.create_tokenizer(
                name,
                Fts5Registration {
                    implementation: Box::new(Echo),
                    user_data: Some(Box::new(id)),
                },
            )
            .unwrap();
            api.create_tokenizer_v2(
                name,
                Fts5Registration {
                    implementation: Box::new(Echo),
                    user_data: Some(Box::new(id)),
                },
            )
            .unwrap();
        }

        for (selector, id) in [
            (None, 1u8),
            (Some(b"tokenizer".as_slice()), 2),
            (Some(b""), 3),
        ] {
            let legacy = api.find_tokenizer(selector).unwrap();
            let v2 = api.find_tokenizer_v2(selector).unwrap();
            for data in [&legacy.user_data, &v2.user_data] {
                assert_eq!(data.as_deref().unwrap().downcast_ref::<u8>(), Some(&id));
            }
        }
        assert_eq!(
            api.find_tokenizer(Some(b"missing")).err().unwrap().code,
            ResultCode::ERROR
        );
        assert_eq!(
            api.find_tokenizer_v2(Some(b"missing")).err().unwrap().code,
            ResultCode::ERROR
        );
    }

    #[test]
    fn tokenizer_adapters_preserve_bytes_and_callback_outcomes() {
        for tokenizer in [
            Fts5TokenizerInstance::Legacy(Box::new(Echo)),
            Fts5TokenizerInstance::V2(Box::new(Echo)),
        ] {
            let input = Fts5TokenizeInput {
                mode: Fts5TokenizeMode::QueryPrefix,
                text: b"\xc3\xa9\0",
                locale: Some(b"x\0\xff"),
            };
            assert_eq!(
                tokenizer.tokenize(input, &mut |token| {
                    assert_eq!(token.text, input.text);
                    assert_eq!((token.start, token.end), (0, 3));
                    Ok(ControlFlow::Break(()))
                }),
                Ok(ControlFlow::Break(()))
            );
            let failure = DbError::new(ResultCode(266), "token callback I/O failure");
            assert_eq!(
                tokenizer.tokenize(input, &mut |_| Err(failure.clone())),
                Err(failure)
            );
        }
    }
}
