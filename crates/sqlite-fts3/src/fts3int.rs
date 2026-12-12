//! Shared FTS3/4 format constants and state exchanged by the in-crate modules.
//!
//! Operations declared in the C header live in their defining Rust modules.
//! The shared state does not own the connection or a virtual-table callback host.

use crate::fts3_hash::{Fts3Hash, FTS3_HASH_BINARY};
use crate::fts3_tokenizer::{
    ConfiguredTokenizer, Fts3Registry, TokenizerCursorLease, TokenizerInput, TokenizerRegistry,
};
use core::printf::PrintfArg;
use core::sqliteint::{
    ConflictAction, ConnectionId, DbError, DbResult, Encoding, FunctionContext, FunctionStep,
    FunctionValue, ResultCode, StatementId, Value, VirtualTableId,
};
use std::any::Any;
use std::fmt;
use std::ops::Range;
use std::sync::{Arc, RwLock};

pub use core::sqliteint::{LARGEST_INT64, SMALLEST_INT64};

#[doc(hidden)]
#[macro_export]
macro_rules! __fts3int_bind_peer {
    ($owner:ident, $module:path; $($op:ident $(as $name:ident)? : $signature:ident),+ $(,)?) => {
        use $module as $owner;
        $(
            pub use self::$owner::$op $(as $name)?;
            const _: $crate::fts3int::peer_signatures::$signature = self::$owner::$op;
        )+
    };
}

/// Re-export out-of-line operations and check their signatures when their
/// defining modules are wired. Each owner can be wired independently.
///
/// ```
/// use core::sqliteint::DbResult;
/// use fts3_fts4::fts3int::{Fts3AuxRegistry, Fts3SharedRegistry};
/// mod peer {
///     use super::*;
///     pub fn fts3_init_aux(registry: &mut dyn Fts3AuxRegistry, wrapper: Fts3SharedRegistry) -> DbResult<()> {
///         registry.register_aux_module(wrapper)
///     }
/// }
/// fts3_fts4::fts3int_peer_exports!(aux => crate::peer);
/// # fn main() {}
/// ```
///
/// ```compile_fail,E0308
/// use fts3_fts4::fts3int::{Fts3AuxRegistry, Fts3SharedRegistry};
/// mod peer {
///     use super::*;
///     pub fn fts3_init_aux(registry: &mut dyn Fts3AuxRegistry, wrapper: Fts3SharedRegistry) {
///         let _ = registry.register_aux_module(wrapper);
///     }
/// }
/// // Registering the module must return its result code, not discard it.
/// fts3_fts4::fts3int_peer_exports!(aux => crate::peer);
/// # fn main() {}
/// ```
#[macro_export]
macro_rules! fts3int_peer_exports {
    (write => $module:path) => {
        $crate::__fts3int_bind_peer!(fts3_write_owner, $module;
            fts3_all_segdirs: AllSegdirs,
            fts3_cache_deferred_doclists: CacheDeferredDoclists,
            fts3_defer_token: DeferToken,
            fts3_deferred_token_list: DeferredTokenList,
            fts3_free_deferred_doclists: FreeDeferredDoclists,
            fts3_free_deferred_tokens: FreeDeferredTokens,
            fts3_incrmerge: Incrmerge,
            fts3_integrity_check: IntegrityCheck,
            fts3_max_level: MaxLevel,
            fts3_msr_incr_next: MsrIncrNext,
            fts3_msr_incr_restart: MsrIncrRestart,
            fts3_msr_incr_start: MsrIncrStart,
            fts3_msr_ovfl: MsrOvfl,
            fts3_optimize: Optimize,
            fts3_pending_terms_clear: PendingTermsClear,
            fts3_pending_terms_flush: PendingTermsFlush,
            fts3_prepare_stmt: PrepareStmt,
            fts3_read_block: ReadBlock,
            fts3_seg_reader_finish: SegReaderFinish,
            fts3_seg_reader_free: SegReaderFree,
            fts3_seg_reader_new: SegReaderNew,
            fts3_seg_reader_pending: SegReaderPending,
            fts3_seg_reader_start: SegReaderStart,
            fts3_seg_reader_step: SegReaderStep,
            fts3_segments_close: SegmentsClose,
            fts3_select_docsize: SelectDocsize,
            fts3_select_doctotal: SelectDoctotal,
            fts3_update_method: UpdateMethod,
        );
    };
    (main => $module:path) => {
        $crate::__fts3int_bind_peer!(fts3_main_owner, $module;
            fts3_create_hash_function: CreateHashFunction,
            fts3_create_stat_table: CreateStatTable,
            fts3_dequote: Dequote,
            fts3_doclist_prev: DoclistPrev,
            fts3_err_msg: ErrMsg,
            fts3_eval_phrase_cleanup: EvalPhraseCleanup,
            fts3_eval_phrase_poslist: EvalPhrasePoslist,
            fts3_eval_phrase_stats: EvalPhraseStats,
            fts3_eval_test_deferred: EvalTestDeferred,
            fts3_first_filter: FirstFilter,
            fts3_get_varint: GetVarint,
            fts3_get_varint32 as fts3_decode_varint32: GetVarint32,
            fts3_get_varint_bounded: GetVarintBounded,
            fts3_get_varint_u: GetVarintU,
            fts3_msr_cancel: MsrCancel,
            fts3_put_varint: PutVarint,
            fts3_read_int: ReadInt,
            fts3_seg_reader_cursor: SegReaderCursor,
            fts3_varint_len: VarintLen,
        );
    };
    (snippet => $module:path) => {
        $crate::__fts3int_bind_peer!(fts3_snippet_owner, $module;
            fts3_expr_iterate: ExprIterate,
            fts3_matchinfo: EvalMatchinfo,
            fts3_mi_buffer_free: MIBufferFree,
            fts3_offsets: EvalOffsets,
            fts3_snippet: EvalSnippet,
        );
    };
    (expr => $module:path) => {
        $crate::__fts3int_bind_peer!(fts3_expr_owner, $module;
            fts3_expr_free: ExprFree,
            fts3_expr_parse: ExprParse,
            fts3_malloc_zero: MallocZero,
            fts3_open_tokenizer: OpenTokenizer,
        );
    };
    (aux => $module:path) => {
        $crate::__fts3int_bind_peer!(fts3_aux_owner, $module; fts3_init_aux: InitAux);
    };
    (unicode => $module:path) => {
        $crate::__fts3int_bind_peer!(fts3_unicode_owner, $module;
            fts_unicode_fold: UnicodeFold,
            fts_unicode_is_alnum: UnicodeIsAlnum,
            fts_unicode_is_diacritic: UnicodeIsDiacritic,
        );
    };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrepareLifetime {
    Transient,
    Persistent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrepareVtabs {
    Forbid,
    Allow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fts3Step {
    Row,
    Done,
}

/// SQL operations scoped to a virtual-table callback in the caller's transaction.
pub trait Fts3SqlHost {
    fn prepare_from_ddl(
        &mut self,
        sql: &[u8],
        lifetime: PrepareLifetime,
        vtabs: PrepareVtabs,
    ) -> DbResult<StatementId>;
    fn bind(&mut self, statement: StatementId, parameter: i32, value: Value) -> DbResult<()>;
    fn step(&mut self, statement: StatementId) -> DbResult<Fts3Step>;
    fn column(&self, statement: StatementId, column: i32) -> DbResult<FunctionValue<'_>>;
    fn reset(&mut self, statement: StatementId) -> DbResult<()>;
    fn finalize(&mut self, statement: StatementId) -> DbResult<()>;
    /// Read the caller connection's last-insert rowid without executing SQL.
    fn last_insert_rowid(&self) -> i64;
    fn open_read_blob(
        &mut self,
        database: &[u8],
        table: &[u8],
        column: &[u8],
        rowid: i64,
    ) -> DbResult<SegmentBlobId>;
    fn reopen_blob(&mut self, blob: SegmentBlobId, rowid: i64) -> DbResult<()>;
    fn blob_len(&self, blob: SegmentBlobId) -> DbResult<usize>;
    fn read_blob(&mut self, blob: SegmentBlobId, offset: usize, output: &mut [u8]) -> DbResult<()>;
    fn close_read_blob(&mut self, blob: SegmentBlobId);
}

pub type Fts3SharedRegistry = Arc<RwLock<Fts3HashWrapper>>;

pub trait Fts3AuxRegistry {
    fn register_aux_module(&mut self, wrapper: Fts3SharedRegistry) -> DbResult<()>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fts3BlockRead {
    LengthOnly,
    Full,
    Chunked,
}

#[derive(Debug)]
pub struct Fts3Block {
    pub len: usize,
    pub bytes: Option<Vec<u8>>,
    /// Bytes loaded so far, if fewer than `len`; excludes padding.
    pub partial_len: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fts3OptimizeOutcome {
    Optimized,
    AlreadyOptimal,
}

/// Safe signatures for declarations whose bodies are owned by other tasks.
pub mod peer_signatures {
    use super::*;

    // fts3_write.c
    pub type UpdateMethod = fn(
        host: &mut dyn Fts3SqlHost,
        table: &mut Fts3Table,
        conflict: ConflictAction,
        args: &[FunctionValue<'_>],
    ) -> DbResult<Option<i64>>;
    pub type PendingTermsFlush = fn(&mut dyn Fts3SqlHost, &mut Fts3Table) -> DbResult<()>;
    pub type PendingTermsClear = fn(&mut Fts3Table);
    pub type Optimize = fn(&mut dyn Fts3SqlHost, &mut Fts3Table) -> DbResult<Fts3OptimizeOutcome>;
    pub type SegReaderNew = fn(
        index: i32,
        lookup: bool,
        first_leaf: i64,
        last_leaf: i64,
        last_block: i64,
        root: &[u8],
    ) -> DbResult<Fts3SegReader>;
    pub type SegReaderPending = fn(
        table: &Fts3Table,
        index: i32,
        term: &[u8],
        prefix: bool,
    ) -> DbResult<Option<Fts3SegReader>>;
    pub type SegReaderFree = fn(Fts3SegReader);
    pub type AllSegdirs = fn(
        host: &mut dyn Fts3SqlHost,
        table: &mut Fts3Table,
        language_id: i32,
        index: i32,
        level: i32,
    ) -> DbResult<StatementId>;
    pub type ReadBlock = fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        block_id: i64,
        mode: Fts3BlockRead,
    ) -> DbResult<Fts3Block>;
    pub type SelectDoctotal = fn(&mut dyn Fts3SqlHost, &mut Fts3Table) -> DbResult<StatementId>;
    pub type SelectDocsize =
        fn(&mut dyn Fts3SqlHost, &mut Fts3Table, docid: i64) -> DbResult<StatementId>;
    pub type FreeDeferredTokens = fn(&mut Fts3Cursor);
    pub type DeferToken =
        fn(&mut Fts3Cursor, phrase: Fts3ExprId, token_index: usize, column: i32) -> DbResult<()>;
    pub type CacheDeferredDoclists =
        fn(&mut dyn Fts3SqlHost, &Fts3Table, &mut Fts3Cursor) -> DbResult<()>;
    pub type FreeDeferredDoclists = fn(&mut Fts3Cursor);
    pub type DeferredTokenList = fn(&Fts3DeferredToken) -> DbResult<Option<Vec<u8>>>;
    pub type SegmentsClose = fn(&mut dyn Fts3SqlHost, &mut Fts3Table);
    pub type MaxLevel = fn(&mut dyn Fts3SqlHost, &mut Fts3Table) -> DbResult<i32>;
    pub type SegReaderStart = fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3MultiSegReader,
        Fts3SegFilter,
    ) -> DbResult<()>;
    pub type SegReaderStep =
        fn(&mut dyn Fts3SqlHost, &mut Fts3Table, &mut Fts3MultiSegReader) -> DbResult<Fts3Step>;
    pub type SegReaderFinish = fn(&mut Fts3MultiSegReader);
    pub type Incrmerge = fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        page_budget: i32,
        min_segments: i32,
    ) -> DbResult<()>;
    pub type PrepareStmt = fn(
        &mut dyn Fts3SqlHost,
        &Fts3Table,
        sql: &[u8],
        lifetime: PrepareLifetime,
        vtabs: PrepareVtabs,
    ) -> DbResult<StatementId>;
    pub type MsrIncrStart = fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3MultiSegReader,
        column: i32,
        term: &[u8],
    ) -> DbResult<()>;
    pub type MsrIncrNext = for<'a> fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &'a mut Fts3MultiSegReader,
    ) -> DbResult<Option<(i64, &'a [u8])>>;
    pub type MsrOvfl = fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3Cursor,
        &mut Fts3MultiSegReader,
    ) -> DbResult<i32>;
    pub type MsrIncrRestart = fn(&mut Fts3MultiSegReader) -> DbResult<()>;
    pub type IntegrityCheck = fn(&mut dyn Fts3SqlHost, &mut Fts3Table) -> DbResult<bool>;

    // fts3.c
    pub type SegReaderCursor = fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        Fts3SegReaderRequest<'_>,
        &mut Fts3MultiSegReader,
    ) -> DbResult<()>;
    pub type ErrMsg =
        fn(&mut Option<Vec<u8>>, format: &[u8], args: &[PrintfArg<'_>]) -> DbResult<()>;
    pub type PutVarint = fn(&mut [u8], i64) -> DbResult<usize>;
    pub type GetVarint = fn(&[u8]) -> DbResult<(i64, usize)>;
    pub type GetVarintU = fn(&[u8]) -> DbResult<(u64, usize)>;
    pub type GetVarintBounded = fn(&[u8]) -> (i64, usize);
    pub type GetVarint32 = fn(&[u8]) -> DbResult<(i32, usize)>;
    pub type VarintLen = fn(u64) -> usize;
    pub type Dequote = fn(&mut Vec<u8>);
    pub type DoclistPrev = fn(
        descending: bool,
        doclist: &[u8],
        offset: &mut Option<usize>,
        docid: &mut i64,
    ) -> DbResult<Option<usize>>;
    pub type EvalPhraseStats = fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3Cursor,
        phrase: Fts3ExprId,
        stats: &mut [u32],
    ) -> DbResult<()>;
    pub type FirstFilter = fn(delta: i64, positions: &[u8], output: &mut [u8]) -> DbResult<usize>;
    pub type CreateStatTable = fn(&mut dyn Fts3SqlHost, &mut Fts3Table) -> DbResult<()>;
    /// `true` if the candidate row fails deferred-token or NEAR matching.
    pub type EvalTestDeferred =
        fn(&mut dyn Fts3SqlHost, &mut Fts3Table, &mut Fts3Cursor) -> DbResult<bool>;
    pub type ReadInt = fn(&[u8]) -> Option<(i32, usize)>;
    pub type CreateHashFunction = fn(
        &mut dyn Fts3Registry,
        name: &[u8],
        arity: i16,
        encoding: Encoding,
        flags: u32,
        Fts3SharedRegistry,
        FunctionStep,
    ) -> DbResult<()>;
    pub type EvalPhraseCleanup = fn(&mut Fts3Phrase);
    pub type EvalPhrasePoslist = for<'a> fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &'a mut Fts3Cursor,
        phrase: Fts3ExprId,
        column: i32,
    ) -> DbResult<Option<&'a [u8]>>;
    pub type EvalPhrasePositionSnapshot = fn(
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3Cursor,
        Fts3ExprId,
        i32,
    ) -> DbResult<Option<PositionSnapshot>>;
    pub type MsrCancel =
        fn(&mut dyn Fts3SqlHost, &mut Fts3Table, &mut Fts3Cursor, Fts3ExprId) -> DbResult<()>;

    // fts3_snippet.c
    pub type Offsets =
        fn(&mut dyn FunctionContext, &mut dyn Fts3SqlHost, &mut Fts3Table, &mut Fts3Cursor);
    pub type Snippet = fn(
        &mut dyn FunctionContext,
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3Cursor,
        Fts3SnippetOptions<'_>,
    );
    pub type Matchinfo = fn(
        &mut dyn FunctionContext,
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3Cursor,
        format: Option<&[u8]>,
    );
    pub type EvalOffsets = fn(
        &crate::fts3_snippet::Fts3SnippetEvaluator,
        &mut dyn FunctionContext,
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3Cursor,
    );
    pub type EvalSnippet = fn(
        &crate::fts3_snippet::Fts3SnippetEvaluator,
        &mut dyn FunctionContext,
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3Cursor,
        Fts3SnippetOptions<'_>,
    );
    pub type EvalMatchinfo = fn(
        &crate::fts3_snippet::Fts3SnippetEvaluator,
        &mut dyn FunctionContext,
        &mut dyn Fts3SqlHost,
        &mut Fts3Table,
        &mut Fts3Cursor,
        Option<&[u8]>,
    );
    pub type MIBufferFree = fn(MatchinfoBuffer);
    pub type ExprIterate = fn(
        &mut Fts3ExprTree,
        root: Fts3ExprId,
        visit: &mut dyn FnMut(&mut Fts3Expr, usize) -> DbResult<()>,
    ) -> DbResult<()>;

    // fts3_expr.c
    pub type ExprParse = fn(
        &ConfiguredTokenizer,
        language_id: i32,
        columns: &[Vec<u8>],
        fts4: bool,
        default_column: i32,
        query: &[u8],
    ) -> DbResult<Option<Fts3ExprTree>>;
    pub type ExprFree = fn(Fts3ExprTree);
    pub type MallocZero = fn(usize) -> DbResult<Vec<u8>>;
    pub type OpenTokenizer = fn(
        &ConfiguredTokenizer,
        language_id: i32,
        TokenizerInput,
    ) -> DbResult<TokenizerCursorLease>;

    // fts3_aux.c and fts3_unicode2.c
    pub type InitAux = fn(&mut dyn Fts3AuxRegistry, Fts3SharedRegistry) -> DbResult<()>;
    pub type UnicodeFold = fn(codepoint: i32, remove_diacritics: i32) -> i32;
    pub type UnicodeIsAlNum = fn(i32) -> bool;
    pub type UnicodeIsDiacritic = fn(i32) -> bool;
}

pub const SQLITE_FTS3_MAX_EXPR_DEPTH: usize = 12;
pub const FTS3_MERGE_COUNT: usize = 16;
pub const FTS3_MAX_PENDING_DATA: i64 = 1024 * 1024;
pub const FTS3_VARINT_MAX: usize = 10;
pub const FTS3_BUFFER_PADDING: usize = 8;
pub const FTS3_SEGDIR_MAXLEVEL: i32 = 1024;
pub const FTS3_SEGDIR_MAXLEVEL_STR: &str = "1024";
pub const POS_COLUMN: u8 = 1;
pub const POS_END: u8 = 0;
pub const FTS_CORRUPT_VTAB: ResultCode = ResultCode(ResultCode::CORRUPT.0 | (1 << 8));

pub const FTS3_EVAL_FILTER: i32 = 0;
pub const FTS3_EVAL_NEXT: i32 = 1;
pub const FTS3_EVAL_MATCHINFO: i32 = 2;

pub const FTS3_FULLSCAN_SEARCH: i16 = 0;
pub const FTS3_DOCID_SEARCH: i16 = 1;
pub const FTS3_FULLTEXT_SEARCH: i16 = 2;
pub const FTS3_HAVE_LANGID: i32 = 0x0001_0000;
pub const FTS3_HAVE_DOCID_GE: i32 = 0x0002_0000;
pub const FTS3_HAVE_DOCID_LE: i32 = 0x0004_0000;

pub const FTS3_SEGCURSOR_PENDING: i32 = -1;
pub const FTS3_SEGCURSOR_ALL: i32 = -2;
pub const FTS3_SEGMENT_REQUIRE_POS: u32 = 0x01;
pub const FTS3_SEGMENT_IGNORE_EMPTY: u32 = 0x02;
pub const FTS3_SEGMENT_COLUMN_FILTER: u32 = 0x04;
pub const FTS3_SEGMENT_PREFIX: u32 = 0x08;
pub const FTS3_SEGMENT_SCAN: u32 = 0x10;
pub const FTS3_SEGMENT_FIRST: u32 = 0x20;

/// Header's single-byte fast path; the multi-byte decoder is owned by fts3.c's task.
pub fn fts3_get_varint32(
    bytes: &[u8],
    decode: impl FnOnce(&[u8]) -> DbResult<(i32, usize)>,
) -> DbResult<(i32, usize)> {
    match bytes.first() {
        Some(&byte) if byte < 0x80 => Ok((i32::from(byte), 1)),
        Some(_) => decode(bytes),
        None => Err(DbError::new(FTS_CORRUPT_VTAB, "truncated FTS3 varint")),
    }
}

pub struct Fts3HashWrapper {
    pub tokenizers: Arc<TokenizerRegistry>,
    // Store in connect order and traverse backwards to find the newest table.
    tables: Vec<VirtualTableId>,
}

impl Fts3HashWrapper {
    pub fn new(tokenizers: Arc<TokenizerRegistry>) -> Self {
        Self {
            tokenizers,
            tables: Vec::new(),
        }
    }

    pub fn connect_table(&mut self, table: VirtualTableId) -> DbResult<()> {
        self.tables.try_reserve(1)?;
        self.tables.push(table);
        Ok(())
    }

    pub fn disconnect_table(&mut self, table: VirtualTableId) {
        if let Some(index) = self.tables.iter().rposition(|id| *id == table) {
            self.tables.remove(index);
        }
    }

    pub fn connected_tables(&self) -> impl ExactSizeIterator<Item = VirtualTableId> + '_ {
        self.tables.iter().rev().copied()
    }
}

// Keep forward-declared payloads owned and droppable without defining their
// layouts here. The defining module is the only one that can name its state.
macro_rules! owner_handle {
    ($(#[$meta:meta])* $name:ident) => {
        $(#[$meta])*
        pub struct $name(Box<dyn Any + Send>);

        impl $name {
            pub fn new<T: Any + Send>(state: T) -> Self {
                Self(Box::new(state))
            }

            pub fn state<T: Any>(&self) -> Option<&T> {
                self.0.downcast_ref()
            }

            pub fn state_mut<T: Any>(&mut self) -> Option<&mut T> {
                self.0.downcast_mut()
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.debug_struct(stringify!($name)).finish_non_exhaustive()
            }
        }
    };
}

owner_handle!(
    /// An owned pending-term payload defined by the write module.
    Fts3PendingList
);
owner_handle!(
    /// Deferred token state owned by the write module.
    Fts3DeferredToken
);
owner_handle!(
    /// Segment iterator state owned by the write module.
    Fts3SegReader
);
owner_handle!(
    /// Matchinfo storage owned by the snippet module.
    MatchinfoBuffer
);

#[derive(Debug)]
pub struct Fts3Index {
    pub prefix_len: usize,
    pub pending: Fts3Hash<'static, Fts3PendingList>,
}

impl Fts3Index {
    pub const fn new(prefix_len: usize) -> Self {
        Self {
            prefix_len,
            pending: Fts3Hash::new(FTS3_HASH_BINARY),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(u8)]
pub enum StatTable {
    Absent = 0,
    Present = 1,
    #[default]
    Unknown = 2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SegmentBlobId(pub u64);

pub struct Fts3Table {
    pub connection: ConnectionId,
    pub handle: VirtualTableId,
    pub database: Vec<u8>,
    pub name: Vec<u8>,
    pub columns: Vec<Vec<u8>>,
    pub not_indexed: Vec<bool>,
    pub tokenizer: ConfiguredTokenizer,
    pub content_table: Option<Vec<u8>>,
    pub language_id_column: Option<Vec<u8>>,
    pub auto_incremental_merge: i32,
    pub leaf_blocks_added: u32,
    pub content_lock_depth: u32,
    pub writes: u64,
    pub statements: [Option<StatementId>; 40],
    pub seek_statement: Option<StatementId>,
    pub read_expr_list: Vec<u8>,
    pub write_expr_list: Vec<u8>,
    pub node_size: i32,
    pub fts4: bool,
    pub stat_table: StatTable,
    pub has_docsize: bool,
    pub descending_index: bool,
    pub ignore_savepoint: bool,
    pub page_size: i32,
    pub segments_table: Vec<u8>,
    pub open_segments_blob: Option<SegmentBlobId>,
    pub savepoint: i32,
    pub indexes: Vec<Fts3Index>,
    pub max_pending_data: i64,
    pub pending_data: i64,
    pub previous_docid: i64,
    pub previous_language_id: i32,
    pub previous_delete: bool,
}

impl Fts3Table {
    pub const fn merge_count(&self) -> usize {
        FTS3_MERGE_COUNT
    }
}

pub struct Fts3Cursor {
    pub table: VirtualTableId,
    pub search: i16,
    pub eof: bool,
    pub require_seek: bool,
    pub(crate) content_row: bool,
    pub using_seek_statement: bool,
    pub statement: Option<StatementId>,
    pub expression: Option<Fts3ExprTree>,
    pub language_id: i32,
    pub phrase_count: usize,
    pub deferred: Vec<Fts3DeferredToken>,
    pub previous_id: i64,
    pub writes_at_filter: u64,
    pub next_id: Option<usize>,
    pub doclist: Vec<u8>,
    pub descending: bool,
    pub eval_mode: i32,
    pub average_row_pages: i32,
    pub document_count: i64,
    pub min_docid: i64,
    pub max_docid: i64,
    pub matchinfo_needed: bool,
    pub matchinfo: Option<MatchinfoBuffer>,
}

impl Fts3Cursor {
    pub fn new(table: VirtualTableId) -> Self {
        Self {
            table,
            search: FTS3_FULLSCAN_SEARCH,
            eof: false,
            require_seek: false,
            content_row: false,
            using_seek_statement: false,
            statement: None,
            expression: None,
            language_id: 0,
            phrase_count: 0,
            deferred: Vec::new(),
            previous_id: 0,
            writes_at_filter: 0,
            next_id: None,
            doclist: Vec::new(),
            descending: false,
            eval_mode: FTS3_EVAL_FILTER,
            average_row_pages: 0,
            document_count: 0,
            min_docid: 0,
            max_docid: 0,
            matchinfo_needed: false,
            matchinfo: None,
        }
    }
}

#[derive(Debug)]
pub enum PositionList {
    InDoclist(Range<usize>),
    Owned(Arc<Vec<u8>>),
    InSegment {
        bytes: Arc<Vec<u8>>,
        source: SegmentPosition,
    },
}

#[derive(Debug)]
pub struct SegmentPosition {
    pub(crate) age: i32,
    pub(crate) range: Range<usize>,
}

/// A column's encoded positions, kept alive independently of evaluator restarts.
pub struct PositionSnapshot {
    bytes: Arc<Vec<u8>>,
    range: Range<usize>,
}

pub(crate) type PositionBacking<'a> = (&'a Arc<Vec<u8>>, Range<usize>);

impl PositionSnapshot {
    pub(crate) fn new(bytes: &Arc<Vec<u8>>, range: Range<usize>) -> Self {
        Self {
            bytes: Arc::clone(bytes),
            range,
        }
    }

    pub(crate) fn remaining(&self) -> &[u8] {
        &self.bytes[self.range.clone()]
    }

    pub(crate) fn advance(&mut self, len: usize) {
        self.range.start += len;
    }
}

#[derive(Debug, Default)]
pub struct Fts3Doclist {
    pub bytes: Arc<Vec<u8>>,
    pub next_docid: Option<usize>,
    pub docid: i64,
    pub positions: Option<PositionList>,
}

impl Fts3Doclist {
    pub fn positions(&self) -> DbResult<Option<&[u8]>> {
        self.position_backing(self.positions.as_ref())
            .map(|backing| backing.map(|(bytes, range)| &bytes[range]))
    }

    pub(crate) fn position_backing<'a>(
        &'a self,
        positions: Option<&'a PositionList>,
    ) -> DbResult<Option<PositionBacking<'a>>> {
        match positions {
            None => Ok(None),
            Some(PositionList::Owned(bytes) | PositionList::InSegment { bytes, .. }) => {
                Ok(Some((bytes, 0..bytes.len())))
            }
            Some(PositionList::InDoclist(range)) => {
                if self.bytes.get(range.clone()).is_some() {
                    Ok(Some((&self.bytes, range.clone())))
                } else {
                    Err(DbError::new(
                        FTS_CORRUPT_VTAB,
                        "invalid FTS3 position list range",
                    ))
                }
            }
        }
    }
}

#[derive(Debug)]
pub struct Fts3PhraseToken {
    pub text: Vec<u8>,
    pub prefix: bool,
    pub first: bool,
    pub deferred: Option<usize>,
    pub segments: Option<Fts3MultiSegReader>,
}

#[derive(Debug, Default)]
pub struct Fts3Phrase {
    pub doclist: Fts3Doclist,
    pub incremental: bool,
    pub doclist_token: Option<usize>,
    pub or_positions: Option<PositionList>,
    pub or_docid: i64,
    pub column: i32,
    pub tokens: Vec<Fts3PhraseToken>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, PartialOrd, Ord)]
#[repr(i32)]
pub enum Fts3Query {
    Near = 1,
    Not = 2,
    And = 3,
    Or = 4,
    Phrase = 5,
}

pub const FTSQUERY_NEAR: Fts3Query = Fts3Query::Near;
pub const FTSQUERY_NOT: Fts3Query = Fts3Query::Not;
pub const FTSQUERY_AND: Fts3Query = Fts3Query::And;
pub const FTSQUERY_OR: Fts3Query = Fts3Query::Or;
pub const FTSQUERY_PHRASE: Fts3Query = Fts3Query::Phrase;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct Fts3ExprId(pub usize);

#[derive(Debug)]
pub struct Fts3Expr {
    pub query: Fts3Query,
    pub near_distance: i32,
    pub parent: Option<Fts3ExprId>,
    pub left: Option<Fts3ExprId>,
    pub right: Option<Fts3ExprId>,
    pub phrase: Option<Fts3Phrase>,
    pub docid: i64,
    pub eof: bool,
    pub started: bool,
    pub entirely_deferred: bool,
    pub phrase_index: Option<usize>,
    pub matchinfo: Vec<u32>,
}

#[derive(Debug)]
pub struct Fts3ExprTree {
    pub root: Fts3ExprId,
    pub nodes: Vec<Fts3Expr>,
}

#[derive(Clone, Copy)]
pub struct Fts3SnippetOptions<'a> {
    pub start: &'a [u8],
    pub end: &'a [u8],
    pub ellipsis: &'a [u8],
    pub column: i32,
    pub token_count: i32,
}

#[derive(Clone, Copy)]
pub struct Fts3SegReaderRequest<'a> {
    pub language_id: i32,
    pub index: i32,
    pub level: i32,
    pub term: Option<&'a [u8]>,
    pub prefix: bool,
    pub scan: bool,
}

#[derive(Debug)]
pub struct Fts3SegFilter {
    pub term: Option<Vec<u8>>,
    pub column: i32,
    pub flags: u32,
}

#[derive(Debug)]
pub struct Fts3MultiSegReader {
    pub segments: Vec<Fts3SegReader>,
    pub advance_count: usize,
    pub filter: Option<Fts3SegFilter>,
    pub buffer: Vec<u8>,
    pub column_filter: i32,
    pub restart: bool,
    pub cost: i32,
    pub lookup: bool,
    pub term: Vec<u8>,
    pub doclist: Vec<u8>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn snippet_peer_exports_bind_to_live_evaluator_functions() {
        mod exports {
            crate::fts3int_peer_exports!(snippet => crate::fts3_snippet);
        }
        let _: peer_signatures::EvalMatchinfo = exports::fts3_matchinfo;
        let _: peer_signatures::EvalOffsets = exports::fts3_offsets;
        let _: peer_signatures::EvalSnippet = exports::fts3_snippet;
        let _: peer_signatures::ExprIterate = exports::fts3_expr_iterate;
        let _: peer_signatures::MIBufferFree = exports::fts3_mi_buffer_free;
    }

    #[test]
    fn varint_fast_path_only_calls_peer_decoder_for_continuation_bytes() {
        assert_eq!(
            fts3_get_varint32(&[127, 0xff], |_| panic!("unexpected decoder")).unwrap(),
            (127, 1)
        );
        let input = [0x80, 1];
        assert_eq!(
            fts3_get_varint32(&input, |bytes| {
                assert_eq!(bytes, input);
                Ok((128, 2))
            })
            .unwrap(),
            (128, 2)
        );
        assert_eq!(
            fts3_get_varint32(&[], |_| panic!("unexpected decoder"))
                .unwrap_err()
                .code,
            FTS_CORRUPT_VTAB
        );
    }

    #[test]
    fn position_lists_report_invalid_segment_ranges() {
        let mut list = Fts3Doclist {
            bytes: Arc::new(vec![5, 2, 0]),
            positions: Some(PositionList::InDoclist(1..3)),
            ..Fts3Doclist::default()
        };
        assert_eq!(list.positions().unwrap(), Some(&[2, 0][..]));
        list.positions = Some(PositionList::InDoclist(1..4));
        assert_eq!(list.positions().unwrap_err().code, FTS_CORRUPT_VTAB);
        list.positions = Some(PositionList::Owned(Arc::new(vec![4, 0])));
        assert_eq!(list.positions().unwrap(), Some(&[4, 0][..]));
    }
}
