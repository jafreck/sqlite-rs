use core::sqliteint::{DbError, DbResult, FunctionContext, FunctionValue, ResultCode, SqlHost};
use std::ops::ControlFlow;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Fts5Content {
    Normal = 0,
    None = 1,
    External = 2,
    Unindexed = 3,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Fts5Detail {
    Full = 0,
    None = 1,
    Columns = 2,
}

#[derive(Debug)]
pub struct Fts5Column {
    pub name: Vec<u8>,
    pub unindexed: bool,
}

#[derive(Debug)]
pub struct Fts5Config {
    pub database: Vec<u8>,
    pub table: Vec<u8>,
    pub columns: Vec<Fts5Column>,
    pub prefix_indexes: Vec<usize>,
    pub content: Fts5Content,
    pub content_table: Option<Vec<u8>>,
    pub content_rowid: Option<Vec<u8>>,
    pub content_expressions: Vec<u8>,
    pub contentless_delete: bool,
    pub column_size: bool,
    pub token_data: bool,
    pub locale: bool,
    pub detail: Fts5Detail,
    /// The tokenizer name (if specified), followed by its constructor arguments.
    pub tokenizer_args: Vec<Vec<u8>>,
    pub settings: Fts5Settings,
}

impl Fts5Config {
    pub fn new(database: Vec<u8>, table: Vec<u8>) -> Self {
        Self {
            database,
            table,
            columns: Vec::new(),
            prefix_indexes: Vec::new(),
            content: Fts5Content::Normal,
            content_table: None,
            content_rowid: None,
            content_expressions: Vec::new(),
            contentless_delete: false,
            column_size: true,
            token_data: false,
            locale: false,
            detail: Fts5Detail::Full,
            tokenizer_args: Vec::new(),
            settings: Fts5Settings::default(),
        }
    }

    pub fn content_rowid(&self) -> &[u8] {
        self.content_rowid.as_deref().unwrap_or(b"rowid")
    }
}

/// Mutable settings loaded from the `%_config` shadow table.
#[derive(Debug)]
pub struct Fts5Settings {
    pub version: Option<u32>,
    pub cookie: i32,
    /// `None` invalidates the cached configuration and requires a reload.
    pub page_size: Option<usize>,
    pub automerge: u32,
    pub crisis_merge: u32,
    pub user_merge: u32,
    pub hash_size: usize,
    pub delete_merge: u32,
    pub rank: Option<(Vec<u8>, Vec<u8>)>,
    pub secure_delete: bool,
    pub inst_token: bool,
}

impl Fts5Settings {
    pub const DEFAULT_PAGE_SIZE: usize = 4050;
}

impl Default for Fts5Settings {
    fn default() -> Self {
        Self {
            version: None,
            cookie: -1,
            page_size: None,
            automerge: 4,
            crisis_merge: 16,
            user_merge: 4,
            hash_size: 1024 * 1024,
            delete_merge: 10,
            rank: None,
            secure_delete: false,
            inst_token: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(i32)]
pub enum Fts5TokenizeMode {
    Query = 0x01,
    QueryPrefix = 0x03,
    Document = 0x04,
    Auxiliary = 0x08,
}

#[derive(Debug, Clone, Copy)]
pub struct Fts5TokenizeInput<'a> {
    pub mode: Fts5TokenizeMode,
    pub text: &'a [u8],
    pub locale: Option<&'a [u8]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fts5Token<'a> {
    pub text: &'a [u8],
    /// Byte offsets into the original input, with an exclusive end.
    pub start: usize,
    pub end: usize,
    pub flags: i32,
}

impl Fts5Token<'_> {
    pub const COLOCATED: i32 = 0x01;
}

/// `Break(())` is the callback's request to stop (`SQLITE_DONE`).
pub type Fts5TokenCallback<'a> = dyn FnMut(Fts5Token<'_>) -> DbResult<ControlFlow<()>> + 'a;

/// A table retains its tokenizer across calls. Connection admission serializes
/// those calls, but successive calls may come from different threads.
pub trait Fts5Tokenizer: Send {
    /// Emit tokens synchronously in input order. Stop on `Break` or error;
    /// preserve the original error. The adapter may handle `Break` locally
    /// or return it to match the tokenizer's native `SQLITE_DONE` behavior.
    fn tokenize(
        &self,
        input: Fts5TokenizeInput<'_>,
        emit: &mut Fts5TokenCallback<'_>,
    ) -> DbResult<ControlFlow<()>>;
}

pub trait Fts5TokenizerFactory {
    fn create(&self, args: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>>;
}

/// A registered auxiliary function borrows the FTS5 cursor and the live SQL
/// context for one call. It reports its SQL result or error through that context.
pub trait Fts5Auxiliary<Context: ?Sized> {
    fn call(
        &self,
        cursor: &mut Context,
        sql_context: &mut dyn FunctionContext,
        args: &[FunctionValue<'_>],
    );
}

/// Current index row viewed by expression and vocabulary iterators. `None`
/// from an iterator denotes EOF; an empty position list is not EOF.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fts5Posting<'a> {
    pub rowid: i64,
    pub poslist: &'a [u8],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Fts5Plan {
    Match = 1,
    Source = 2,
    Special = 3,
    SortedMatch = 4,
    Scan = 5,
    Rowid = 6,
}

#[derive(Debug, Default)]
pub struct Fts5CursorState {
    pub plan: Option<Fts5Plan>,
    pub needs_reseek: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fts5TransactionOp {
    Begin,
    Sync,
    Commit,
    Rollback,
    Savepoint {
        index: i32,
        /// An enclosing virtual-table call is already reporting errors.
        error_scope_active: bool,
    },
    Release(i32),
    RollbackTo(i32),
}

/// Document storage owns its statement cache; the table owns the index once.
pub trait Fts5StorageHooks<Index> {
    fn reset(
        &mut self,
        index: &mut Index,
        config: &mut Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()>;
    /// Flush document totals and the index. The dispatcher restores last rowid.
    fn sync(
        &mut self,
        index: &mut Index,
        config: &mut Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()>;
    fn rollback(
        &mut self,
        index: &mut Index,
        config: &mut Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()>;
}

pub struct Fts5Table<Index, Storage> {
    pub config: Fts5Config,
    pub index: Index,
    pub storage: Storage,
    pub(crate) identity: std::sync::Arc<()>,
    pub(crate) sql_id: Option<core::sqliteint::VirtualTableId>,
    // Savepoint index + 1 after a flush, or the index of an outer release.
    savepoint_barrier: i64,
    tokenizer_failed: bool,
}

impl<Index, Storage> Fts5Table<Index, Storage> {
    pub fn new(config: Fts5Config, index: Index, storage: Storage) -> Self {
        Self {
            config,
            index,
            storage,
            identity: std::sync::Arc::new(()),
            sql_id: None,
            savepoint_barrier: 0,
            tokenizer_failed: false,
        }
    }

    /// An update may fail after modifying the index, without a statement
    /// journal. Preserve its original error and block later updates/filters.
    pub fn finish_update<T>(&mut self, tokenizer_failed: bool, result: DbResult<T>) -> DbResult<T> {
        self.tokenizer_failed |= tokenizer_failed && result.is_err();
        result
    }

    /// Check before starting an update or opening a query.
    pub fn check_tokenizer_error(&self) -> DbResult<()> {
        if self.tokenizer_failed {
            return Err(DbError::new(ResultCode::ERROR, "fts5 tokenizer error"));
        }
        Ok(())
    }
}

impl<Index, Storage: Fts5StorageHooks<Index>> Fts5Table<Index, Storage> {
    /// Dispatch a virtual-table transaction callback. `cursors` must include
    /// only open cursors for this table; the host owns the SQL transaction.
    pub fn transaction<'a>(
        &mut self,
        op: Fts5TransactionOp,
        host: &mut dyn SqlHost,
        cursors: impl IntoIterator<Item = &'a mut Fts5CursorState>,
    ) -> DbResult<()> {
        match op {
            Fts5TransactionOp::Begin => {
                if cursors.into_iter().next().is_none() {
                    self.storage
                        .reset(&mut self.index, &mut self.config, host)?;
                }
            }
            Fts5TransactionOp::Sync => {
                self.check_tokenizer_error()?;
                self.flush(host, cursors)?;
            }
            Fts5TransactionOp::Commit => {}
            Fts5TransactionOp::Rollback => {
                trip_match_cursors(cursors);
                let result = self
                    .storage
                    .rollback(&mut self.index, &mut self.config, host);
                self.config.settings.page_size = None;
                self.tokenizer_failed = false;
                return result;
            }
            Fts5TransactionOp::Savepoint {
                index,
                error_scope_active,
            } => {
                if !error_scope_active {
                    self.flush(host, cursors)?;
                    self.savepoint_barrier = i64::from(index) + 1;
                }
            }
            Fts5TransactionOp::Release(index) => {
                if i64::from(index) + 1 < self.savepoint_barrier {
                    self.flush(host, cursors)?;
                    self.savepoint_barrier = i64::from(index);
                }
            }
            Fts5TransactionOp::RollbackTo(index) => {
                trip_match_cursors(cursors);
                if i64::from(index) < self.savepoint_barrier {
                    self.config.settings.page_size = None;
                    self.storage
                        .rollback(&mut self.index, &mut self.config, host)?;
                }
            }
        }
        Ok(())
    }

    /// Flush pending index writes without changing the caller's last rowid.
    pub fn flush<'a>(
        &mut self,
        host: &mut dyn SqlHost,
        cursors: impl IntoIterator<Item = &'a mut Fts5CursorState>,
    ) -> DbResult<()> {
        trip_match_cursors(cursors);
        let last_rowid = host.last_insert_rowid();
        let result = self.storage.sync(&mut self.index, &mut self.config, host);
        host.set_last_insert_rowid(last_rowid);
        result
    }
}

pub(crate) fn trip_match_cursors<'a>(cursors: impl IntoIterator<Item = &'a mut Fts5CursorState>) {
    for cursor in cursors {
        if cursor.plan == Some(Fts5Plan::Match) {
            cursor.needs_reseek = true;
        }
    }
}
