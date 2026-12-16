//! FTS5 document storage and shadow-table maintenance.

use crate::buffer::{
    fts5_buffer_append_printf, fts5_mprintf, fts5_termset_add, fts5_termset_new, BufferOps,
    Fts5Termset,
};
use crate::index::integrity::sqlite3_fts5_index_entry_cksum;
use crate::spine::{
    Fts5Config, Fts5Content, Fts5Detail, Fts5StorageHooks, Fts5Token, Fts5TokenizeMode,
};
use crate::types::{
    Fts5Buffer, Fts5ConfigState, Fts5Pattern, Fts5TokenizerInstance, FTS5_CORRUPT,
    FTS5_CURRENT_VERSION, FTS5_MAX_TOKEN_SIZE, FTS5_STMT_LOOKUP, FTS5_STMT_SCAN_ASC,
    FTS5_STMT_SCAN_DESC,
};
use crate::varint::fts5_get_varint32;
use core::printf::{FormattedString, PrintfArg, PrintfArg::Integer, PrintfArg::Text};
use core::sqliteint::{
    DbError, DbResult, Encoding, FunctionValue, IntegerParse, PrepareFlags, ResultCode, SqlHost,
    StatementId, StepOutcome, Value, VariableNumber,
};
use core::util::atoi64;
use core::vdbemem::{real_to_i64, Mem};
use std::ops::ControlFlow;

/// Operations on the index owned by the same table. Document storage borrows
/// it for each operation; the index owns segment I/O and the pending postings.
pub trait Fts5StorageIndex {
    fn get_averages(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        rows: &mut i64,
        sizes: &mut [i64],
    ) -> DbResult<()>;
    fn set_averages(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        record: &[u8],
    ) -> DbResult<()>;
    fn begin_write(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
        delete: bool,
        rowid: i64,
    ) -> DbResult<()>;
    /// A negative column emits a delete marker. This only writes pending data.
    fn write(
        &mut self,
        config: &Fts5Config,
        column: i32,
        position: i32,
        term: &[u8],
    ) -> DbResult<()>;
    fn get_origin(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
    ) -> DbResult<i64>;
    fn contentless_delete(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
        origin: i64,
        rowid: i64,
    ) -> DbResult<()>;
    /// `None` leaves the caller's cookie unchanged (no structure record).
    fn read_cookie(&mut self, host: &mut dyn SqlHost, config: &Fts5Config)
        -> DbResult<Option<i32>>;
    fn set_cookie(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        cookie: i32,
    ) -> DbResult<()>;
    fn reinit(&mut self, host: &mut dyn SqlHost, config: &Fts5Config) -> DbResult<()>;
    fn optimize(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
    ) -> DbResult<()>;
    fn merge(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
        pages: i32,
    ) -> DbResult<()>;
    fn reset(&mut self, host: &mut dyn SqlHost, config: &Fts5Config) -> DbResult<()>;
    fn sync(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
    ) -> DbResult<()>;
    fn rollback(&mut self, host: &mut dyn SqlHost) -> DbResult<()>;
    fn integrity_check(
        &mut self,
        host: &mut dyn SqlHost,
        config: &mut Fts5Config,
        encoding: Encoding,
        expected: Option<u64>,
    ) -> DbResult<()>;
}

pub type Fts5StorageTokenizerLoader<'a> =
    dyn FnMut(Option<&[u8]>, &[&[u8]]) -> DbResult<(Fts5TokenizerInstance, Fts5Pattern)> + 'a;

/// The host, table configuration and connection-local locale marker for one
/// storage operation. The marker is shared with the `fts5_locale()` function.
pub struct Fts5StorageContext<'a> {
    pub host: &'a mut dyn SqlHost,
    pub config: &'a mut Fts5Config,
    pub state: &'a mut Fts5ConfigState,
    pub locale_header: &'a [u8; 16],
    pub load_tokenizer: &'a mut Fts5StorageTokenizerLoader<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
pub enum Fts5StorageStatement {
    ScanAsc = FTS5_STMT_SCAN_ASC,
    ScanDesc = FTS5_STMT_SCAN_DESC,
    Lookup = FTS5_STMT_LOOKUP,
    Lookup2 = 3,
    InsertContent = 4,
    ReplaceContent = 5,
    DeleteContent = 6,
    ReplaceDocsize = 7,
    DeleteDocsize = 8,
    LookupDocsize = 9,
    ReplaceConfig = 10,
    Scan = 11,
}

impl Fts5StorageStatement {
    fn is_cursor(self) -> bool {
        matches!(self, Self::ScanAsc | Self::ScanDesc | Self::Lookup)
    }

    fn sql(self, config: &Fts5Config) -> DbResult<FormattedString> {
        use Fts5StorageStatement::*;

        if matches!(self, ReplaceDocsize | DeleteDocsize | LookupDocsize) && !config.column_size {
            return Err(misuse("FTS5 table has no docsize shadow table"));
        }
        let shadow = || [Text(Some(&config.database)), Text(Some(&config.table))];
        let origin = config.contentless_delete;
        match self {
            ScanAsc | ScanDesc | Lookup | Lookup2 | Scan => {
                let table = config
                    .content_table
                    .as_deref()
                    .ok_or_else(|| misuse("FTS5 table has no content table for this statement"))?;
                let projection = Text(Some(&config.content_expressions));
                let table = Text(Some(table));
                let rowid = || Text(Some(config.content_rowid()));
                match self {
                    ScanAsc => fts5_mprintf(
                        b"SELECT %s FROM %s T WHERE T.%Q >= ? AND T.%Q <= ? ORDER BY T.%Q ASC",
                        &[projection, table, rowid(), rowid(), rowid()],
                    ),
                    ScanDesc => fts5_mprintf(
                        b"SELECT %s FROM %s T WHERE T.%Q <= ? AND T.%Q >= ? ORDER BY T.%Q DESC",
                        &[projection, table, rowid(), rowid(), rowid()],
                    ),
                    Scan => fts5_mprintf(b"SELECT %s FROM %s AS T", &[projection, table]),
                    _ => fts5_mprintf(
                        b"SELECT %s FROM %s T WHERE T.%Q=?",
                        &[projection, table, rowid()],
                    ),
                }
            }
            InsertContent | ReplaceContent => {
                let mut binds = Fts5Buffer::default();
                binds.append_blob::<BufferOps>(b"?1")?;
                for (i, column) in config.columns.iter().enumerate() {
                    if stores_column(config, column.unindexed) {
                        fts5_buffer_append_printf(&mut binds, b",?%d", &[Integer(i as i64 + 2)])?;
                    }
                }
                if has_locale_columns(config) {
                    for (i, column) in config.columns.iter().enumerate() {
                        if !column.unindexed {
                            fts5_buffer_append_printf(
                                &mut binds,
                                b",?%d",
                                &[Integer((config.columns.len() + i + 2) as i64)],
                            )?;
                        }
                    }
                }
                let format: &[u8] = if self == InsertContent {
                    b"INSERT INTO %Q.'%q_content' VALUES(%s)"
                } else {
                    b"REPLACE INTO %Q.'%q_content' VALUES(%s)"
                };
                let [db, table] = shadow();
                fts5_mprintf(format, &[db, table, Text(Some(binds.as_bytes()))])
            }
            DeleteContent => fts5_mprintf(b"DELETE FROM %Q.'%q_content' WHERE id=?", &shadow()),
            ReplaceDocsize => {
                let [db, table] = shadow();
                fts5_mprintf(
                    b"REPLACE INTO %Q.'%q_docsize' VALUES(?,?%s)",
                    &[db, table, Text(Some(if origin { b",?" } else { b"" }))],
                )
            }
            DeleteDocsize => fts5_mprintf(b"DELETE FROM %Q.'%q_docsize' WHERE id=?", &shadow()),
            LookupDocsize => {
                let [db, table] = shadow();
                fts5_mprintf(
                    b"SELECT sz%s FROM %Q.'%q_docsize' WHERE id=?",
                    &[Text(Some(if origin { b",origin" } else { b"" })), db, table],
                )
            }
            ReplaceConfig => fts5_mprintf(b"REPLACE INTO %Q.'%q_config' VALUES(?,?)", &shadow()),
        }
    }
}

pub struct Fts5Storage {
    encoding: Encoding,
    totals_valid: bool,
    total_rows: i64,
    total_sizes: Vec<i64>,
    saved_row: Option<StatementId>,
    statements: [Option<StatementId>; 12],
    tokenizer_failed: bool,
    pub(crate) integrity_diagnostic: Option<DbError>,
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn corrupt(message: &'static str) -> DbError {
    DbError::new(FTS5_CORRUPT, message)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn copy_value(value: &Value) -> DbResult<Value> {
    Ok(match value {
        Value::Text { bytes, encoding } => Value::Text {
            bytes: copy_bytes(bytes)?,
            encoding: *encoding,
        },
        Value::Blob(bytes) => Value::Blob(copy_bytes(bytes)?),
        Value::BlobWithZeros { prefix, tail } => Value::BlobWithZeros {
            prefix: copy_bytes(prefix)?,
            tail: *tail,
        },
        value => value.clone(),
    })
}

fn text_value(bytes: &[u8]) -> DbResult<Value> {
    Ok(Value::Text {
        bytes: copy_bytes(bytes)?,
        encoding: Encoding::Utf8,
    })
}

fn zeroed<T: Copy + Default>(count: usize) -> DbResult<Vec<T>> {
    let mut values = Vec::new();
    values.try_reserve_exact(count)?;
    values.resize(count, T::default());
    Ok(values)
}

fn stores_content(config: &Fts5Config) -> bool {
    matches!(config.content, Fts5Content::Normal | Fts5Content::Unindexed)
}

fn stores_column(config: &Fts5Config, unindexed: bool) -> bool {
    config.content == Fts5Content::Normal || unindexed
}

fn has_locale_columns(config: &Fts5Config) -> bool {
    config.locale && config.content == Fts5Content::Normal
}

fn bind(
    host: &mut dyn SqlHost,
    statement: StatementId,
    parameter: usize,
    value: &Value,
) -> DbResult<()> {
    let parameter = VariableNumber::try_from(parameter)
        .map_err(|_| DbError::new(ResultCode::RANGE, "FTS5 SQL parameter out of range"))?;
    host.bind(
        statement,
        parameter,
        if value.is_no_change() {
            &Value::Null
        } else {
            value
        },
    )
}

fn guarded<T>(state: &mut Fts5ConfigState, operation: impl FnOnce() -> DbResult<T>) -> DbResult<T> {
    let was_preparing = std::mem::replace(&mut state.preparing, true);
    let result = operation();
    state.preparing = was_preparing;
    result
}

fn prepare(host: &mut dyn SqlHost, sql: &[u8], flags: PrepareFlags) -> DbResult<StatementId> {
    host.prepare(sql, flags)?.ok_or_else(|| {
        DbError::new(
            ResultCode::INTERNAL,
            "FTS5 shadow SQL did not prepare a statement",
        )
    })
}

fn with_reset<T>(
    host: &mut dyn SqlHost,
    stmt: StatementId,
    operation: impl FnOnce(&mut dyn SqlHost) -> DbResult<T>,
) -> DbResult<T> {
    let result = operation(host);
    let reset = host.reset(stmt);
    result.and_then(|value| reset.map(|()| value))
}

fn complete_write(host: &mut dyn SqlHost, stmt: StatementId) -> DbResult<()> {
    let _ = host.step(stmt);
    host.reset(stmt)
}

fn exec_printf(host: &mut dyn SqlHost, format: &[u8], args: &[PrintfArg<'_>]) -> DbResult<()> {
    let sql = fts5_mprintf(format, args)?;
    execute_sql(host, &sql)
}

fn execute_sql(host: &mut dyn SqlHost, sql: &[u8]) -> DbResult<()> {
    let stmt = prepare(host, sql, PrepareFlags::default())?;
    while matches!(host.step(stmt), Ok(StepOutcome::Row)) {}
    // sqlite3_exec takes the terminal status from finalization, even on success.
    host.finalize(stmt)
}

fn shadow_suffixes(config: &Fts5Config, state: &Fts5ConfigState) -> [Option<&'static [u8]>; 5] {
    [
        Some(b"data".as_slice()),
        Some(b"idx".as_slice()),
        Some(b"config".as_slice()),
        config.column_size.then_some(b"docsize".as_slice()),
        (stores_content(config) || state.contentless_unindexed).then_some(b"content".as_slice()),
    ]
}

pub fn sqlite3_fts5_create_table(
    host: &mut dyn SqlHost,
    config: &Fts5Config,
    suffix: &[u8],
    columns: &[u8],
    without_rowid: bool,
) -> DbResult<()> {
    exec_printf(
        host,
        b"CREATE TABLE %Q.'%q_%q'(%s)%s",
        &[
            Text(Some(&config.database)),
            Text(Some(&config.table)),
            Text(Some(suffix)),
            Text(Some(columns)),
            Text(Some(if without_rowid {
                b" WITHOUT ROWID"
            } else {
                b""
            })),
        ],
    )
    .map_err(|error| {
        let message = fts5_mprintf(
            b"fts5: error creating shadow table %q_%s: %s",
            &[
                Text(Some(&config.table)),
                Text(Some(suffix)),
                Text(Some(error.message_bytes())),
            ],
        )
        .and_then(|message| copy_bytes(message.as_ref()));
        match message {
            Ok(message) => DbError::from_bytes(error.code, message),
            Err(_) => error,
        }
    })
}

/// Shadow DDL can invoke virtual-table savepoints. Own the SQL so the host can
/// execute it without borrowing the live FTS5 table.
pub struct Fts5ShadowDdl(Vec<FormattedString>);

impl Fts5ShadowDdl {
    pub(crate) fn drop_all(config: &Fts5Config, state: &Fts5ConfigState) -> DbResult<Self> {
        Self::build(config, state, |suffix| {
            fts5_mprintf(
                b"DROP TABLE IF EXISTS %Q.'%q_%s';",
                &[
                    Text(Some(&config.database)),
                    Text(Some(&config.table)),
                    Text(Some(suffix)),
                ],
            )
        })
    }

    pub(crate) fn rename(
        config: &Fts5Config,
        state: &Fts5ConfigState,
        name: &[u8],
    ) -> DbResult<Self> {
        Self::build(config, state, |suffix| {
            fts5_mprintf(
                b"ALTER TABLE %Q.'%q_%s' RENAME TO '%q_%s';",
                &[
                    Text(Some(&config.database)),
                    Text(Some(&config.table)),
                    Text(Some(suffix)),
                    Text(Some(name)),
                    Text(Some(suffix)),
                ],
            )
        })
    }

    fn build(
        config: &Fts5Config,
        state: &Fts5ConfigState,
        mut statement: impl FnMut(&[u8]) -> DbResult<FormattedString>,
    ) -> DbResult<Self> {
        let mut statements = Vec::new();
        let suffixes = shadow_suffixes(config, state);
        statements.try_reserve_exact(suffixes.len())?;
        for suffix in suffixes.into_iter().flatten() {
            statements.push(statement(suffix)?);
        }
        Ok(Self(statements))
    }

    pub fn execute(self, host: &mut dyn SqlHost) -> DbResult<()> {
        for sql in self.0 {
            execute_sql(host, &sql)?;
        }
        Ok(())
    }
}

impl Fts5Storage {
    /// The index has already opened (and created its own shadow tables on xCreate).
    pub fn open(
        ctx: &mut Fts5StorageContext<'_>,
        encoding: Encoding,
        create: bool,
    ) -> DbResult<Self> {
        let mut storage = Self {
            encoding,
            totals_valid: false,
            total_rows: 0,
            total_sizes: zeroed(ctx.config.columns.len())?,
            saved_row: None,
            statements: [None; 12],
            tokenizer_failed: false,
            integrity_diagnostic: None,
        };
        if create {
            if let Err(error) = storage.create(ctx) {
                // Finalize all cached statements, but preserve the creation error.
                let _ = storage.close(ctx.host);
                return Err(error);
            }
        }
        Ok(storage)
    }

    fn create(&mut self, ctx: &mut Fts5StorageContext<'_>) -> DbResult<()> {
        let config = &*ctx.config;
        if stores_content(config) {
            let mut columns = Fts5Buffer::default();
            columns.append_blob::<BufferOps>(b"id INTEGER PRIMARY KEY")?;
            for (i, column) in config.columns.iter().enumerate() {
                if stores_column(config, column.unindexed) {
                    fts5_buffer_append_printf(&mut columns, b", c%d", &[Integer(i as i64)])?;
                }
            }
            if has_locale_columns(config) {
                for (i, column) in config.columns.iter().enumerate() {
                    if !column.unindexed {
                        fts5_buffer_append_printf(&mut columns, b", l%d", &[Integer(i as i64)])?;
                    }
                }
            }
            sqlite3_fts5_create_table(ctx.host, config, b"content", columns.as_bytes(), false)?;
        }
        if config.column_size {
            let columns: &[u8] = if config.contentless_delete {
                b"id INTEGER PRIMARY KEY, sz BLOB, origin INTEGER"
            } else {
                b"id INTEGER PRIMARY KEY, sz BLOB"
            };
            sqlite3_fts5_create_table(ctx.host, config, b"docsize", columns, false)?;
        }
        sqlite3_fts5_create_table(ctx.host, config, b"config", b"k PRIMARY KEY, v", true)?;
        self.write_config(
            ctx,
            b"version",
            &Value::Integer(i64::from(FTS5_CURRENT_VERSION)),
        )
    }

    pub fn close(self, host: &mut dyn SqlHost) -> DbResult<()> {
        let mut result = Ok(());
        for stmt in self.statements.into_iter().flatten() {
            result = result.and(host.finalize(stmt));
        }
        result
    }

    fn get_stmt(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        kind: Fts5StorageStatement,
    ) -> DbResult<StatementId> {
        let slot = &mut self.statements[kind as usize];
        if let Some(stmt) = *slot {
            ctx.host.reset(stmt)?;
            return Ok(stmt);
        }
        let sql = kind.sql(ctx.config)?;
        let mut flags = PrepareFlags::PERSISTENT.union(PrepareFlags::FROM_DDL);
        if kind as usize > Fts5StorageStatement::Lookup2 as usize {
            flags = flags.union(PrepareFlags::NO_VTAB);
        }
        let stmt =
            guarded(ctx.state, || prepare(ctx.host, sql.as_ref(), flags)).map_err(|error| {
                if error.code == ResultCode::ERROR
                    && (Fts5StorageStatement::InsertContent as usize
                        ..Fts5StorageStatement::Scan as usize)
                        .contains(&(kind as usize))
                {
                    corrupt("database disk image is malformed")
                } else {
                    if matches!(
                        kind,
                        Fts5StorageStatement::Scan | Fts5StorageStatement::LookupDocsize
                    ) && !error.message_bytes().is_empty()
                    {
                        self.integrity_diagnostic = Some(error.clone());
                    }
                    error
                }
            })?;
        *slot = Some(stmt);
        Ok(stmt)
    }

    pub fn stmt(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        kind: Fts5StorageStatement,
    ) -> DbResult<StatementId> {
        if !kind.is_cursor() {
            return Err(misuse("not an FTS5 cursor statement"));
        }
        let stmt = self.get_stmt(ctx, kind)?;
        self.statements[kind as usize] = None;
        Ok(stmt)
    }

    pub fn stmt_release(
        &mut self,
        host: &mut dyn SqlHost,
        kind: Fts5StorageStatement,
        stmt: StatementId,
    ) -> DbResult<()> {
        if !kind.is_cursor() {
            return Err(misuse("not an FTS5 cursor statement"));
        }
        let slot = &mut self.statements[kind as usize];
        if slot.is_some() {
            host.finalize(stmt)
        } else {
            let reset = host.reset(stmt);
            *slot = Some(stmt);
            reset
        }
    }

    fn seek(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        kind: Fts5StorageStatement,
        rowid: i64,
    ) -> DbResult<Option<StatementId>> {
        let stmt = self.get_stmt(ctx, kind)?;
        bind(ctx.host, stmt, 1, &Value::Integer(rowid))?;
        match guarded(ctx.state, || ctx.host.step(stmt)) {
            Ok(StepOutcome::Row) => Ok(Some(stmt)),
            _ => ctx.host.reset(stmt).map(|()| None),
        }
    }

    pub fn find_delete_row(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        rowid: i64,
    ) -> DbResult<()> {
        if self.saved_row.is_some() {
            return Err(misuse("FTS5 already has a saved content row"));
        }
        self.saved_row = self.seek(ctx, Fts5StorageStatement::Lookup2, rowid)?;
        Ok(())
    }

    pub fn release_delete_row(&mut self, host: &mut dyn SqlHost) -> DbResult<()> {
        self.saved_row
            .take()
            .map_or(Ok(()), |stmt| host.reset(stmt))
    }

    pub fn tokenize_error(&mut self) -> bool {
        std::mem::take(&mut self.tokenizer_failed)
    }

    fn load_totals(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        index: &mut impl Fts5StorageIndex,
        cache: bool,
    ) -> DbResult<()> {
        if !self.totals_valid {
            index.get_averages(host, config, &mut self.total_rows, &mut self.total_sizes)?;
            self.totals_valid = cache;
        }
        Ok(())
    }

    fn save_totals(
        &self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        index: &mut impl Fts5StorageIndex,
    ) -> DbResult<()> {
        let mut buffer = Fts5Buffer::default();
        buffer.append_varint::<BufferOps>(self.total_rows)?;
        for &size in &self.total_sizes {
            buffer.append_varint::<BufferOps>(size)?;
        }
        index.set_averages(host, config, buffer.as_bytes())
    }

    pub fn size(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        index: &mut impl Fts5StorageIndex,
        column: i32,
    ) -> DbResult<i64> {
        self.load_totals(host, config, index, false)?;
        if column < 0 {
            Ok(self.total_sizes.iter().copied().fold(0, i64::wrapping_add))
        } else {
            self.total_sizes
                .get(column as usize)
                .copied()
                .ok_or_else(|| DbError::new(ResultCode::RANGE, "FTS5 column index out of range"))
        }
    }

    pub fn row_count(
        &mut self,
        host: &mut dyn SqlHost,
        config: &Fts5Config,
        index: &mut impl Fts5StorageIndex,
    ) -> DbResult<i64> {
        self.load_totals(host, config, index, false)?;
        if self.total_rows <= 0 {
            return Err(corrupt("FTS5 averages record has no rows for xRowCount"));
        }
        Ok(self.total_rows)
    }

    pub fn sync(
        &mut self,
        index: &mut impl Fts5StorageIndex,
        config: &mut Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        let rowid = host.last_insert_rowid();
        let result = (|| {
            if self.totals_valid {
                self.save_totals(host, config, index)?;
                self.totals_valid = false;
            }
            index.sync(host, config, self.encoding)
        })();
        host.set_last_insert_rowid(rowid);
        result
    }

    pub fn rollback(
        &mut self,
        index: &mut impl Fts5StorageIndex,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        self.totals_valid = false;
        index.rollback(host)
    }

    fn write_config(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        key: &[u8],
        value: &Value,
    ) -> DbResult<()> {
        let stmt = self.get_stmt(ctx, Fts5StorageStatement::ReplaceConfig)?;
        (|| {
            bind(ctx.host, stmt, 1, &text_value(key)?)?;
            bind(ctx.host, stmt, 2, value)?;
            complete_write(ctx.host, stmt)
        })()
        .and(bind(ctx.host, stmt, 1, &Value::Null))
    }

    pub fn config_value(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
        key: &[u8],
        value: Option<&Value>,
        default: i32,
    ) -> DbResult<()> {
        self.write_config(
            ctx,
            key,
            value.unwrap_or(&Value::Integer(i64::from(default))),
        )?;
        if value.is_some() {
            let next = ctx.config.settings.cookie.wrapping_add(1);
            index.set_cookie(ctx.host, ctx.config, next)?;
            ctx.config.settings.cookie = next;
        }
        Ok(())
    }

    pub fn optimize(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
    ) -> DbResult<()> {
        index.optimize(ctx.host, ctx.config, self.encoding)
    }

    pub fn merge(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
        pages: i32,
    ) -> DbResult<()> {
        index.merge(ctx.host, ctx.config, self.encoding, pages)
    }

    pub fn reset(
        &mut self,
        index: &mut impl Fts5StorageIndex,
        config: &Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        index.reset(host, config)
    }
}

fn decode_size_array(blob: &[u8], sizes: &mut [i32]) -> DbResult<()> {
    let mut remaining = blob;
    for size in sizes {
        let (value, width) = fts5_get_varint32(remaining)?;
        *size = value as i32;
        remaining = &remaining[usize::from(width)..];
    }
    if !remaining.is_empty() {
        return Err(corrupt("FTS5 docsize record has trailing data"));
    }
    Ok(())
}

fn column_int64(host: &mut dyn SqlHost, stmt: StatementId, column: usize) -> DbResult<i64> {
    fn parse(bytes: &[u8], encoding: Encoding) -> i64 {
        match atoi64(bytes, encoding) {
            IntegerParse::Exact(n)
            | IntegerParse::TrailingText(n)
            | IntegerParse::NotInteger(n)
            | IntegerParse::Overflow(n) => n,
            IntegerParse::PositiveTwoTo63 => i64::MAX,
        }
    }
    Ok(match host.column(stmt, column)? {
        Value::Integer(n) | Value::IntReal(n) => *n,
        Value::Real(n) => real_to_i64(*n),
        Value::Text { bytes, encoding } => parse(bytes, *encoding),
        Value::Null | Value::NoChange => 0,
        _ => host
            .column_text(stmt, column)?
            .map_or(0, |bytes| parse(bytes, Encoding::Utf8)),
    })
}

fn decode_locale<'a>(blob: &'a [u8], header: &[u8; 16]) -> DbResult<Option<(&'a [u8], &'a [u8])>> {
    let Some(payload) = blob
        .strip_prefix(header.as_slice())
        .filter(|p| !p.is_empty())
    else {
        return Ok(None);
    };
    let end = payload
        .iter()
        .position(|&byte| byte == 0)
        .ok_or_else(|| DbError::new(ResultCode::MISMATCH, "malformed fts5_locale() value"))?;
    Ok(Some((&payload[end + 1..], &payload[..end])))
}

fn may_wrap_locale(value: &Value, header: &[u8; 16]) -> bool {
    match value {
        Value::Blob(bytes) => bytes.len() > header.len() && bytes.starts_with(header),
        Value::BlobWithZeros { prefix, tail } => {
            if let Some(rest) = header.as_slice().strip_prefix(prefix.as_slice()) {
                *tail > rest.len() as u64 && rest.iter().all(|&byte| byte == 0)
            } else {
                prefix.starts_with(header)
            }
        }
        Value::ZeroBlob(tail) => *tail > header.len() as u64 && header.iter().all(|&b| b == 0),
        _ => false,
    }
}

enum Document<'a> {
    Value(FunctionValue<'a>),
    Row {
        stmt: StatementId,
        column: usize,
        wrapped: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TextConversion {
    Connection,
    DetachedNonText,
}

fn detached_cell(cell: &Mem<'_>) -> DbResult<Mem<'static>> {
    // Keep cached text and BLOB encoding, but use the default precision for
    // fresh numeric text, as sqlite3_value_dup() has no connection.
    let mut detached = Mem::default();
    detached.copy_from(cell)?;
    Ok(detached)
}

impl Fts5StorageContext<'_> {
    fn tokenize(
        &mut self,
        source: Document<'_>,
        conversion: TextConversion,
        mut failed: Option<&mut bool>,
        mut emit: impl FnMut(&Fts5Config, Fts5Token<'_>) -> DbResult<()>,
    ) -> DbResult<()> {
        let mut run = |text: Option<&[u8]>, locale: Option<&[u8]>| {
            self.config
                .tokenize(
                    &mut self.state.tokenizer,
                    Fts5TokenizeMode::Document,
                    text,
                    locale,
                    &mut *self.load_tokenizer,
                    &mut |token| {
                        emit(self.config, token)?;
                        Ok(ControlFlow::Continue(()))
                    },
                )
                .and_then(|flow| match flow {
                    ControlFlow::Continue(()) => Ok(()),
                    ControlFlow::Break(()) => Err(crate::types::standard_error(ResultCode::DONE)),
                })
                .inspect_err(|_| {
                    if let Some(failed) = failed.as_deref_mut() {
                        *failed = true;
                    }
                })
        };
        match source {
            Document::Value(value) => {
                let mut cell = value.copy_cell()?;
                if self.config.locale {
                    cell.expand_blob()?;
                    if let Some(blob) = cell.callback_value().borrowed_blob() {
                        if let Some((text, locale)) = decode_locale(blob, self.locale_header)? {
                            return run(Some(text), Some(locale));
                        }
                    }
                }
                if conversion == TextConversion::DetachedNonText && !value.is_text() {
                    let mut detached = detached_cell(&cell)?;
                    return run(detached.value_text(Encoding::Utf8)?, None);
                }
                run(cell.value_text(Encoding::Utf8)?, None)
            }
            Document::Row {
                stmt,
                column,
                wrapped,
            } => {
                if wrapped && may_wrap_locale(self.host.column(stmt, column)?, self.locale_header) {
                    let blob = self.host.column_blob(stmt, column)?.ok_or_else(|| {
                        corrupt("FTS5 locale value disappeared during conversion")
                    })?;
                    let (text, locale) = decode_locale(blob, self.locale_header)?
                        .ok_or_else(|| corrupt("FTS5 locale marker changed during conversion"))?;
                    return run(Some(text), Some(locale));
                }
                let mut detached = if conversion == TextConversion::DetachedNonText {
                    let value = self.host.column_value(stmt, column)?;
                    if value.is_text() {
                        None
                    } else {
                        Some(detached_cell(&value.copy_cell()?)?)
                    }
                } else {
                    None
                };
                let locale = if has_locale_columns(self.config) {
                    self.host
                        .column_text(stmt, column + self.config.columns.len())?
                        .map(copy_bytes)
                        .transpose()?
                } else {
                    None
                };
                let text = match &mut detached {
                    Some(cell) => cell.value_text(Encoding::Utf8)?,
                    None => self.host.column_text(stmt, column)?,
                };
                run(text, locale.as_deref())
            }
        }
    }
}

#[derive(Default)]
struct Fts5InsertCtx {
    column: i32,
    size: i32,
}

fn count_token(size: &mut i32, token: Fts5Token<'_>) -> DbResult<()> {
    if token.flags & Fts5Token::COLOCATED == 0 || *size == 0 {
        *size = size
            .checked_add(1)
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many tokens in FTS5 column"))?;
    }
    Ok(())
}

fn token_bytes(token: Fts5Token<'_>) -> &[u8] {
    &token.text[..token.text.len().min(FTS5_MAX_TOKEN_SIZE)]
}

impl Fts5InsertCtx {
    fn write(
        &mut self,
        index: &mut impl Fts5StorageIndex,
        config: &Fts5Config,
        token: Fts5Token<'_>,
    ) -> DbResult<()> {
        count_token(&mut self.size, token)?;
        index.write(config, self.column, self.size - 1, token_bytes(token))
    }
}

impl Fts5Storage {
    pub fn docsize(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        rowid: i64,
        sizes: &mut [i32],
    ) -> DbResult<()> {
        if sizes.len() != ctx.config.columns.len() {
            return Err(misuse("wrong number of FTS5 docsize columns"));
        }
        let stmt = self.get_stmt(ctx, Fts5StorageStatement::LookupDocsize)?;
        bind(ctx.host, stmt, 1, &Value::Integer(rowid))?;
        let decoded = if matches!(ctx.host.step(stmt), Ok(StepOutcome::Row)) {
            ctx.host
                .column_blob(stmt, 0)
                .and_then(|bytes| decode_size_array(bytes.unwrap_or_default(), sizes))
        } else {
            Err(corrupt("FTS5 docsize record is missing"))
        };
        ctx.host.reset(stmt).and(decoded)
    }

    fn new_rowid(&mut self, ctx: &mut Fts5StorageContext<'_>) -> DbResult<i64> {
        if !ctx.config.column_size {
            return Err(DbError::new(
                ResultCode::MISMATCH,
                "FTS5 table requires an explicit rowid",
            ));
        }
        let stmt = self.get_stmt(ctx, Fts5StorageStatement::ReplaceDocsize)?;
        // The cached origin, if present, is not rebound by rowid reservation.
        bind(ctx.host, stmt, 1, &Value::Null)?;
        bind(ctx.host, stmt, 2, &Value::Null)?;
        complete_write(ctx.host, stmt)?;
        Ok(ctx.host.last_insert_rowid())
    }

    fn insert_docsize(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
        rowid: i64,
        buffer: Fts5Buffer,
    ) -> DbResult<()> {
        if !ctx.config.column_size {
            return Ok(());
        }
        let stmt = self.get_stmt(ctx, Fts5StorageStatement::ReplaceDocsize)?;
        let result = (|| {
            bind(ctx.host, stmt, 1, &Value::Integer(rowid))?;
            if ctx.config.contentless_delete {
                let origin = index.get_origin(ctx.host, ctx.config, self.encoding);
                // Rowid reservation reuses this binding even after a lookup fails.
                let value = origin.as_ref().copied().unwrap_or(0);
                origin.and(bind(ctx.host, stmt, 3, &Value::Integer(value)))?;
            }
            bind(ctx.host, stmt, 2, &Value::Blob(buffer.bytes))?;
            complete_write(ctx.host, stmt)
        })();
        result.and(bind(ctx.host, stmt, 2, &Value::Null))
    }

    pub fn content_insert(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        replace: bool,
        rowid: &Value,
        values: &[FunctionValue<'_>],
    ) -> DbResult<i64> {
        self.check_columns(values.len())?;
        if !stores_content(ctx.config) {
            return match rowid {
                Value::Integer(rowid) => Ok(*rowid),
                _ => self.new_rowid(ctx),
            };
        }
        let kind = if replace {
            Fts5StorageStatement::ReplaceContent
        } else {
            Fts5StorageStatement::InsertContent
        };
        let stmt = self.get_stmt(ctx, kind)?;
        let config = &*ctx.config;
        with_reset(ctx.host, stmt, |host| {
            host.clear_bindings(stmt)?;
            bind(host, stmt, 1, rowid)?;
            for (i, (&value, column)) in values.iter().zip(&config.columns).enumerate() {
                if !stores_column(config, column.unindexed) {
                    continue;
                }
                let locale_col = config.columns.len() + i + 2;
                let value = match self.saved_row.filter(|_| value.is_no_change()) {
                    Some(saved_stmt) => {
                        if has_locale_columns(config) && !column.unindexed {
                            let locale = copy_value(host.column(saved_stmt, locale_col - 1)?)?;
                            bind(host, stmt, locale_col, &locale)?;
                        }
                        copy_value(host.column(saved_stmt, i + 1)?)?
                    }
                    None => {
                        let mut cell = value.copy_cell()?;
                        cell.expand_blob()?;
                        if let Some(blob) = cell.callback_value().borrowed_blob() {
                            if let Some((text, locale)) = decode_locale(blob, ctx.locale_header)? {
                                bind(host, stmt, i + 2, &text_value(text)?)?;
                                if has_locale_columns(config) && !column.unindexed {
                                    bind(host, stmt, locale_col, &text_value(locale)?)?;
                                }
                                continue;
                            }
                        }
                        cell.into_value()?
                    }
                };
                bind(host, stmt, i + 2, &value)?;
            }
            let _ = host.step(stmt);
            Ok(())
        })?;
        Ok(ctx.host.last_insert_rowid())
    }

    fn check_columns(&self, len: usize) -> DbResult<()> {
        if len == self.total_sizes.len() {
            Ok(())
        } else {
            Err(misuse("wrong number of FTS5 document columns"))
        }
    }

    fn insert_index_row<'value>(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
        rowid: i64,
        source: impl Fn(usize) -> Document<'value>,
    ) -> DbResult<()> {
        let mut buffer = Fts5Buffer::default();
        let result = (|| -> DbResult<()> {
            self.load_totals(ctx.host, ctx.config, index, true)?;
            index.begin_write(ctx.host, ctx.config, self.encoding, false, rowid)?;
            for i in 0..ctx.config.columns.len() {
                let mut insert = Fts5InsertCtx {
                    column: i as i32,
                    size: 0,
                };
                let tokenized = if ctx.config.columns[i].unindexed {
                    Ok(())
                } else {
                    ctx.tokenize(
                        source(i),
                        TextConversion::Connection,
                        Some(&mut self.tokenizer_failed),
                        |config, token| insert.write(index, config, token),
                    )
                };
                self.total_sizes[i] = self.total_sizes[i].wrapping_add(i64::from(insert.size));
                tokenized?;
                buffer.append_varint::<BufferOps>(i64::from(insert.size))?;
            }
            Ok(())
        })();
        self.total_rows = self.total_rows.wrapping_add(1);
        result?;
        self.insert_docsize(ctx, index, rowid, buffer)
    }

    pub fn index_insert(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
        values: &[FunctionValue<'_>],
        rowid: i64,
    ) -> DbResult<()> {
        self.check_columns(values.len())?;
        let saved = self.saved_row;
        let wrapped = ctx.config.locale;
        self.insert_index_row(ctx, index, rowid, |i| {
            match saved.filter(|_| values[i].is_no_change()) {
                Some(stmt) => Document::Row {
                    stmt,
                    column: i + 1,
                    wrapped,
                },
                None => Document::Value(values[i]),
            }
        })
    }

    fn contentless_delete(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
        rowid: i64,
    ) -> DbResult<()> {
        self.load_totals(ctx.host, ctx.config, index, true)?;
        let stmt = self.get_stmt(ctx, Fts5StorageStatement::LookupDocsize)?;
        let origin = with_reset(ctx.host, stmt, |host| {
            bind(host, stmt, 1, &Value::Integer(rowid))?;
            if !matches!(host.step(stmt), Ok(StepOutcome::Row)) {
                return Ok(0);
            }
            let mut sizes = zeroed(self.total_sizes.len())?;
            decode_size_array(host.column_blob(stmt, 0)?.unwrap_or_default(), &mut sizes)?;
            for (total, size) in self.total_sizes.iter_mut().zip(sizes) {
                *total = total.wrapping_sub(i64::from(size));
            }
            column_int64(host, stmt, 1)
        })?;
        if origin != 0 {
            let deleted =
                index.contentless_delete(ctx.host, ctx.config, self.encoding, origin, rowid);
            self.total_rows = self.total_rows.wrapping_sub(1);
            deleted?;
        }
        Ok(())
    }

    fn delete_from_index(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
        rowid: i64,
        values: Option<&[FunctionValue<'_>]>,
        save_row: bool,
    ) -> DbResult<()> {
        let row = if values.is_some() {
            None
        } else if save_row && self.saved_row.is_some() {
            self.saved_row.take()
        } else {
            let kind = if save_row {
                Fts5StorageStatement::Lookup2
            } else {
                Fts5StorageStatement::Lookup
            };
            let Some(statement) = self.seek(ctx, kind, rowid)? else {
                return Ok(());
            };
            Some(statement)
        };
        let result = (|| {
            for i in 0..ctx.config.columns.len() {
                if ctx.config.columns[i].unindexed {
                    continue;
                }
                let source = if let Some(values) = values {
                    Document::Value(values[i])
                } else if let Some(stmt) = row {
                    Document::Row {
                        stmt,
                        column: i + 1,
                        wrapped: ctx.config.locale,
                    }
                } else {
                    return Err(misuse("FTS5 delete has no document values"));
                };
                let mut insert = Fts5InsertCtx {
                    column: -1,
                    size: 0,
                };
                let tokenized = ctx.tokenize(
                    source,
                    TextConversion::DetachedNonText,
                    Some(&mut self.tokenizer_failed),
                    |config, token| insert.write(index, config, token),
                );
                self.total_sizes[i] = self.total_sizes[i].wrapping_sub(i64::from(insert.size));
                tokenized?;
                if self.total_sizes[i] < 0 {
                    return Err(corrupt("FTS5 column total underflow on delete"));
                }
            }
            Ok(())
        })();
        let result = if result.is_ok() && self.total_rows < 1 {
            Err(corrupt("FTS5 row total underflow on delete"))
        } else {
            self.total_rows = self.total_rows.wrapping_sub(1);
            result
        };
        if result.is_ok() && save_row {
            self.saved_row = row;
            result
        } else {
            result.and(row.map_or(Ok(()), |stmt| ctx.host.reset(stmt)))
        }
    }

    pub fn delete(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
        rowid: i64,
        values: Option<&[FunctionValue<'_>]>,
        save_row: bool,
    ) -> DbResult<()> {
        if let Some(values) = values {
            self.check_columns(values.len())?;
            if ctx.config.content == Fts5Content::Normal || save_row {
                return Err(misuse(
                    "FTS5 delete cannot use explicit and stored values together",
                ));
            }
        }
        self.load_totals(ctx.host, ctx.config, index, true)?;
        index.begin_write(ctx.host, ctx.config, self.encoding, true, rowid)?;
        if ctx.config.contentless_delete {
            self.contentless_delete(ctx, index, rowid)?;
            if save_row && ctx.config.content == Fts5Content::Unindexed {
                self.find_delete_row(ctx, rowid)?;
            }
        } else {
            self.delete_from_index(ctx, index, rowid, values, save_row)?;
        }
        for (enabled, kind) in [
            (ctx.config.column_size, Fts5StorageStatement::DeleteDocsize),
            (
                stores_content(ctx.config),
                Fts5StorageStatement::DeleteContent,
            ),
        ] {
            if enabled {
                let stmt = self.get_stmt(ctx, kind)?;
                bind(ctx.host, stmt, 1, &Value::Integer(rowid))?;
                complete_write(ctx.host, stmt)?;
            }
        }
        Ok(())
    }

    pub fn delete_all(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
    ) -> DbResult<()> {
        self.totals_valid = false;
        if let Some(cookie) = index.read_cookie(ctx.host, ctx.config)? {
            ctx.config.settings.cookie = cookie;
        }
        for suffix in [
            Some(b"data".as_slice()),
            Some(b"idx".as_slice()),
            ctx.config.column_size.then_some(b"docsize".as_slice()),
            (ctx.config.content == Fts5Content::Unindexed).then_some(b"content".as_slice()),
        ]
        .into_iter()
        .flatten()
        {
            exec_printf(
                ctx.host,
                b"DELETE FROM %Q.'%q_%s';",
                &[
                    Text(Some(&ctx.config.database)),
                    Text(Some(&ctx.config.table)),
                    Text(Some(suffix)),
                ],
            )?;
        }
        ctx.config.settings.cookie = ctx.config.settings.cookie.wrapping_add(1);
        index.reinit(ctx.host, ctx.config)?;
        self.write_config(
            ctx,
            b"version",
            &Value::Integer(i64::from(FTS5_CURRENT_VERSION)),
        )
    }

    pub fn rebuild(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
    ) -> DbResult<()> {
        self.delete_all(ctx, index)?;
        self.load_totals(ctx.host, ctx.config, index, true)?;
        let stmt = self.get_stmt(ctx, Fts5StorageStatement::Scan)?;
        let wrapped = ctx.config.content == Fts5Content::External;
        let result = (|| {
            while ctx.host.step(stmt)? == StepOutcome::Row {
                let rowid = column_int64(ctx.host, stmt, 0)?;
                self.insert_index_row(ctx, index, rowid, |i| Document::Row {
                    stmt,
                    column: i + 1,
                    wrapped,
                })?;
            }
            Ok(())
        })();
        result.and(ctx.host.reset(stmt))?;
        self.save_totals(ctx.host, ctx.config, index)
    }
}

fn prefix_bytes(mut term: &[u8], characters: usize) -> Option<usize> {
    let len = term.len();
    for _ in 0..characters {
        let (&first, remaining) = term.split_first()?;
        term = remaining;
        if first >= 0xc0 {
            term.first()?;
            term = &term[term.iter().take_while(|&&byte| byte & 0xc0 == 0x80).count()..];
        }
    }
    (len > term.len()).then_some(len - term.len())
}

#[derive(Default)]
struct Fts5IntegrityCtx {
    rowid: i64,
    column: i32,
    size: i32,
    checksum: u64,
    termset: Option<Fts5Termset>,
}

impl Fts5IntegrityCtx {
    fn add_term(&mut self, column: i32, position: i32, index: i32, term: &[u8]) -> DbResult<()> {
        if !fts5_termset_add(self.termset.as_mut(), index, term)? {
            self.checksum ^=
                sqlite3_fts5_index_entry_cksum(self.rowid, column, position, index, term);
        }
        Ok(())
    }

    fn add_token(&mut self, config: &Fts5Config, token: Fts5Token<'_>) -> DbResult<()> {
        count_token(&mut self.size, token)?;
        let (column, position) = match config.detail {
            Fts5Detail::Full => (self.column, self.size - 1),
            Fts5Detail::Columns => (0, self.column),
            Fts5Detail::None => (0, 0),
        };
        let term = token_bytes(token);
        self.add_term(column, position, 0, term)?;
        for (i, &characters) in config.prefix_indexes.iter().enumerate() {
            if let Some(bytes) = prefix_bytes(term, characters) {
                self.add_term(column, position, i as i32 + 1, &term[..bytes])?;
            }
        }
        Ok(())
    }
}

fn count(host: &mut dyn SqlHost, config: &Fts5Config, suffix: &[u8]) -> DbResult<i64> {
    let sql = fts5_mprintf(
        b"SELECT count(*) FROM %Q.'%q_%s'",
        &[
            Text(Some(&config.database)),
            Text(Some(&config.table)),
            Text(Some(suffix)),
        ],
    )?;
    let stmt = prepare(host, sql.as_ref(), PrepareFlags::FROM_DDL)?;
    let result = match host.step(stmt) {
        Ok(StepOutcome::Row) => column_int64(host, stmt, 0),
        Ok(StepOutcome::Done) => Err(corrupt("FTS5 shadow count query did not produce a row")),
        Err(error) => Err(error),
    };
    let finalize = host.finalize(stmt);
    result.and_then(|rows| finalize.map(|()| rows))
}

impl Fts5Storage {
    pub fn integrity(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
        argument: i32,
    ) -> DbResult<()> {
        let expected = if ctx.config.content == Fts5Content::Normal
            || (ctx.config.content == Fts5Content::External && argument != 0)
        {
            Some(self.content_checksum(ctx, index)?)
        } else {
            None
        };
        index.integrity_check(ctx.host, ctx.config, self.encoding, expected)
    }

    fn content_checksum(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        index: &mut impl Fts5StorageIndex,
    ) -> DbResult<u64> {
        let mut docsize = zeroed(ctx.config.columns.len())?;
        let mut totals = zeroed::<i64>(ctx.config.columns.len())?;
        let mut check = Fts5IntegrityCtx::default();
        let wrapped = ctx.config.content == Fts5Content::External;
        let stmt = self.get_stmt(ctx, Fts5StorageStatement::Scan)?;
        let result = (|| {
            while ctx.host.step(stmt)? == StepOutcome::Row {
                check.rowid = column_int64(ctx.host, stmt, 0)?;
                if ctx.config.column_size {
                    self.docsize(ctx, check.rowid, &mut docsize)?;
                }
                if ctx.config.detail == Fts5Detail::None {
                    check.termset = Some(fts5_termset_new()?);
                }
                for i in 0..ctx.config.columns.len() {
                    if ctx.config.columns[i].unindexed {
                        continue;
                    }
                    check.column = i as i32;
                    check.size = 0;
                    if ctx.config.detail == Fts5Detail::Columns {
                        check.termset = Some(fts5_termset_new()?);
                    }
                    // Integrity-check errors do not poison an update transaction.
                    ctx.tokenize(
                        Document::Row {
                            stmt,
                            column: i + 1,
                            wrapped,
                        },
                        TextConversion::Connection,
                        None,
                        |config, token| check.add_token(config, token),
                    )?;
                    if ctx.config.column_size && check.size != docsize[i] {
                        return Err(corrupt("FTS5 docsize disagrees with content"));
                    }
                    totals[i] = totals[i].wrapping_add(i64::from(check.size));
                    if ctx.config.detail == Fts5Detail::Columns {
                        check.termset = None;
                    }
                }
                check.termset = None;
            }
            Ok(())
        })();
        result.and(ctx.host.reset(stmt))?;
        self.load_totals(ctx.host, ctx.config, index, false)?;
        if self.total_sizes != totals {
            return Err(corrupt("FTS5 averages disagree with content"));
        }
        if ctx.config.content == Fts5Content::Normal
            && count(ctx.host, ctx.config, b"content")? != self.total_rows
        {
            return Err(corrupt("FTS5 content row count disagrees with averages"));
        }
        if ctx.config.column_size && count(ctx.host, ctx.config, b"docsize")? != self.total_rows {
            return Err(corrupt("FTS5 docsize row count disagrees with averages"));
        }
        Ok(check.checksum)
    }
}

impl<Index: Fts5StorageIndex> Fts5StorageHooks<Index> for Fts5Storage {
    fn reset(
        &mut self,
        index: &mut Index,
        config: &mut Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        Self::reset(self, index, config, host)
    }

    fn sync(
        &mut self,
        index: &mut Index,
        config: &mut Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        Self::sync(self, index, config, host)
    }

    fn rollback(
        &mut self,
        index: &mut Index,
        _config: &mut Fts5Config,
        host: &mut dyn SqlHost,
    ) -> DbResult<()> {
        Self::rollback(self, index, host)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spine::{Fts5TokenCallback, Fts5TokenizeInput, Fts5Tokenizer};
    use crate::varint::fts5_get_varint;
    use core::sqliteint::{Affinity, BlobId, BlobMode};
    use core::vdbemem::ValueFloatDigits;
    use std::collections::{BTreeMap, HashMap, VecDeque};

    const HEADER: [u8; 16] = *b"database locale!";
    type Bindings = BTreeMap<VariableNumber, Value>;

    struct Cell {
        value: Value,
        live: Mem<'static>,
    }

    impl Cell {
        fn live(live: Mem<'static>) -> Self {
            let value = live
                .callback_value()
                .copy_cell()
                .unwrap()
                .into_value()
                .unwrap();
            Self { value, live }
        }
    }

    impl From<Value> for Cell {
        fn from(value: Value) -> Self {
            Self {
                live: Mem::from_value(value.clone(), Default::default()),
                value,
            }
        }
    }

    type Step = DbResult<Option<Vec<Cell>>>;

    struct Statement {
        sql: Vec<u8>,
        steps: VecDeque<Step>,
        row: Vec<Cell>,
        binds: Bindings,
    }

    #[derive(Default)]
    struct Host {
        scripts: HashMap<Vec<u8>, VecDeque<Step>>,
        statements: Vec<Option<Statement>>,
        prepared: Vec<(Vec<u8>, PrepareFlags)>,
        executed: Vec<(Vec<u8>, Bindings)>,
        resets: Vec<StatementId>,
        closed: Vec<StatementId>,
        docsize_rows: BTreeMap<i64, (Value, Value)>,
        last_rowid: i64,
        prepare_errors: VecDeque<DbError>,
        reset_results: VecDeque<DbResult<()>>,
        finalize_error: Option<DbError>,
    }

    impl Host {
        fn script(&mut self, sql: &[u8], steps: impl IntoIterator<Item = Step>) {
            self.scripts
                .insert(sql.to_vec(), steps.into_iter().collect());
        }

        fn statement(&mut self, stmt: StatementId) -> &mut Statement {
            self.statements[stmt.0 as usize].as_mut().unwrap()
        }

        fn executions(&self, prefix: &[u8]) -> Vec<&Bindings> {
            self.executed
                .iter()
                .filter_map(|(sql, args)| sql.starts_with(prefix).then_some(args))
                .collect()
        }
    }

    impl SqlHost for Host {
        fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>> {
            self.prepared.push((sql.to_vec(), flags));
            if let Some(error) = self.prepare_errors.pop_front() {
                return Err(error);
            }
            let id = StatementId(self.statements.len().try_into().unwrap());
            self.statements.push(Some(Statement {
                sql: sql.to_vec(),
                steps: self.scripts.remove(sql).unwrap_or_default(),
                row: Vec::new(),
                binds: Bindings::new(),
            }));
            Ok(Some(id))
        }

        fn bind(
            &mut self,
            stmt: StatementId,
            parameter: VariableNumber,
            value: &Value,
        ) -> DbResult<()> {
            self.statement(stmt).binds.insert(parameter, value.clone());
            Ok(())
        }

        fn step(&mut self, stmt: StatementId) -> DbResult<StepOutcome> {
            let statement = self.statement(stmt);
            let sql = statement.sql.clone();
            let binds = statement.binds.clone();
            let outcome = match statement.steps.pop_front().unwrap_or(Ok(None)) {
                Ok(Some(row)) => {
                    statement.row = row;
                    StepOutcome::Row
                }
                Ok(None) => StepOutcome::Done,
                Err(error) => {
                    self.executed.push((sql, binds));
                    return Err(error);
                }
            };
            if sql.starts_with(b"INSERT INTO") || sql.starts_with(b"REPLACE INTO") {
                self.last_rowid = match binds.get(&1) {
                    Some(Value::Integer(rowid)) => *rowid,
                    _ => self.last_rowid + 1,
                };
            }
            if sql == b"REPLACE INTO 'main'.'t_docsize' VALUES(?,?,?)" {
                self.docsize_rows.insert(
                    self.last_rowid,
                    (
                        binds.get(&2).cloned().unwrap_or(Value::Null),
                        binds.get(&3).cloned().unwrap_or(Value::Null),
                    ),
                );
            }
            self.executed.push((sql, binds));
            Ok(outcome)
        }

        fn column(&self, stmt: StatementId, column: usize) -> DbResult<&Value> {
            Ok(&self.statements[stmt.0 as usize].as_ref().unwrap().row[column].value)
        }

        fn column_value(&self, stmt: StatementId, column: usize) -> DbResult<FunctionValue<'_>> {
            Ok(
                self.statements[stmt.0 as usize].as_ref().unwrap().row[column]
                    .live
                    .callback_value(),
            )
        }

        fn column_blob(&mut self, stmt: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
            self.statement(stmt).row[column].live.value_blob()
        }

        fn column_text(&mut self, stmt: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
            let cell = &mut self.statement(stmt).row[column];
            cell.live.value_text(Encoding::Utf8)?;
            cell.value = cell.live.callback_value().copy_cell()?.into_value()?;
            cell.live.value_text(Encoding::Utf8)
        }

        fn reset(&mut self, stmt: StatementId) -> DbResult<()> {
            self.statement(stmt).row.clear();
            self.resets.push(stmt);
            self.reset_results.pop_front().unwrap_or(Ok(()))
        }

        fn clear_bindings(&mut self, stmt: StatementId) -> DbResult<()> {
            self.statement(stmt).binds.clear();
            Ok(())
        }

        fn finalize(&mut self, stmt: StatementId) -> DbResult<()> {
            assert!(self.statements[stmt.0 as usize].take().is_some());
            self.closed.push(stmt);
            self.finalize_error.take().map_or(Ok(()), Err)
        }

        fn last_insert_rowid(&self) -> i64 {
            self.last_rowid
        }

        fn set_last_insert_rowid(&mut self, rowid: i64) {
            self.last_rowid = rowid;
        }

        fn changes(&self) -> i64 {
            unreachable!()
        }

        fn blob_open(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            _: i64,
            _: BlobMode,
        ) -> DbResult<BlobId> {
            unreachable!()
        }

        fn blob_reopen(&mut self, _: BlobId, _: i64) -> DbResult<()> {
            unreachable!()
        }

        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            unreachable!()
        }

        fn blob_read(&mut self, _: BlobId, _: usize, _: &mut [u8]) -> DbResult<()> {
            unreachable!()
        }

        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }

        fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
            unreachable!()
        }
    }

    #[derive(Default)]
    struct Index {
        rows: i64,
        sizes: Vec<i64>,
        writes: Vec<(i32, i32, Vec<u8>)>,
        begins: Vec<(bool, i64)>,
        tombstones: Vec<(i64, i64)>,
        saved: Vec<u8>,
        checksum: Option<Option<u64>>,
        cookie: Option<i32>,
        origin_error: Option<DbError>,
        sync_error: Option<DbError>,
    }

    impl Fts5StorageIndex for Index {
        fn get_averages(
            &mut self,
            _: &mut dyn SqlHost,
            _: &Fts5Config,
            rows: &mut i64,
            sizes: &mut [i64],
        ) -> DbResult<()> {
            *rows = self.rows;
            for (i, size) in sizes.iter_mut().enumerate() {
                *size = self.sizes.get(i).copied().unwrap_or_default();
            }
            Ok(())
        }

        fn set_averages(
            &mut self,
            _: &mut dyn SqlHost,
            _: &Fts5Config,
            record: &[u8],
        ) -> DbResult<()> {
            self.saved = record.to_vec();
            let (rows, width) = fts5_get_varint(record).unwrap();
            self.rows = rows as i64;
            let mut remaining = &record[usize::from(width)..];
            self.sizes.clear();
            while !remaining.is_empty() {
                let (size, width) = fts5_get_varint(remaining)?;
                self.sizes.push(size as i64);
                remaining = &remaining[usize::from(width)..];
            }
            Ok(())
        }

        fn begin_write(
            &mut self,
            _: &mut dyn SqlHost,
            _: &mut Fts5Config,
            _: Encoding,
            delete: bool,
            rowid: i64,
        ) -> DbResult<()> {
            self.begins.push((delete, rowid));
            Ok(())
        }

        fn write(&mut self, _: &Fts5Config, col: i32, pos: i32, term: &[u8]) -> DbResult<()> {
            self.writes.push((col, pos, term.to_vec()));
            Ok(())
        }

        fn get_origin(
            &mut self,
            _: &mut dyn SqlHost,
            _: &mut Fts5Config,
            _: Encoding,
        ) -> DbResult<i64> {
            self.origin_error.take().map_or(Ok(9), Err)
        }

        fn contentless_delete(
            &mut self,
            _: &mut dyn SqlHost,
            _: &mut Fts5Config,
            _: Encoding,
            origin: i64,
            rowid: i64,
        ) -> DbResult<()> {
            self.tombstones.push((origin, rowid));
            Ok(())
        }

        fn read_cookie(&mut self, _: &mut dyn SqlHost, _: &Fts5Config) -> DbResult<Option<i32>> {
            Ok(self.cookie)
        }

        fn set_cookie(&mut self, _: &mut dyn SqlHost, _: &Fts5Config, cookie: i32) -> DbResult<()> {
            self.cookie = Some(cookie);
            Ok(())
        }

        fn reinit(&mut self, _: &mut dyn SqlHost, config: &Fts5Config) -> DbResult<()> {
            self.rows = 0;
            self.sizes.clear();
            self.cookie = Some(config.settings.cookie);
            Ok(())
        }

        fn optimize(
            &mut self,
            _: &mut dyn SqlHost,
            _: &mut Fts5Config,
            _: Encoding,
        ) -> DbResult<()> {
            unreachable!()
        }

        fn merge(
            &mut self,
            _: &mut dyn SqlHost,
            _: &mut Fts5Config,
            _: Encoding,
            _: i32,
        ) -> DbResult<()> {
            unreachable!()
        }

        fn reset(&mut self, _: &mut dyn SqlHost, _: &Fts5Config) -> DbResult<()> {
            unreachable!()
        }

        fn sync(
            &mut self,
            host: &mut dyn SqlHost,
            _: &mut Fts5Config,
            _: Encoding,
        ) -> DbResult<()> {
            host.set_last_insert_rowid(99);
            self.sync_error.take().map_or(Ok(()), Err)
        }

        fn rollback(&mut self, _: &mut dyn SqlHost) -> DbResult<()> {
            Ok(())
        }

        fn integrity_check(
            &mut self,
            _: &mut dyn SqlHost,
            _: &mut Fts5Config,
            _: Encoding,
            expected: Option<u64>,
        ) -> DbResult<()> {
            self.checksum = Some(expected);
            Ok(())
        }
    }

    struct Tokenizer;

    impl Fts5Tokenizer for Tokenizer {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            assert_eq!(input.mode, Fts5TokenizeMode::Document);
            for word in input
                .text
                .split(|&b| b == b' ')
                .filter(|word| !word.is_empty())
            {
                if word == b"!" {
                    return Err(DbError::new(ResultCode::ABORT, "tokenizer stopped"));
                }
                if word == b"stop" {
                    return Ok(ControlFlow::Break(()));
                }
                let (word, flags) = word
                    .strip_prefix(b"+")
                    .map_or((word, 0), |word| (word, Fts5Token::COLOCATED));
                let combined;
                let text = if let Some(locale) = input.locale {
                    combined = [locale, b"/", word].concat();
                    &combined
                } else {
                    word
                };
                if emit(Fts5Token {
                    text,
                    start: 0,
                    end: word.len(),
                    flags,
                })?
                .is_break()
                {
                    return Ok(ControlFlow::Break(()));
                }
            }
            Ok(ControlFlow::Continue(()))
        }
    }

    fn load(_: Option<&[u8]>, _: &[&[u8]]) -> DbResult<(Fts5TokenizerInstance, Fts5Pattern)> {
        Ok((
            Fts5TokenizerInstance::V2(Box::new(Tokenizer)),
            Fts5Pattern::None,
        ))
    }

    fn context<'a>(
        host: &'a mut Host,
        config: &'a mut Fts5Config,
        state: &'a mut Fts5ConfigState,
        loader: &'a mut Fts5StorageTokenizerLoader<'a>,
    ) -> Fts5StorageContext<'a> {
        Fts5StorageContext {
            host,
            config,
            state,
            locale_header: &HEADER,
            load_tokenizer: loader,
        }
    }

    fn text(bytes: &[u8]) -> Value {
        text_value(bytes).unwrap()
    }

    fn row(values: impl IntoIterator<Item = Value>) -> Step {
        Ok(Some(values.into_iter().map(Cell::from).collect()))
    }

    #[test]
    fn saved_nochange_blob_preserves_encoding_for_index_and_bytes_for_content() {
        let (mut config, mut state) =
            Fts5Config::parse(&[b"fts5", b"main", b"t", b"x", b"locale=1"]).unwrap();
        let mut host = Host::default();
        let blob_bytes = vec![b'A', 0, 0, 0];
        let mut live = Mem::from_value(
            Value::Text {
                bytes: blob_bytes.clone(),
                encoding: Encoding::Utf16Le,
            },
            Default::default(),
        );
        live.cast(Affinity::Blob, Encoding::Utf16Le).unwrap();
        host.script(
            b"SELECT T.'rowid', T.c0, T.l0 FROM 'main'.'t_content' T WHERE T.'rowid'=?",
            [Ok(Some(vec![
                Value::Integer(5).into(),
                Cell::live(live),
                text(b"fr").into(),
            ]))],
        );
        let mut index = Index {
            rows: 1,
            sizes: vec![1],
            ..Index::default()
        };
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();
        storage.delete(&mut ctx, &mut index, 5, None, true).unwrap();
        let nochange = Mem::from_value(Value::NoChange, Default::default());
        let values = [nochange.callback_value()];
        assert_eq!(
            storage
                .content_insert(&mut ctx, false, &Value::Integer(5), &values)
                .unwrap(),
            5
        );
        storage
            .index_insert(&mut ctx, &mut index, &values, 5)
            .unwrap();
        storage.release_delete_row(ctx.host).unwrap();
        storage.sync(&mut index, ctx.config, ctx.host).unwrap();
        assert_eq!(
            index.writes,
            vec![(-1, 0, b"fr/A\0".to_vec()), (0, 0, b"fr/A\0".to_vec())]
        );
        assert_eq!(index.saved, [1, 1]);
        let args = host.executions(b"INSERT INTO 'main'.'t_content'");
        assert_eq!(args[0].get(&2), Some(&Value::Blob(blob_bytes)));
        assert_eq!(args[0].get(&3), Some(&text(b"fr")));
        assert_eq!(host.last_rowid, 5);
    }

    #[test]
    fn saved_nochange_real_keeps_live_precision_and_cached_text_after_delete() {
        let (mut config, mut state) =
            Fts5Config::parse(&[b"fts5", b"main", b"t", b"x", b"y"]).unwrap();
        let digits = ValueFloatDigits::new(3);
        let number = Value::Real(1.2345678901234567);
        let cold = Mem::from_value(number.clone(), Default::default())
            .with_live_float_digits(digits.clone());
        let mut cached = Mem::from_value(number.clone(), Default::default())
            .with_live_float_digits(digits.clone());
        assert_eq!(
            cached.value_text(Encoding::Utf8).unwrap(),
            Some(&b"1.23"[..])
        );
        digits.set(6);

        let mut host = Host::default();
        host.script(
            b"SELECT T.'rowid', T.c0, T.c1 FROM 'main'.'t_content' T WHERE T.'rowid'=?",
            [Ok(Some(vec![
                Value::Integer(5).into(),
                Cell::live(cold),
                Cell::live(cached),
            ]))],
        );
        let mut index = Index {
            rows: 1,
            sizes: vec![1, 1],
            ..Index::default()
        };
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();
        storage.delete(&mut ctx, &mut index, 5, None, true).unwrap();

        digits.set(4);
        let nochange = Mem::from_value(Value::NoChange, Default::default());
        let values = [nochange.callback_value(); 2];
        storage
            .content_insert(&mut ctx, false, &Value::Integer(5), &values)
            .unwrap();
        storage
            .index_insert(&mut ctx, &mut index, &values, 5)
            .unwrap();
        storage.release_delete_row(ctx.host).unwrap();

        assert_eq!(
            index.writes,
            [
                (-1, 0, b"1.2345678901234567".to_vec()),
                (-1, 0, b"1.23".to_vec()),
                (0, 0, b"1.235".to_vec()),
                (1, 0, b"1.23".to_vec()),
            ]
        );
        let args = host.executions(b"INSERT INTO 'main'.'t_content'");
        assert_eq!(
            (args[0].get(&2), args[0].get(&3)),
            (Some(&number), Some(&number))
        );
    }

    #[test]
    fn delete_with_explicit_real_uses_detached_precision() {
        let (mut config, mut state) =
            Fts5Config::parse(&[b"fts5", b"main", b"t", b"x", b"content=''"]).unwrap();
        let value = Mem::from_value(Value::Real(1.2345678901234567), Default::default())
            .with_live_float_digits(ValueFloatDigits::new(3));
        let mut host = Host::default();
        let mut index = Index {
            rows: 1,
            sizes: vec![1],
            ..Index::default()
        };
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();
        storage
            .delete(
                &mut ctx,
                &mut index,
                5,
                Some(&[value.callback_value()]),
                false,
            )
            .unwrap();
        assert_eq!(index.writes, [(-1, 0, b"1.2345678901234567".to_vec())]);
    }

    #[test]
    fn contentless_rowid_reservation_retains_bound_origin_on_tokenizer_failure() {
        let (mut config, mut state) = Fts5Config::parse(&[
            b"fts5",
            b"main",
            b"t",
            b"x",
            b"content=''",
            b"contentless_delete=1",
        ])
        .unwrap();
        let mut host = Host::default();
        let mut index = Index::default();
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();

        let document = Mem::from_value(text(b"hello"), Default::default());
        let values = [document.callback_value()];
        let rowid = storage
            .content_insert(&mut ctx, false, &Value::Integer(5), &values)
            .unwrap();
        storage
            .index_insert(&mut ctx, &mut index, &values, rowid)
            .unwrap();

        let bad = Mem::from_value(text(b"!"), Default::default());
        let values = [bad.callback_value()];
        let rowid = storage
            .content_insert(&mut ctx, false, &Value::Null, &values)
            .unwrap();
        assert_eq!(rowid, 6);
        assert_eq!(
            storage.index_insert(&mut ctx, &mut index, &values, rowid),
            Err(DbError::new(ResultCode::ABORT, "tokenizer stopped"))
        );
        assert!(storage.tokenize_error());
        assert_eq!(
            host.docsize_rows,
            BTreeMap::from([
                (5, (Value::Blob(vec![1]), Value::Integer(9))),
                (6, (Value::Null, Value::Integer(9))),
            ])
        );
    }

    #[test]
    fn contentless_rowid_reservation_uses_zero_after_origin_lookup_failure() {
        let (mut config, mut state) = Fts5Config::parse(&[
            b"fts5",
            b"main",
            b"t",
            b"x",
            b"content=''",
            b"contentless_delete=1",
        ])
        .unwrap();
        let mut host = Host::default();
        let mut index = Index::default();
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();

        let document = Mem::from_value(text(b"hello"), Default::default());
        let values = [document.callback_value()];
        storage
            .index_insert(&mut ctx, &mut index, &values, 5)
            .unwrap();

        let origin_error = DbError::new(ResultCode::IOERR, "origin lookup failed");
        index.origin_error = Some(origin_error.clone());
        assert_eq!(
            storage.index_insert(&mut ctx, &mut index, &values, 7),
            Err(origin_error)
        );
        assert!(!storage.tokenize_error());

        let bad = Mem::from_value(text(b"!"), Default::default());
        let values = [bad.callback_value()];
        let rowid = storage
            .content_insert(&mut ctx, false, &Value::Null, &values)
            .unwrap();
        assert_eq!(rowid, 6);
        assert_eq!(
            storage.index_insert(&mut ctx, &mut index, &values, rowid),
            Err(DbError::new(ResultCode::ABORT, "tokenizer stopped"))
        );
        assert!(storage.tokenize_error());
        assert_eq!(
            host.docsize_rows,
            BTreeMap::from([
                (5, (Value::Blob(vec![1]), Value::Integer(9))),
                (6, (Value::Null, Value::Integer(0))),
            ])
        );
    }

    #[test]
    fn contentless_delete_only_tombstones_known_origins_and_rejects_bad_docsize() {
        let (mut config, mut state) = Fts5Config::parse(&[
            b"fts5",
            b"main",
            b"t",
            b"x",
            b"content=''",
            b"contentless_delete=1",
        ])
        .unwrap();
        let mut host = Host::default();
        host.script(
            b"SELECT sz,origin FROM 'main'.'t_docsize' WHERE id=?",
            [
                Ok(None),
                row([Value::Blob(vec![0x80]), Value::Integer(9)]),
                row([Value::Blob(vec![3]), Value::Integer(9)]),
            ],
        );
        let mut index = Index {
            rows: 2,
            sizes: vec![5],
            ..Index::default()
        };
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, true).unwrap();
        storage
            .delete(&mut ctx, &mut index, -1, None, false)
            .unwrap();
        assert!(index.tombstones.is_empty());
        assert_eq!(
            storage
                .delete(&mut ctx, &mut index, 7, None, false)
                .unwrap_err()
                .code,
            FTS5_CORRUPT
        );
        storage
            .delete(&mut ctx, &mut index, 7, None, false)
            .unwrap();
        assert_eq!(index.tombstones, [(9, 7)]);
        assert!(index.writes.is_empty());
        assert_eq!(
            storage.size(ctx.host, ctx.config, &mut index, -1).unwrap(),
            2
        );
        assert_eq!(
            storage.row_count(ctx.host, ctx.config, &mut index).unwrap(),
            1
        );
        storage.rollback(&mut index, ctx.host).unwrap();
        assert_eq!(
            storage.row_count(ctx.host, ctx.config, &mut index).unwrap(),
            2
        );
        assert_eq!(
            host.executions(b"DELETE FROM 'main'.'t_docsize' WHERE")
                .len(),
            2
        );
        assert_eq!(
            host.executions(
                b"CREATE TABLE 'main'.'t_docsize'(id INTEGER PRIMARY KEY, sz BLOB, origin INTEGER)"
            )
            .len(),
            1
        );
    }

    #[test]
    fn external_rebuild_and_integrity_agree_on_prefixes_and_colocated_token_counts() {
        let (mut config, mut state) = Fts5Config::parse(&[
            b"fts5",
            b"main",
            b"t",
            b"x",
            b"y",
            b"content='docs'",
            b"content_rowid='id'",
            b"detail=none",
            b"prefix=1",
            b"locale=1",
        ])
        .unwrap();
        let mut host = Host::default();
        let wrapped = Value::Blob([HEADER.as_slice(), b"fr\0a +a ab"].concat());
        let scan = config.content_table.as_ref().unwrap();
        let query = [
            b"SELECT ".as_slice(),
            &config.content_expressions,
            b" FROM ",
            scan,
            b" AS T",
        ]
        .concat();
        host.script(
            &query,
            [
                row([Value::Integer(42), wrapped.clone(), text(b"abc")]),
                Ok(None),
                row([Value::Integer(42), wrapped.clone(), text(b"abc")]),
                Ok(None),
                row([Value::Integer(42), wrapped, text(b"abc")]),
            ],
        );
        host.script(
            b"SELECT sz FROM 'main'.'t_docsize' WHERE id=?",
            [
                row([Value::Blob(vec![2, 1])]),
                row([Value::Blob(vec![2, 1, 0])]),
            ],
        );
        host.script(
            b"SELECT count(*) FROM 'main'.'t_docsize'",
            [row([Value::Integer(1)])],
        );
        let mut index = Index {
            cookie: Some(9),
            ..Index::default()
        };
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();
        storage.rebuild(&mut ctx, &mut index).unwrap();
        assert_eq!(ctx.config.settings.cookie, 10);
        assert_eq!(index.saved, [1, 2, 1]);
        assert_eq!(index.begins, [(false, 42)]);
        assert_eq!(
            index.writes,
            [
                (0, 0, b"fr/a".to_vec()),
                (0, 0, b"fr/a".to_vec()),
                (0, 1, b"fr/ab".to_vec()),
                (1, 0, b"abc".to_vec())
            ]
        );
        storage.integrity(&mut ctx, &mut index, 0).unwrap();
        assert_eq!(index.checksum, Some(None));
        storage.integrity(&mut ctx, &mut index, 1).unwrap();
        let checksum = [
            (0, b"fr/a".as_slice()),
            (0, b"fr/ab"),
            (0, b"abc"),
            (1, b"f"),
            (1, b"a"),
        ]
        .iter()
        .fold(0, |sum, &(i, term)| {
            sum ^ sqlite3_fts5_index_entry_cksum(42, 0, 0, i, term)
        });
        assert_eq!(index.checksum, Some(Some(checksum)));
        assert_eq!(
            storage.integrity(&mut ctx, &mut index, 1).unwrap_err().code,
            FTS5_CORRUPT
        );
        assert!(!storage.tokenize_error());
        let args = host.executions(b"REPLACE INTO 'main'.'t_docsize'");
        assert_eq!(args[0].get(&2), Some(&Value::Blob(vec![2, 1])));
    }

    #[test]
    fn tokenizer_failure_is_one_shot_and_sync_preserves_last_rowid_on_failure() {
        let (mut config, mut state) = Fts5Config::parse(&[
            b"fts5",
            b"main",
            b"t",
            b"x",
            b"columnsize=0",
            b"content='docs'",
        ])
        .unwrap();
        let mut host = Host {
            last_rowid: 17,
            ..Host::default()
        };
        let mut index = Index::default();
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();
        let value = Mem::from_value(text(b"abc !"), Default::default());
        let values = [value.callback_value()];
        assert_eq!(
            storage
                .content_insert(&mut ctx, false, &Value::Null, &values)
                .unwrap_err()
                .code,
            ResultCode::MISMATCH
        );
        assert_eq!(
            storage
                .index_insert(&mut ctx, &mut index, &values, 5)
                .unwrap_err()
                .code,
            ResultCode::ABORT
        );
        assert_eq!(index.writes, [(0, 0, b"abc".to_vec())]);
        assert!(storage.tokenize_error());
        assert!(!storage.tokenize_error());
        storage.rollback(&mut index, ctx.host).unwrap();
        let failure = DbError::new(ResultCode::IOERR, "index sync failed");
        index.sync_error = Some(failure.clone());
        assert_eq!(storage.sync(&mut index, ctx.config, ctx.host), Err(failure));
        assert_eq!(ctx.host.last_insert_rowid(), 17);
    }

    #[test]
    fn cached_docsize_delete_resets_and_stops_before_deleting_content_on_failure() {
        const DELETE: &[u8] = b"DELETE FROM 'main'.'t_docsize' WHERE id=?";
        const LOOKUP: &[u8] = b"SELECT T.'rowid', T.c0 FROM 'main'.'t_content' T WHERE T.'rowid'=?";
        let step_error = DbError::new(ResultCode::CONSTRAINT_TRIGGER, "docsize trigger failed");
        let reset_error = DbError::new(ResultCode::IOERR, "docsize reset failed");
        let (mut config, mut state) = Fts5Config::parse(&[b"fts5", b"main", b"t", b"x"]).unwrap();
        let mut host = Host {
            reset_results: [Ok(()), Err(reset_error.clone())].into(),
            ..Host::default()
        };
        host.script(LOOKUP, [row([Value::Integer(5), text(b"hello")])]);
        host.script(DELETE, [Err(step_error.clone())]);
        let mut index = Index {
            rows: 1,
            sizes: vec![1],
            ..Index::default()
        };
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();
        let stmt = storage
            .get_stmt(&mut ctx, Fts5StorageStatement::DeleteDocsize)
            .unwrap();

        assert_eq!(
            storage.delete(&mut ctx, &mut index, 5, None, true),
            Err(reset_error)
        );
        let saved = storage.saved_row.unwrap();
        storage.release_delete_row(ctx.host).unwrap();

        assert_eq!(host.resets, [stmt, stmt, saved]);
        assert_eq!(
            host.prepared
                .iter()
                .map(|(sql, _)| sql.as_slice())
                .collect::<Vec<_>>(),
            [DELETE, LOOKUP]
        );
        assert_eq!(
            host.executed
                .iter()
                .map(|(sql, _)| sql.as_slice())
                .collect::<Vec<_>>(),
            [LOOKUP, DELETE]
        );
    }

    #[test]
    fn document_tokenizer_done_stops_insertion_before_docsize_and_marks_failure() {
        let (mut config, mut state) = Fts5Config::parse(&[b"fts5", b"main", b"t", b"x"]).unwrap();
        let mut host = Host::default();
        let mut index = Index::default();
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();
        let value = Mem::from_value(text(b"one stop two"), Default::default());
        assert_eq!(
            storage.index_insert(&mut ctx, &mut index, &[value.callback_value()], 5),
            Err(crate::types::standard_error(ResultCode::DONE))
        );
        assert!(storage.tokenize_error());
        assert_eq!(index.writes.len(), 1);
        assert!(host.executed.is_empty());
    }

    #[test]
    fn delete_all_finalizes_failed_shadow_sql_and_skips_later_writes() {
        const DELETE_DATA: &[u8] = b"DELETE FROM 'main'.'t_data';";
        let step_error = DbError::new(ResultCode::IOERR_NOMEM, "data delete failed");
        let finalize_error = DbError::new(ResultCode::IOERR, "data finalize failed");
        for (step, expected) in [
            (Err(step_error), finalize_error.clone()),
            (Ok(None), finalize_error.clone()),
        ] {
            let (mut config, mut state) =
                Fts5Config::parse(&[b"fts5", b"main", b"t", b"x"]).unwrap();
            let mut host = Host {
                finalize_error: Some(finalize_error.clone()),
                ..Host::default()
            };
            host.script(DELETE_DATA, [step]);
            let mut index = Index::default();
            let mut loader = load;
            let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
            let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();

            assert_eq!(storage.delete_all(&mut ctx, &mut index), Err(expected));
            assert_eq!(host.closed, [StatementId(0)]);
            assert!(host.statements[0].is_none());
            assert_eq!(host.prepared.len(), 1);
            assert_eq!(host.executed.len(), 1);
            assert_eq!(host.executed[0].0, DELETE_DATA);
            assert_eq!(index.cookie, None);
        }
    }

    #[test]
    fn delete_all_continues_after_step_error_when_finalize_succeeds() {
        const DELETE_DATA: &[u8] = b"DELETE FROM 'main'.'t_data';";
        let (mut config, mut state) = Fts5Config::parse(&[b"fts5", b"main", b"t", b"x"]).unwrap();
        let mut host = Host::default();
        host.script(
            DELETE_DATA,
            [Err(DbError::new(ResultCode::BUSY, "data delete step"))],
        );
        let mut index = Index::default();
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();

        storage.delete_all(&mut ctx, &mut index).unwrap();

        assert_eq!(
            host.closed,
            [StatementId(0), StatementId(1), StatementId(2)]
        );
        assert_eq!(
            host.executed
                .iter()
                .map(|(sql, _)| sql.as_slice())
                .collect::<Vec<_>>(),
            [
                DELETE_DATA,
                b"DELETE FROM 'main'.'t_idx';",
                b"DELETE FROM 'main'.'t_docsize';",
                b"REPLACE INTO 'main'.'t_config' VALUES(?,?)",
            ]
        );
    }

    #[test]
    fn statement_cache_separates_cursor_leases_and_remaps_only_internal_prepare_errors() {
        let (mut config, mut state) =
            Fts5Config::parse(&[b"fts5", b"ma'in", b"t'1", b"x"]).unwrap();
        let bad_collation = DbError::from_bytes(
            ResultCode::ERROR_MISSING_COLLSEQ,
            b"no such collation: \xff".as_slice(),
        );
        let bad_content = DbError::new(ResultCode::ERROR, "missing content table");
        let mut host = Host {
            prepare_errors: [
                DbError::new(ResultCode::ERROR, "missing docsize table"),
                bad_collation.clone(),
                bad_content.clone(),
            ]
            .into(),
            ..Host::default()
        };
        let mut loader = load;
        let mut ctx = context(&mut host, &mut config, &mut state, &mut loader);
        let mut storage = Fts5Storage::open(&mut ctx, Encoding::Utf8, false).unwrap();
        assert_eq!(
            storage.docsize(&mut ctx, 1, &mut [0]),
            Err(DbError::new(
                FTS5_CORRUPT,
                "database disk image is malformed"
            ))
        );
        assert_eq!(storage.docsize(&mut ctx, 1, &mut [0]), Err(bad_collation));
        assert_eq!(
            storage.stmt(&mut ctx, Fts5StorageStatement::ScanDesc),
            Err(bad_content)
        );
        assert!(!ctx.state.preparing);
        let a = storage
            .stmt(&mut ctx, Fts5StorageStatement::ScanDesc)
            .unwrap();
        let b = storage
            .stmt(&mut ctx, Fts5StorageStatement::ScanDesc)
            .unwrap();
        assert_ne!(a, b);
        storage
            .stmt_release(ctx.host, Fts5StorageStatement::ScanDesc, a)
            .unwrap();
        storage
            .stmt_release(ctx.host, Fts5StorageStatement::ScanDesc, b)
            .unwrap();
        let c = storage
            .stmt(&mut ctx, Fts5StorageStatement::ScanDesc)
            .unwrap();
        assert_eq!(a, c);
        storage
            .stmt_release(ctx.host, Fts5StorageStatement::ScanDesc, c)
            .unwrap();
        storage.close(ctx.host).unwrap();
        assert_eq!(host.closed, [b, a]);
        let (sql, flags) = &host.prepared[0];
        assert_eq!(sql, b"SELECT sz FROM 'ma''in'.'t''1_docsize' WHERE id=?");
        assert!(flags.contains(PrepareFlags::NO_VTAB));
        let (sql, flags) = &host.prepared[3];
        assert_eq!(sql, b"SELECT T.'rowid', T.c0 FROM 'ma''in'.'t''1_content' T WHERE T.'rowid' <= ? AND T.'rowid' >= ? ORDER BY T.'rowid' DESC");
        assert!(!flags.contains(PrepareFlags::NO_VTAB));
        assert!(flags.contains(PrepareFlags::FROM_DDL));
    }
}
