#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::sync::Arc;

use compiler::build::SchemaLoadRow;
use compiler::{
    prepare_first, CompileHost, CompileOptions, CompileOutput, CompileStatement, ReprepareMode,
};
use core::malloc::ConnectionMemory;
use core::sqliteint::{
    schema_table, DbError, DbFlags, DbId, DbResult, Encoding, IndexId, InitData, InterruptFlag,
    OpenState, Parse, ParseCleanup, PrepareFlags, ResultCode, SchemaFlags, SchemaId,
    SchemaLoadState, StatementId, INITFLAG_ALTER_MASK, SQLITE_MAX_FILE_FORMAT, SQLITE_UTF16NATIVE,
};
use core::sqlitelimit::{SQLITE_DEFAULT_CACHE_SIZE, SQLITE_MAX_VDBE_OP};
use core::utf::{utf16_byte_len, utf16_to_utf8, utf8_char_len};
use core::util::{fault_sim, get_uint32};
use storage::btmutex::BtreeGuard;
use storage::btree::mutation::{get_meta, is_readonly};
use storage::btree::{
    Btree, BTREE_DEFAULT_CACHE_SIZE, BTREE_FILE_FORMAT, BTREE_SCHEMA_VERSION, BTREE_TEXT_ENCODING,
};
use syntax::tokenize::ParseOptions;
use vm::vdbeaux::part_01::PreparedCode;
use vm::vdbeaux::part_02::ReprepareInput;
use vm::vdbeint::{ExplainMode, PREPARE_SAVESQL};

use super::legacy::{c_string, join_sql, out_of_memory, quote_sql, sqlite3_exec, ExecHost};

pub const SQLITE_MAX_PREPARE_RETRY: usize = 25;
const PREPARE_MASK: u8 = 0x3f;
const LIMIT_LENGTH: usize = 0;
pub(crate) const LIMIT_SQL_LENGTH: usize = 1;
const LIMIT_VDBE_OP: usize = 5;
const LIMIT_PARSER_DEPTH: usize = 12;
const LIMIT_SCHEMA: usize = 13;

pub trait PrepareHost: CompileHost {
    /// Connection admission also covers UTF-16 conversion and API exit.
    fn with_prepare<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T;
    /// Take ordered B-tree admission across all attempts without keeping
    /// Rust data guards across reentrant callbacks.
    fn with_prepare_btrees<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T;
    fn check_schema_locks(&mut self) -> DbResult<()>;
    fn drain_vtab_disconnects(&mut self) -> DbResult<()>;
    fn reset_schema(&mut self, db: Option<DbId>) -> DbResult<()>;
    /// Drain deferred requests without invalidating unrelated schemas.
    fn process_pending_schema_resets(&mut self) -> DbResult<()> {
        Ok(())
    }
    fn lookaside_for_prepare(&mut self, disable: bool);
    fn prepare_interrupt(&self) -> Option<Arc<InterruptFlag>>;
    fn has_active_vm(&self) -> bool;
    fn reset_prepare_busy_count(&mut self);
    /// Publish the parser span, or retain an offset recorded during this attempt.
    /// Return the API-masked or OOM-adjusted code.
    fn prepare_api_exit(&mut self, error: Option<&DbError>, offset: Option<usize>) -> ResultCode;
}

pub struct Prepared {
    pub code: Option<PreparedCode>,
    /// Byte offset in the supplied SQL (also for native-endian UTF-16).
    pub tail: usize,
}

#[derive(Debug)]
pub struct PrepareError {
    pub error: DbError,
    pub tail: Option<usize>,
    pub error_offset: Option<usize>,
}

pub type PrepareResult = Result<Prepared, PrepareError>;

impl From<DbError> for PrepareError {
    fn from(error: DbError) -> Self {
        Self {
            error,
            tail: None,
            error_offset: None,
        }
    }
}

fn check_prepare_input(host: &impl PrepareHost, sql: Option<&[u8]>) -> DbResult<()> {
    if host.connection().open_state != OpenState::Open || sql.is_none() {
        return Err(DbError::new(
            ResultCode::MISUSE,
            "invalid connection or SQL input",
        ));
    }
    Ok(())
}

pub(crate) fn parser_options<'a>(
    host: &impl PrepareHost,
    flags: u8,
    interrupt: Option<&'a InterruptFlag>,
) -> ParseOptions<'a> {
    let view = host.connection();
    ParseOptions {
        sql_length_limit: view.limits[LIMIT_SQL_LENGTH] as usize,
        error_length_limit: view.limits[LIMIT_LENGTH] as u32,
        parser_depth_limit: view.limits[LIMIT_PARSER_DEPTH],
        comments_enabled: view.flags.contains(core::sqliteint::ConnectionFlags::COMMENTS),
        prep_flags: flags,
        interrupt,
        active_vms: host.has_active_vm(),
        ..ParseOptions::default()
    }
}

fn prepare_attempt(
    host: &mut impl PrepareHost,
    sql: &[u8],
    n_bytes: i32,
    flags: u8,
    reprepare: Option<(StatementId, ReprepareMode)>,
) -> PrepareResult {
    host.diagnostics().record_error_byte_offset(None);
    if host
        .connection_memory()
        .is_some_and(ConnectionMemory::malloc_failed)
    {
        return Err(out_of_memory().into());
    }
    host.check_schema_locks()?;
    host.drain_vtab_disconnects()?;
    let view = host.connection();
    let sql_limit = view.limits[LIMIT_SQL_LENGTH] as usize;
    let terminated = n_bytes < 0 || sql.last() == Some(&0);
    if !terminated && sql.len() > sql_limit {
        return Err(DbError::new(ResultCode::TOOBIG, "statement too long").into());
    }
    let persistent = flags & PrepareFlags::PERSISTENT.0 as u8 != 0;
    if persistent {
        host.lookaside_for_prepare(true);
    }
    let bounded = match (terminated, host.connection_memory()) {
        (false, Some(memory)) => memory.allocate(sql.len() + 1).map(|mut buffer| {
            buffer.as_mut()[..sql.len()].copy_from_slice(sql);
            buffer.as_mut()[sql.len()] = 0;
            Some(buffer)
        }),
        _ => Ok(None),
    };
    let bounded = match bounded {
        Ok(buffer) => buffer,
        Err(error) => {
            if persistent {
                host.lookaside_for_prepare(false);
            }
            return Err(PrepareError {
                error,
                tail: Some(sql.len()),
                error_offset: None,
            });
        }
    };
    let view = host.connection();
    let interrupt = host.prepare_interrupt();
    let (reprepare, reprepare_mode) = reprepare.unzip();
    let options = CompileOptions {
        parser: parser_options(host, flags, interrupt.as_deref()),
        opcode_limit: (view.limits[LIMIT_VDBE_OP] as usize).min(SQLITE_MAX_VDBE_OP as usize),
        trigger_query_plan: view
            .flags
            .contains(core::sqliteint::ConnectionFlags::TRIGGER_EQP),
        reprepare,
        reprepare_mode,
        ..CompileOptions::default()
    };

    let input = c_string(bounded.as_ref().map_or(sql, |buffer| buffer.as_ref()));
    let CompileOutput {
        tail,
        first_error_span,
        result,
    } = prepare_first(input, host, options);
    let tail = input.len() - tail.len();
    drop(bounded);
    if persistent {
        host.lookaside_for_prepare(false);
    }
    if host
        .connection_memory()
        .is_some_and(ConnectionMemory::malloc_failed)
    {
        return Err(PrepareError {
            error: out_of_memory(),
            tail: Some(tail),
            error_offset: None,
        });
    }
    match result {
        Ok(statement) => Ok(Prepared {
            code: match statement {
                CompileStatement::Program(code) => Some(code),
                CompileStatement::Empty | CompileStatement::SchemaOnly => None,
            },
            tail,
        }),
        Err(error) => Err(PrepareError {
            error: error.error,
            tail: Some(tail),
            error_offset: error.span.or(first_error_span).map(|span| span.start),
        }),
    }
}

fn lock_and_prepare(
    host: &mut impl PrepareHost,
    sql: &[u8],
    n_bytes: i32,
    flags: u8,
    reprepare: Option<(StatementId, ReprepareMode)>,
) -> PrepareResult {
    let mut result = host.with_prepare_btrees(|host| {
        let mut attempts = 0;
        loop {
            match prepare_attempt(host, sql, n_bytes, flags, reprepare) {
                Ok(prepared) => break Ok(prepared),
                Err(mut failure) => {
                    if host
                        .connection_memory()
                        .is_some_and(ConnectionMemory::malloc_failed)
                    {
                        break Err(failure);
                    }
                    attempts += 1;
                    match failure.error.code {
                        ResultCode::ERROR_RETRY if attempts <= SQLITE_MAX_PREPARE_RETRY => continue,
                        ResultCode::SCHEMA => match host.process_pending_schema_resets() {
                            Ok(()) if attempts == 1 => continue,
                            Ok(()) => {}
                            Err(error) => failure.error = error,
                        },
                        _ => {}
                    }
                    break Err(failure);
                }
            }
        }
    });
    let (error, offset) = match &result {
        Ok(_) => (None, None),
        Err(error) => (Some(&error.error), error.error_offset),
    };
    let code = host.prepare_api_exit(error, offset);
    host.reset_prepare_busy_count();
    if code == ResultCode::NOMEM {
        let tail = match &result {
            Ok(prepared) => Some(prepared.tail),
            Err(error) => error.tail,
        };
        return Err(PrepareError {
            error: out_of_memory(),
            tail,
            error_offset: None,
        });
    }
    if let Err(error) = &mut result {
        error.error.code = code;
    }
    result
}

fn prepare8(
    host: &mut impl PrepareHost,
    sql: Option<&[u8]>,
    n_bytes: i32,
    flags: u8,
) -> PrepareResult {
    check_prepare_input(host, sql)?;
    let sql = sql.unwrap_or_default();
    let sql = if n_bytes < 0 {
        sql
    } else {
        sql.get(..n_bytes as usize)
            .ok_or_else(|| DbError::new(ResultCode::MISUSE, "SQL length exceeds input buffer"))?
    };
    host.with_prepare(|host| lock_and_prepare(host, sql, n_bytes, flags, None))
}

pub fn sqlite3_prepare(
    host: &mut impl PrepareHost,
    sql: Option<&[u8]>,
    n_bytes: i32,
) -> PrepareResult {
    prepare8(host, sql, n_bytes, 0)
}

pub fn sqlite3_prepare_v2(
    host: &mut impl PrepareHost,
    sql: Option<&[u8]>,
    n_bytes: i32,
) -> PrepareResult {
    sqlite3_prepare_v3(host, sql, n_bytes, 0)
}

pub fn sqlite3_prepare_v3(
    host: &mut impl PrepareHost,
    sql: Option<&[u8]>,
    n_bytes: i32,
    flags: u32,
) -> PrepareResult {
    prepare8(
        host,
        sql,
        n_bytes,
        PREPARE_SAVESQL | (flags as u8 & PREPARE_MASK),
    )
}

fn utf16_input(sql: &[u8], n_bytes: i32) -> DbResult<&[u8]> {
    let count = if n_bytes < 0 {
        sql.len() & !1
    } else {
        (n_bytes & !1) as usize
    };
    let sql = sql.get(..count).ok_or_else(|| {
        DbError::new(ResultCode::MISUSE, "UTF-16 SQL length exceeds input buffer")
    })?;
    let end = sql
        .as_chunks::<2>()
        .0
        .iter()
        .position(|unit| *unit == [0, 0])
        .map_or(count, |n| n * 2);
    Ok(&sql[..end])
}

fn prepare16(
    host: &mut impl PrepareHost,
    sql: Option<&[u8]>,
    n_bytes: i32,
    flags: u8,
) -> PrepareResult {
    check_prepare_input(host, sql)?;
    let sql = utf16_input(sql.unwrap_or_default(), n_bytes)?;
    host.with_prepare(|host| {
        let utf8 = utf16_to_utf8(sql, SQLITE_UTF16NATIVE).map_err(|mut error| {
            if matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) {
                mark_oom(host);
            }
            error.code = host.prepare_api_exit(Some(&error), None);
            error
        })?;
        let utf16_tail = |tail| utf16_byte_len(sql, utf8_char_len(&utf8, Some(tail)));
        match lock_and_prepare(host, &utf8, -1, flags, None) {
            Ok(mut prepared) => {
                prepared.tail = utf16_tail(prepared.tail);
                Ok(prepared)
            }
            Err(mut failure) => {
                failure.tail = failure.tail.map(utf16_tail);
                Err(failure)
            }
        }
    })
}

pub fn sqlite3_prepare16(
    host: &mut impl PrepareHost,
    sql: Option<&[u8]>,
    n_bytes: i32,
) -> PrepareResult {
    prepare16(host, sql, n_bytes, 0)
}

pub fn sqlite3_prepare16_v2(
    host: &mut impl PrepareHost,
    sql: Option<&[u8]>,
    n_bytes: i32,
) -> PrepareResult {
    sqlite3_prepare16_v3(host, sql, n_bytes, 0)
}

pub fn sqlite3_prepare16_v3(
    host: &mut impl PrepareHost,
    sql: Option<&[u8]>,
    n_bytes: i32,
    flags: u32,
) -> PrepareResult {
    prepare16(
        host,
        sql,
        n_bytes,
        PREPARE_SAVESQL | (flags as u8 & PREPARE_MASK),
    )
}

/// The VM installs this replacement in its original continuation, retaining
/// bindings and counters through `ReadyStatement::replace_program`.
pub fn sqlite3_reprepare(
    host: &mut impl PrepareHost,
    statement: StatementId,
    input: ReprepareInput<'_>,
    explain: Option<ExplainMode>,
) -> DbResult<PreparedCode> {
    let mode = explain.map_or(ReprepareMode::Normal, ReprepareMode::Explain);
    let result = host.with_prepare(|host| {
        lock_and_prepare(
            host,
            input.sql,
            -1,
            input.flags.0 as u8,
            Some((statement, mode)),
        )
    });
    match result {
        Ok(prepared) => prepared.code.ok_or_else(|| {
            DbError::new(
                ResultCode::SCHEMA,
                "retained SQL no longer compiles to a statement",
            )
        }),
        Err(failure) => {
            if failure.error.code == ResultCode::NOMEM {
                mark_oom(host);
            }
            Err(failure.error)
        }
    }
}

fn mark_oom(host: &impl CompileHost) {
    if let Some(memory) = host.connection_memory() {
        memory.oom_fault();
    }
}

pub fn sqlite3_parse_object_init<'sql>(memory: &ConnectionMemory) -> Parse<'sql> {
    let mut parse = Parse::default();
    if memory.malloc_failed() {
        parse.error = Some(out_of_memory());
        parse.errors = 1;
    }
    parse
}

pub fn sqlite3_parse_object_reset(mut parse: Parse<'_>, mut resume_lookaside: impl FnMut()) {
    drop(parse.table_locks);
    for cleanup in parse.cleanup.drain(..).rev() {
        cleanup.run();
    }
    drop(parse.labels);
    drop(parse.constants);
    for _ in 0..parse.disable_lookaside {
        resume_lookaside();
    }
}

pub fn sqlite3_parser_add_cleanup(
    parse: &mut Parse<'_>,
    memory: &ConnectionMemory,
    cleanup: ParseCleanup,
) -> DbResult<()> {
    let allocation = if fault_sim(300) == ResultCode::OK {
        memory.allocate(std::mem::size_of::<ParseCleanup>())
    } else {
        Err(out_of_memory())
    };
    let Ok(allocation) = allocation else {
        memory.oom_fault();
        cleanup.run();
        return Err(out_of_memory());
    };
    if parse.cleanup.try_reserve(1).is_err() {
        memory.oom_fault();
        cleanup.run();
        return Err(out_of_memory());
    }
    parse.cleanup.push(ParseCleanup::new(move || {
        cleanup.run();
        drop(allocation);
    }));
    Ok(())
}

pub fn sqlite3_schema_to_index(
    schema: Option<SchemaId>,
    schemas: impl IntoIterator<Item = SchemaId>,
) -> i16 {
    schema
        .and_then(|id| schemas.into_iter().position(|other| other == id))
        .and_then(|index| i16::try_from(index).ok())
        .unwrap_or(i16::MIN)
}

/// The compiler uses the same probe contract on parse failures. Non-OOM
/// transaction failures stop scanning without replacing the parse error.
pub fn schema_is_valid(host: &mut impl PrepareHost, parse: &mut Parse<'_>) {
    let count = host.connection().databases.len();
    for slot in 0..count {
        let Some(db) = u8::try_from(slot).ok().and_then(DbId::new) else {
            break;
        };
        if host.connection().databases[slot].btree.is_none() {
            continue;
        }
        let result = host.schema(db).map(|entry| {
            (
                entry.schema.cookie,
                entry.schema.flags.contains(SchemaFlags::LOADED),
            )
        });
        let (cookie, loaded) = match result {
            Ok(values) => values,
            Err(error) => {
                parse.error = Some(error);
                break;
            }
        };
        match host.probe_schema_cookie(db, cookie) {
            Ok(false) if loaded => {
                let error = parse
                    .error
                    .get_or_insert_with(|| DbError::new(ResultCode::SCHEMA, ""));
                error.code = ResultCode::SCHEMA;
            }
            Ok(_) => {}
            Err(error) => {
                if matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) {
                    mark_oom(host);
                    parse.error = Some(out_of_memory());
                }
                break;
            }
        }
    }
}

#[derive(Clone, Copy)]
pub struct SchemaRow<'a> {
    pub names: SchemaLoadRow<'a>,
    pub root: Option<&'a [u8]>,
    pub sql: Option<&'a [u8]>,
}

#[derive(Clone, Copy)]
pub struct SchemaFile {
    pub cookie: u32,
    pub file_format: u32,
    pub cache_size: i32,
    pub encoding: u32,
    pub last_page: u32,
    pub read_only: bool,
}

impl SchemaFile {
    pub fn read(tree: &Btree, guard: &BtreeGuard<'_>) -> DbResult<Self> {
        Ok(Self {
            cookie: get_meta(tree, guard, BTREE_SCHEMA_VERSION)?,
            file_format: get_meta(tree, guard, BTREE_FILE_FORMAT)?,
            cache_size: get_meta(tree, guard, BTREE_DEFAULT_CACHE_SIZE)? as i32,
            encoding: get_meta(tree, guard, BTREE_TEXT_ENCODING)?,
            last_page: tree.read_view(guard)?.page_count,
            read_only: is_readonly(tree),
        })
    }
}

pub trait SchemaLoadHost: PrepareHost + ExecHost {
    fn set_schema_load_state(&mut self, state: SchemaLoadState);
    fn set_schema_db_flags(&mut self, flags: DbFlags);
    fn set_legacy_file_format(&mut self, enabled: bool);
    fn set_schema_encoding(&mut self, encoding: Encoding) -> DbResult<()>;
    fn with_schema_row<T>(
        &mut self,
        db: DbId,
        row: SchemaLoadRow<'_>,
        root: u32,
        run: impl FnOnce(&mut Self) -> T,
    ) -> DbResult<(T, bool)>;
    fn begin_schema_read(&mut self, db: DbId) -> DbResult<bool>;
    fn schema_file(&self, db: DbId) -> DbResult<SchemaFile>;
    fn end_schema_read(&mut self, db: DbId) -> DbResult<()>;
    fn set_schema_header(
        &mut self,
        db: DbId,
        cookie: i32,
        encoding: Encoding,
        cache_size: i32,
        format: u8,
    ) -> DbResult<()>;
    fn with_schema_authorizer_disabled<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T;
    fn load_analysis(&mut self, db: DbId) -> DbResult<()>;
    fn set_schema_loaded(&mut self, db: DbId) -> DbResult<()>;
    fn set_index_root(&mut self, index: IndexId, root: u32) -> DbResult<()>;
    fn commit_internal_schema_changes(&mut self);
    fn extra_schema_checks(&self) -> bool;
}

fn corrupt_schema(
    host: &impl SchemaLoadHost,
    data: &mut InitData,
    row: SchemaRow<'_>,
    extra: &[u8],
) -> DbResult<()> {
    use core::sqliteint::ConnectionFlags;
    if host
        .connection_memory()
        .is_some_and(ConnectionMemory::malloc_failed)
    {
        data.error = Some(out_of_memory());
    } else if data
        .error
        .as_ref()
        .is_none_or(|error| error.message_bytes().is_empty())
    {
        let alter = (data.flags & INITFLAG_ALTER_MASK)
            .checked_sub(1)
            .and_then(|index| {
                ["rename", "drop column", "add column", "drop constraint"].get(index as usize)
            });
        let error = if let Some(alter) = alter {
            schema_diagnostic(
                ResultCode::ERROR,
                &[
                    b"error in ",
                    row.names.object_type.unwrap_or(b"?"),
                    b" ",
                    row.names.name.unwrap_or(b"?"),
                    b" after ",
                    alter.as_bytes(),
                    b": ",
                    extra,
                ],
            )?
        } else if host
            .connection()
            .flags
            .contains(ConnectionFlags::WRITE_SCHEMA)
        {
            DbError::new(ResultCode::CORRUPT, "")
        } else {
            schema_diagnostic(
                ResultCode::CORRUPT,
                &[
                    b"malformed database schema (",
                    row.names.name.unwrap_or(b"?"),
                    b")",
                    if extra.is_empty() { b"" } else { b" - " },
                    extra,
                ],
            )?
        };
        data.error = Some(error);
    }
    Ok(())
}

fn schema_diagnostic(code: ResultCode, fragments: &[&[u8]]) -> DbResult<DbError> {
    let len = fragments
        .iter()
        .try_fold(0usize, |len, part| len.checked_add(part.len()))
        .ok_or_else(out_of_memory)?;
    let mut message = Vec::new();
    message.try_reserve_exact(len)?;
    for part in fragments {
        message.extend_from_slice(part);
    }
    Ok(DbError::from_bytes(code, message))
}

pub fn sqlite3_index_has_duplicate_root_page(
    host: &impl CompileHost,
    index: IndexId,
) -> DbResult<bool> {
    let target = host.index(index)?;
    for &sibling in &host.table(target.table)?.indexes {
        if sibling != index && host.index(sibling)?.root == target.root {
            return Ok(true);
        }
    }
    Ok(false)
}

pub fn sqlite3_init_callback(
    host: &mut impl SchemaLoadHost,
    data: &mut InitData,
    row: Option<SchemaRow<'_>>,
) -> DbResult<()> {
    host.set_schema_db_flags(host.connection().db_flags.union(DbFlags::ENCODING_FIXED));
    let Some(row) = row else { return Ok(()) };
    data.rows_processed = data.rows_processed.wrapping_add(1);
    if host
        .connection_memory()
        .is_some_and(ConnectionMemory::malloc_failed)
    {
        data.error = Some(out_of_memory());
        return Err(out_of_memory());
    }
    if let Some(root) = row.root {
        let root = get_uint32(root);
        if let Some(sql) = row
            .sql
            .filter(|sql| sql.get(..2).is_some_and(|p| p.eq_ignore_ascii_case(b"cr")))
        {
            if host.extra_schema_checks()
                && root.is_none_or(|root| data.max_page != 0 && root > data.max_page)
            {
                corrupt_schema(host, data, row, b"invalid rootpage")?;
            }
            let (compiled, orphaned) =
                host.with_schema_row(data.db, row.names, root.unwrap_or_default(), |host| {
                    prepare_attempt(host, sql, -1, 0, None)
                })?;
            match compiled {
                Ok(prepared) if prepared.tail != c_string(sql).len() => {
                    corrupt_schema(host, data, row, b"")?
                }
                Ok(_) => {}
                Err(_) if orphaned => {}
                Err(failure) => {
                    let error = failure.error;
                    let code = error.code;
                    if data
                        .error
                        .as_ref()
                        .is_none_or(|current| code.0 > current.code.0)
                    {
                        // Store the code first; the corruption formatter owns the message.
                        let current = data.error.get_or_insert_with(|| DbError::new(code, ""));
                        current.code = code;
                    }
                    if matches!(code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) {
                        mark_oom(host);
                        data.error = Some(out_of_memory());
                    } else if code != ResultCode::INTERRUPT && code.primary() != ResultCode::LOCKED
                    {
                        corrupt_schema(host, data, row, error.message_bytes())?;
                    }
                }
            }
        } else if let Some(name) = row
            .names
            .name
            .filter(|_| row.sql.is_none_or(|sql| c_string(sql).is_empty()))
        {
            let index = host.schema(data.db)?.schema.indexes.find(name).copied();
            if let Some(index) = index {
                host.set_index_root(index, root.unwrap_or_default())?;
                let invalid = root.is_none_or(|root| root < 2 || root > data.max_page)
                    || sqlite3_index_has_duplicate_root_page(host, index)?;
                if invalid && host.extra_schema_checks() {
                    corrupt_schema(host, data, row, b"invalid rootpage")?;
                }
            } else {
                corrupt_schema(host, data, row, b"orphan index")?;
            }
        } else {
            corrupt_schema(host, data, row, b"")?;
        }
    } else {
        corrupt_schema(host, data, row, b"")?;
    }
    if data
        .error
        .as_ref()
        .is_none_or(|error| error.message_bytes().is_empty())
    {
        let schema = host.schema(data.db)?.schema;
        let count = schema.tables.count() + schema.indexes.count() + schema.triggers.count();
        if count > host.connection().limits[LIMIT_SCHEMA] as usize {
            let error = DbError::new(ResultCode::ERROR, "too many schema objects");
            data.error = Some(error.clone());
            return Err(error);
        }
    }
    Ok(())
}

pub(crate) fn scan_schema(
    host: &mut impl SchemaLoadHost,
    data: &mut InitData,
    read_only: bool,
    filter: Option<&[u8]>,
) -> DbResult<()> {
    let view = host.connection();
    let name = view.databases.get(data.db.index()).ok_or_else(|| {
        DbError::new(
            ResultCode::SCHEMA,
            "database was detached during schema load",
        )
    })?;
    let name = quote_sql(&name.schema_name, b'"')?;
    let restricted = match (read_only, filter) {
        (true, Some(filter)) => {
            Cow::Owned(join_sql(&[b" WHERE type<>'trigger' AND (", filter, b")"])?)
        }
        (true, None) => Cow::Borrowed(b" WHERE type<>'trigger'".as_slice()),
        (false, Some(filter)) => Cow::Owned(join_sql(&[b" WHERE ", filter])?),
        (false, None) => Cow::Borrowed(b"".as_slice()),
    };
    let sql = join_sql(&[
        b"SELECT*FROM",
        &name,
        b".",
        schema_table(data.db),
        &restricted,
        b" ORDER BY rowid",
    ])?;
    let mut callback_error = None;
    let result = host.with_schema_authorizer_disabled(|host| {
        sqlite3_exec(
            host,
            Some(&sql),
            Some(&mut |host, _, values| {
                let row = match values {
                    None => None,
                    Some([kind, name, table, root, sql]) => Some(SchemaRow {
                        names: SchemaLoadRow {
                            object_type: kind.as_deref(),
                            name: name.as_deref(),
                            table_name: table.as_deref(),
                        },
                        root: root.as_deref(),
                        sql: sql.as_deref(),
                    }),
                    Some(_) => {
                        callback_error = Some(DbError::new(
                            ResultCode::CORRUPT,
                            "invalid sqlite_schema row width",
                        ));
                        return true;
                    }
                };
                callback_error = sqlite3_init_callback(host, data, row).err();
                callback_error.is_some()
            }),
        )
    });
    match (result, callback_error) {
        (Err(error), Some(callback)) if error.code.primary() == ResultCode::ABORT => Err(callback),
        (result, _) => result.and_then(|()| data.error.take().map_or(Ok(()), Err)),
    }
}

fn initialize_file(host: &mut impl SchemaLoadHost, data: &mut InitData) -> DbResult<()> {
    use core::sqliteint::ConnectionFlags;
    let db = data.db;
    let file = host.schema_file(db)?;
    let reset = host
        .connection()
        .flags
        .contains(ConnectionFlags::RESET_DATABASE);
    let encoding = if reset { 0 } else { file.encoding };
    if encoding != 0 {
        if db == DbId::MAIN && !host.connection().db_flags.contains(DbFlags::ENCODING_FIXED) {
            host.set_schema_encoding(match encoding & 3 {
                2 => Encoding::Utf16Le,
                3 => Encoding::Utf16Be,
                _ => Encoding::Utf8,
            })?;
        } else if encoding & 3 != host.connection().encoding as u32 {
            return Err(DbError::new(
                ResultCode::ERROR,
                "attached databases must use the same text encoding as main database",
            ));
        }
    }
    let existing_cache = host.schema(db)?.schema.cache_size;
    let cache = if existing_cache != 0 {
        existing_cache
    } else {
        match if reset {
            0
        } else {
            file.cache_size.saturating_abs()
        } {
            0 => SQLITE_DEFAULT_CACHE_SIZE,
            size => size,
        }
    };
    let format = if reset { 0 } else { file.file_format };
    let version = (format as u8).max(1);
    if version > SQLITE_MAX_FILE_FORMAT {
        return Err(DbError::new(ResultCode::ERROR, "unsupported file format"));
    }
    host.set_schema_header(
        db,
        if reset { 0 } else { file.cookie as i32 },
        host.connection().encoding,
        cache,
        version,
    )?;
    if db == DbId::MAIN && format as i32 >= 4 {
        host.set_legacy_file_format(false);
    }
    data.max_page = file.last_page;
    let scanned = scan_schema(host, data, file.read_only, None);
    // SQLite ignores statistics load errors other than OOM.
    let analysis_oom = scanned.is_ok()
        && host
            .load_analysis(db)
            .is_err_and(|error| matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM));
    if analysis_oom {
        mark_oom(host);
    }
    if analysis_oom
        || host
            .connection_memory()
            .is_some_and(ConnectionMemory::malloc_failed)
    {
        if let Err(error) = host.reset_schema(None) {
            host.diagnostics().report_error(
                error.code,
                line!(),
                "resetting all schemas after out of memory",
            );
        }
        return Err(out_of_memory());
    }
    if let Err(error) = scanned {
        if !host
            .connection()
            .flags
            .contains(ConnectionFlags::NO_SCHEMA_ERROR)
            || matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM)
        {
            return Err(error);
        }
    }
    host.set_schema_loaded(db)
}

pub fn sqlite3_init_one(host: &mut impl SchemaLoadHost, db: DbId, flags: u32) -> DbResult<()> {
    host.set_schema_load_state(SchemaLoadState::for_reload(flags));
    let mut data = InitData {
        db,
        error: None,
        flags,
        rows_processed: 0,
        max_page: 0,
    };
    let name = schema_table(db);
    let fixed = host.connection().db_flags.contains(DbFlags::ENCODING_FIXED);
    let result = sqlite3_init_callback(
        host,
        &mut data,
        Some(SchemaRow {
            names: SchemaLoadRow {
                object_type: Some(b"table"),
                name: Some(name),
                table_name: Some(name),
            },
            root: Some(b"1"),
            sql: Some(b"CREATE TABLE x(type text,name text,tbl_name text,rootpage int,sql text)"),
        }),
    );
    if !fixed {
        let mut flags = host.connection().db_flags;
        flags.remove(DbFlags::ENCODING_FIXED);
        host.set_schema_db_flags(flags);
    }
    let result = result
        .and_then(|()| data.error.take().map_or(Ok(()), Err))
        .and_then(|()| {
            if host
                .connection()
                .databases
                .get(db.index())
                .is_some_and(|slot| slot.btree.is_none())
            {
                return host.set_schema_loaded(db);
            }
            let opened = host.begin_schema_read(db)?;
            let result = initialize_file(host, &mut data);
            let closed = if opened {
                host.end_schema_read(db)
            } else {
                Ok(())
            };
            result.and(closed)
        });
    let result = if let Err(error) = result {
        if matches!(error.code, ResultCode::NOMEM | ResultCode::IOERR_NOMEM) {
            mark_oom(host);
        }
        let _reset = host.reset_schema(Some(db));
        Err(error)
    } else {
        Ok(())
    };
    host.set_schema_load_state(SchemaLoadState::Idle);
    result
}

pub fn sqlite3_init(host: &mut impl SchemaLoadHost) -> DbResult<()> {
    let view = host.connection();
    let commit = !view.db_flags.contains(DbFlags::SCHEMA_CHANGE);
    let count = view.databases.len();
    let encoding = host
        .schema(DbId::MAIN)?
        .schema
        .encoding
        .unwrap_or(view.encoding);
    host.set_schema_encoding(encoding)?;
    for slot in std::iter::once(0).chain((1..count).rev()) {
        let db = u8::try_from(slot)
            .ok()
            .and_then(DbId::new)
            .ok_or_else(|| DbError::new(ResultCode::INTERNAL, "invalid schema database slot"))?;
        if !host.schema(db)?.schema.flags.contains(SchemaFlags::LOADED) {
            sqlite3_init_one(host, db, 0)?;
        }
    }
    if commit {
        host.commit_internal_schema_changes();
    }
    Ok(())
}

pub fn sqlite3_read_schema(host: &mut impl SchemaLoadHost, parse: &mut Parse<'_>) -> DbResult<()> {
    if host.connection().schema_load.busy != SchemaLoadState::Idle {
        return Ok(());
    }
    if let Err(error) = sqlite3_init(host) {
        parse.errors = parse.errors.wrapping_add(1);
        parse.error = Some(error.clone());
        return Err(error);
    }
    if host
        .connection()
        .databases
        .iter()
        .enumerate()
        .all(|(slot, entry)| {
            entry.btree.is_none()
                || u8::try_from(slot)
                    .ok()
                    .and_then(DbId::new)
                    .and_then(|db| host.schema(db).ok())
                    .is_some_and(|schema| !schema.shared_cache)
        })
    {
        host.set_schema_db_flags(host.connection().db_flags.union(DbFlags::SCHEMA_KNOWN_OK));
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::legacy::tests::{ExecFixture, Script};
    use compiler::{CatalogSchema, SchemaObject, VtabPlan, VtabPlanRequest};
    use core::malloc::{DbMemory, Heap};
    use core::sqliteint::{
        AuthorizerDecision, AuthorizerRequest, BtreeId, CollationHost, ConnectionFlags,
        ConnectionId, ConnectionView, Db, DiagnosticHost, FunctionResolution, Index, IndexSample,
        Schema, SchemaInitInfo, SchemaRoot, SqlHost, StepOutcome, Table, TableFlags, TableId,
        Trigger, TriggerId, VirtualTableId,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use core::vdbemem::Mem;
    use std::collections::VecDeque;
    use std::num::NonZeroU32;
    use std::sync::Mutex;

    #[derive(Default)]
    pub(crate) struct PrepareFixture {
        faults: VecDeque<ResultCode>,
        schemas: [Schema; 3],
        databases: Vec<Db>,
        tables: Vec<Table>,
        schema_row: Option<[Option<Box<[u8]>>; 3]>,
        db_flags: DbFlags,
        memory: Option<ConnectionMemory>,
        exec: Option<ExecFixture>,
        analysis_error: Option<ResultCode>,
        reset_all_error: Option<ResultCode>,
        reported_errors: Vec<ResultCode>,
        schema_read: Option<DbId>,
        init: SchemaInitInfo,
        admitted: bool,
        btrees: bool,
        attempts: usize,
        resets: usize,
        pending_reset_drains: usize,
        api_exits: usize,
        busy_resets: usize,
        lookaside: Vec<bool>,
    }

    impl CompileHost for PrepareFixture {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &self.databases,
                encoding: Encoding::Utf8,
                flags: ConnectionFlags::COMMENTS,
                db_flags: self.db_flags,
                disabled_optimizations: 0,
                limits: &HARD_LIMITS,
                schema_load: &self.init,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }
        fn connection_memory(&self) -> Option<&ConnectionMemory> {
            self.memory.as_ref()
        }
        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            Ok(CatalogSchema {
                id: SchemaId(db.index() as u32),
                schema: &self.schemas[db.index()],
                shared_cache: false,
            })
        }
        fn table(&self, id: TableId) -> DbResult<&Table> {
            Ok(&self.tables[id.0 as usize])
        }
        fn index(&self, _: IndexId) -> DbResult<&Index> {
            unreachable!()
        }
        fn trigger(&self, _: TriggerId) -> DbResult<&Trigger> {
            unreachable!()
        }
        fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]> {
            unreachable!()
        }
        fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()> {
            unreachable!()
        }
        fn schema_load_row(&self) -> DbResult<SchemaLoadRow<'_>> {
            let [kind, name, table] = self.schema_row.as_ref().unwrap();
            Ok(SchemaLoadRow {
                object_type: kind.as_deref(),
                name: name.as_deref(),
                table_name: table.as_deref(),
            })
        }
        fn install_schema_table_with_indexes(
            &mut self,
            db: DbId,
            _: TableId,
            table: Table,
            indexes: Vec<Index>,
        ) -> DbResult<TableId> {
            assert!(indexes.is_empty());
            let id = TableId(self.tables.len() as u32);
            assert!(self.schemas[db.index()]
                .tables
                .insert(table.name.clone(), Some(id))
                .unwrap()
                .is_none());
            self.tables.push(table);
            Ok(id)
        }
        fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>> {
            Ok(None)
        }
        fn find_function(&self, _: &[u8], _: i16, _: Encoding, _: bool) -> FunctionResolution<'_> {
            FunctionResolution::Missing
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            unreachable!()
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self
        }
        fn has_authorizer(&self) -> bool {
            false
        }
        fn authorize(&mut self, _: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            Ok(AuthorizerDecision::Allow)
        }
        fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId> {
            unreachable!()
        }
        fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan> {
            unreachable!()
        }
        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }
        fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            unreachable!()
        }
        fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()> {
            unreachable!()
        }
        fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()> {
            unreachable!()
        }
        fn sql_host(&mut self) -> &mut dyn SqlHost {
            unreachable!()
        }
    }

    impl DiagnosticHost for PrepareFixture {
        fn report_error(&mut self, code: ResultCode, _: u32, _: &str) -> ResultCode {
            self.reported_errors.push(code);
            code
        }
        fn corrupt_error(&mut self, _: u32) -> ResultCode {
            ResultCode::CORRUPT
        }
        fn misuse_error(&mut self, _: u32) -> ResultCode {
            ResultCode::MISUSE
        }
        fn cantopen_error(&mut self, _: u32) -> ResultCode {
            ResultCode::CANTOPEN
        }
        fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }
        fn error_msg(&mut self, parse: &mut Parse<'_>, error: DbError) {
            parse.errors += 1;
            parse.error = Some(error);
        }
        fn error_to_parser(&mut self, parse: &mut Parse<'_>, code: ResultCode) -> ResultCode {
            self.error_msg(parse, DbError::new(code, ""));
            code
        }
        fn err_str(&self, code: ResultCode) -> &'static str {
            crate::main::part_01::sqlite3_errstr(code)
        }
        fn error(&mut self, _: ResultCode) {}
        fn error_clear(&mut self) {}
        fn error_with_msg(&mut self, _: DbError) {}
        fn system_error(&mut self, _: ResultCode) {}
        fn record_error_byte_offset(&mut self, _: Option<usize>) {}
        fn record_error_offset_of_expr(&mut self, _: &core::sqliteint::Expr) {}
        fn api_exit(&mut self, code: ResultCode) -> ResultCode {
            code
        }
    }

    impl PrepareHost for PrepareFixture {
        fn with_prepare<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
            assert!(!self.admitted);
            self.admitted = true;
            let result = run(self);
            assert!(!self.btrees);
            self.admitted = false;
            result
        }
        fn with_prepare_btrees<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
            assert!(self.admitted && !self.btrees);
            self.btrees = true;
            let result = run(self);
            self.btrees = false;
            result
        }
        fn check_schema_locks(&mut self) -> DbResult<()> {
            assert!(self.btrees);
            self.attempts += 1;
            self.faults.pop_front().map_or(Ok(()), |code| {
                Err(DbError::new(code, "injected lock failure"))
            })
        }
        fn drain_vtab_disconnects(&mut self) -> DbResult<()> {
            Ok(())
        }
        fn reset_schema(&mut self, db: Option<DbId>) -> DbResult<()> {
            assert!(self.btrees);
            self.resets += 1;
            if let Some(db) = db {
                self.schemas[db.index()] = Schema::default();
            } else {
                self.schemas = Default::default();
                if let Some(code) = self.reset_all_error.take() {
                    return Err(DbError::new(code, "all-schema reset failed"));
                }
            }
            Ok(())
        }
        fn process_pending_schema_resets(&mut self) -> DbResult<()> {
            assert!(self.btrees);
            self.pending_reset_drains += 1;
            Ok(())
        }
        fn lookaside_for_prepare(&mut self, disable: bool) {
            self.lookaside.push(disable);
        }
        fn prepare_interrupt(&self) -> Option<Arc<InterruptFlag>> {
            None
        }
        fn has_active_vm(&self) -> bool {
            false
        }
        fn reset_prepare_busy_count(&mut self) {
            self.busy_resets += 1;
        }
        fn prepare_api_exit(&mut self, error: Option<&DbError>, _: Option<usize>) -> ResultCode {
            assert!(self.admitted && !self.btrees);
            self.api_exits += 1;
            error.map_or(ResultCode::OK, |error| error.code.primary())
        }
    }

    impl ExecHost for PrepareFixture {
        fn with_exec<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
            assert!(self.admitted && self.btrees);
            run(self)
        }
        fn check_exec_connection(&self) -> DbResult<()> {
            self.exec.as_ref().unwrap().check_exec_connection()
        }
        fn clear_exec_error(&mut self) {
            self.exec.as_mut().unwrap().clear_exec_error();
        }
        fn exec_api_exit(&mut self, error: Option<DbError>) -> DbResult<()> {
            self.exec.as_mut().unwrap().exec_api_exit(error)
        }
        fn set_exec_code(&mut self, code: ResultCode) {
            self.exec.as_mut().unwrap().set_exec_code(code);
        }
        fn prepare_exec(&mut self, sql: &[u8]) -> DbResult<(Option<StatementId>, usize)> {
            self.exec.as_mut().unwrap().prepare_exec(sql)
        }
        fn step_exec(&mut self, statement: StatementId) -> DbResult<StepOutcome> {
            self.exec.as_mut().unwrap().step_exec(statement)
        }
        fn finish_exec(&mut self, statement: StatementId) -> DbResult<()> {
            self.exec.as_mut().unwrap().finish_exec(statement)
        }
        fn exec_column_count(&self, statement: StatementId) -> usize {
            self.exec.as_ref().unwrap().exec_column_count(statement)
        }
        fn exec_column_name(&mut self, statement: StatementId, column: usize) -> DbResult<&[u8]> {
            self.exec
                .as_mut()
                .unwrap()
                .exec_column_name(statement, column)
        }
        fn exec_column_text(
            &mut self,
            statement: StatementId,
            column: usize,
        ) -> DbResult<Option<&[u8]>> {
            self.exec
                .as_mut()
                .unwrap()
                .exec_column_text(statement, column)
        }
        fn empty_result_callbacks(&self) -> bool {
            self.exec.as_ref().unwrap().empty_result_callbacks()
        }
    }

    impl SchemaLoadHost for PrepareFixture {
        fn set_schema_load_state(&mut self, state: SchemaLoadState) {
            self.init.busy = state;
        }
        fn set_schema_db_flags(&mut self, flags: DbFlags) {
            self.db_flags = flags;
        }
        fn set_legacy_file_format(&mut self, _: bool) {}
        fn set_schema_encoding(&mut self, encoding: Encoding) -> DbResult<()> {
            assert_eq!(encoding, Encoding::Utf8);
            Ok(())
        }
        fn with_schema_row<T>(
            &mut self,
            db: DbId,
            row: SchemaLoadRow<'_>,
            root: u32,
            run: impl FnOnce(&mut Self) -> T,
        ) -> DbResult<(T, bool)> {
            let saved = (
                self.init.db,
                self.init.new_root_page,
                self.init.orphan_trigger,
            );
            self.init.db = Some(db);
            self.init.new_root_page = root;
            assert!(self.schema_row.is_none());
            self.schema_row =
                Some([row.object_type, row.name, row.table_name].map(|s| s.map(Box::from)));
            let result = run(self);
            let orphaned = self.init.orphan_trigger;
            self.schema_row = None;
            (
                self.init.db,
                self.init.new_root_page,
                self.init.orphan_trigger,
            ) = saved;
            Ok((result, orphaned))
        }
        fn begin_schema_read(&mut self, db: DbId) -> DbResult<bool> {
            assert!(self.schema_read.replace(db).is_none());
            Ok(true)
        }
        fn schema_file(&self, db: DbId) -> DbResult<SchemaFile> {
            assert_eq!(self.schema_read, Some(db));
            Ok(SchemaFile {
                cookie: 17,
                file_format: 4,
                cache_size: -2000,
                encoding: Encoding::Utf8 as u32,
                last_page: 4,
                read_only: false,
            })
        }
        fn end_schema_read(&mut self, db: DbId) -> DbResult<()> {
            assert_eq!(self.schema_read.take(), Some(db));
            Ok(())
        }
        fn set_schema_header(
            &mut self,
            db: DbId,
            cookie: i32,
            encoding: Encoding,
            cache_size: i32,
            format: u8,
        ) -> DbResult<()> {
            let schema = &mut self.schemas[db.index()];
            schema.cookie = cookie;
            schema.encoding = Some(encoding);
            schema.cache_size = cache_size;
            schema.file_format = format;
            Ok(())
        }
        fn with_schema_authorizer_disabled<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
            run(self)
        }
        fn load_analysis(&mut self, _: DbId) -> DbResult<()> {
            self.analysis_error.map_or(Ok(()), |code| {
                Err(DbError::new(code, "statistics load failed"))
            })
        }
        fn set_schema_loaded(&mut self, db: DbId) -> DbResult<()> {
            self.schemas[db.index()].flags.insert(SchemaFlags::LOADED);
            Ok(())
        }
        fn set_index_root(&mut self, _: IndexId, _: u32) -> DbResult<()> {
            unreachable!()
        }
        fn commit_internal_schema_changes(&mut self) {}
        fn extra_schema_checks(&self) -> bool {
            true
        }
    }

    fn schema_fixture(scripts: impl IntoIterator<Item = Script>) -> PrepareFixture {
        let databases = [b"main".as_slice(), b"temp", b"aux"]
            .into_iter()
            .enumerate()
            .map(|(slot, name)| Db {
                schema_name: name.into(),
                btree: (slot != 1).then_some(BtreeId(slot as u32)),
                safety_level: 0,
                explicit_synchronous: false,
                schema: SchemaId(slot as u32),
            })
            .collect();
        PrepareFixture {
            databases,
            exec: Some(ExecFixture::new(scripts)),
            ..PrepareFixture::default()
        }
    }

    #[test]
    fn schema_init_compiles_canonical_main_temp_and_attached_schema_rows() {
        assert!(
            core::global::SQLITE3_CONFIG
                .read()
                .unwrap()
                .extra_schema_checks
        );
        const COLUMNS: &[&[u8]] = &[b"type", b"name", b"tbl_name", b"rootpage", b"sql"];
        let mut host = schema_fixture([
            Script::new(
                b"SELECT*FROM\"main\".sqlite_master ORDER BY rowid",
                COLUMNS,
                [],
            ),
            Script::new(
                b"SELECT*FROM\"aux\".sqlite_master ORDER BY rowid",
                COLUMNS,
                [vec![
                    Some(b"table"),
                    Some(b"t"),
                    Some(b"t"),
                    Some(b"3"),
                    Some(b"CREATE TABLE t(x)"),
                ]],
            ),
        ]);
        host.with_prepare(|host| host.with_prepare_btrees(sqlite3_init))
            .unwrap();
        for (i, name) in [
            b"sqlite_master".as_slice(),
            b"sqlite_temp_master",
            b"sqlite_master",
        ]
        .into_iter()
        .enumerate()
        {
            let schema = &host.schemas[i];
            assert!(schema.flags.contains(SchemaFlags::LOADED));
            let table = host.table(*schema.tables.find(name).unwrap()).unwrap();
            assert_eq!(table.name.as_ref(), name);
            assert_eq!(table.root, SchemaRoot::Page(1));
            assert!(table.flags.contains(TableFlags::READONLY));
            assert_eq!(table.columns.len(), 5);
        }
        let attached_table = *host.schemas[2].tables.find(b"t").unwrap();
        assert_eq!(
            host.table(attached_table).unwrap().root,
            SchemaRoot::Page(3)
        );
        host.exec.as_ref().unwrap().assert_finished();
    }

    #[test]
    fn analysis_oom_invalidates_loaded_schemas_and_outweighs_reset_errors() {
        for reset_error in [None, Some(ResultCode::IOERR)] {
            let mut host = schema_fixture([Script::new(
                b"SELECT*FROM\"aux\".sqlite_master ORDER BY rowid",
                &[],
                [],
            )]);
            let memory = DbMemory::new(Heap::new(false), Arc::new(InterruptFlag::default()));
            host.memory = Some(memory.memory());
            host.reset_all_error = reset_error;
            host.with_prepare(|host| {
                host.with_prepare_btrees(|host| {
                    sqlite3_init_one(host, DbId::TEMP, 0).unwrap();
                    assert!(host.schemas[1].flags.contains(SchemaFlags::LOADED));
                    host.analysis_error = Some(ResultCode::NOMEM);
                    let error = sqlite3_init_one(host, DbId::new(2).unwrap(), 0).unwrap_err();
                    assert_eq!(error.code, ResultCode::NOMEM);
                })
            });
            assert!(memory.malloc_failed());
            assert_eq!(host.resets, 2);
            assert_eq!(host.reported_errors, reset_error.as_slice());
            assert!(host.schemas[1].tables.find(b"sqlite_temp_master").is_none());
            assert!(!host.schemas[1].flags.contains(SchemaFlags::LOADED));
            assert!(host.schema_read.is_none());
            assert_eq!(host.init.busy, SchemaLoadState::Idle);
            host.exec.as_ref().unwrap().assert_finished();
        }
    }

    #[test]
    fn prepare_retries_schema_once_and_bounds_internal_retries() {
        let mut host = PrepareFixture {
            faults: [ResultCode::SCHEMA, ResultCode::SCHEMA].into(),
            ..PrepareFixture::default()
        };
        match sqlite3_prepare_v2(&mut host, Some(b"SELECT 1;"), -1) {
            Err(error) => assert_eq!(error.error.code, ResultCode::SCHEMA),
            Ok(_) => panic!("second schema failure was ignored"),
        }
        assert_eq!(
            (host.attempts, host.pending_reset_drains, host.resets, host.api_exits, host.busy_resets),
            (2, 2, 0, 1, 1)
        );

        let mut host = PrepareFixture {
            faults: std::iter::repeat_n(ResultCode::ERROR_RETRY, 40).collect(),
            ..PrepareFixture::default()
        };
        match sqlite3_prepare_v2(&mut host, Some(b"SELECT 1;"), -1) {
            Err(error) => assert_eq!(error.error.code, ResultCode::ERROR),
            Ok(_) => panic!("retry loop did not stop at the retry limit"),
        }
        assert_eq!(
            (host.attempts, host.pending_reset_drains, host.resets, host.api_exits, host.busy_resets),
            (26, 0, 0, 1, 1)
        );
    }

    #[test]
    fn prepare_publishes_only_the_current_statement_error_offset() {
        use crate::main::part_01::{sqlite3_error_offset, ConnectionRuntime};

        let opened = ConnectionRuntime::open(Some(b":memory:"));
        assert_eq!(opened.code, ResultCode::OK);
        let mut db = opened.connection.unwrap();
        db.exec(
            Some(b"CREATE TABLE t(x); CREATE VIEW v AS SELECT missing FROM t;"),
            None,
        )
        .unwrap();

        let cases: &[(&[u8], i32)] = &[
            (b"SELECT t.missing FROM t", 7),
            (b"SELECT * FROM v", -1),
            (b"/* \xc3\xa9 */ SELECT missing_fn()", 16),
            (b"SELECT * FROM missing_table", -1),
            (b"@", 0),
        ];
        for &(sql, offset) in cases {
            let Err(failure) = db.prepare_v2(Some(sql), -1) else {
                panic!("unexpected prepare success: {sql:?}");
            };
            assert_eq!(failure.error.code, ResultCode::ERROR);
            assert_eq!(
                sqlite3_error_offset(Some(db.connection())),
                offset,
                "{sql:?}"
            );
        }

        let prepared = db.prepare_v2(Some(b"SELECT 1"), -1).unwrap();
        assert_eq!(sqlite3_error_offset(Some(db.connection())), -1);
        db.finalize(prepared.statement.unwrap()).unwrap();
    }

    #[test]
    fn v3_preserves_requested_flags_and_first_statement_tail() {
        let mut host = PrepareFixture {
            faults: [ResultCode::SCHEMA].into(),
            ..PrepareFixture::default()
        };
        let input = b"SELECT 1; SELECT 2;";
        let prepared = sqlite3_prepare_v3(&mut host, Some(input), -1, 0xffff_ffc1).unwrap();
        assert_eq!(&input[prepared.tail..], b" SELECT 2;");
        assert_eq!(prepared.code.unwrap().metadata.prepare_flags().0, 0x81);
        assert_eq!(host.lookaside, [true, false]);
        assert_eq!((host.attempts, host.pending_reset_drains, host.resets), (2, 1, 0));
        let legacy = sqlite3_prepare(&mut host, Some(input), 9).unwrap();
        assert_eq!(legacy.code.unwrap().metadata.prepare_flags().0, 0);
    }

    #[test]
    fn parser_cleanup_runs_in_lifo_order_and_runs_immediately_on_oom() {
        let heap = Heap::new(false);
        let memory = DbMemory::new(heap.clone(), Arc::new(InterruptFlag::default())).memory();
        let events = Arc::new(Mutex::new(Vec::new()));
        let mut parse = sqlite3_parse_object_init(&memory);
        let cleanup = |id| {
            let events = Arc::clone(&events);
            ParseCleanup::new(move || events.lock().unwrap().push(id))
        };
        sqlite3_parser_add_cleanup(&mut parse, &memory, cleanup(1)).unwrap();
        sqlite3_parser_add_cleanup(&mut parse, &memory, cleanup(2)).unwrap();
        heap.set_allocation_fault(Some(Arc::new(|_| true)));
        let error = sqlite3_parser_add_cleanup(&mut parse, &memory, cleanup(3)).unwrap_err();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert!(memory.malloc_failed());
        assert_eq!(*events.lock().unwrap(), [3]);
        assert_eq!(sqlite3_parse_object_init(&memory).errors, 1);
        sqlite3_parse_object_reset(parse, || panic!("lookaside was not disabled"));
        assert_eq!(*events.lock().unwrap(), [3, 2, 1]);
    }

    #[test]
    fn utf16_input_stops_at_nul_and_counts_a_surrogate_pair_in_the_tail() {
        let sql: Vec<u8> = "SELECT '\u{1f642}';\0SELECT 2;"
            .encode_utf16()
            .flat_map(u16::to_ne_bytes)
            .collect();
        let input = utf16_input(&sql, -1).unwrap();
        let utf8 = utf16_to_utf8(input, SQLITE_UTF16NATIVE).unwrap();
        let prefix = "SELECT '\u{1f642}';".as_bytes();
        assert_eq!(c_string(&utf8), prefix);
        let chars = utf8_char_len(&utf8, Some(prefix.len()));
        assert_eq!(utf16_byte_len(input, chars), 24);
        assert_eq!(utf16_input(&sql, 3).unwrap(), &sql[..2]);
        assert_eq!(
            utf16_input(&sql, i32::MAX).unwrap_err().code,
            ResultCode::MISUSE
        );
    }

    #[test]
    fn schema_identity_uses_first_attachment_not_equal_cookie() {
        let schemas = [SchemaId(14), SchemaId(15), SchemaId(14)];
        assert_eq!(sqlite3_schema_to_index(Some(SchemaId(14)), schemas), 0);
        assert_eq!(sqlite3_schema_to_index(Some(SchemaId(15)), schemas), 1);
        assert_eq!(sqlite3_schema_to_index(None, schemas), i16::MIN);
    }
}
