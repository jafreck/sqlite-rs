//! Virtual-table planning, cursors, and updates.

#[cfg(test)]
use super::callbacks::Fts5Registry;
use super::callbacks::{
    fts5_api_callback, Fts5AuxiliaryId, Fts5CallbackCache, Fts5CallbackRow, Fts5CallbackStorage,
    Fts5CallbackTable, Fts5ContentCursor, Fts5CursorCallbacks, Fts5Rank, Fts5RuntimeRegistry,
    Fts5SortedPoslists, FTS5_INSTTOKEN_SUBTYPE,
};
use crate::buffer::fts5_mprintf;
use crate::config::{fts5_config_parse_rank, ConfigValueStatus};
use crate::expr::matching::{
    sqlite3_fts5_expr_and, sqlite3_fts5_expr_new, sqlite3_fts5_expr_pattern, Fts5ExprLexer,
};
use crate::expr::phrases::{Fts5Expr, Fts5ExprCursor, Fts5ExprOrder};
use crate::index::format::Fts5Index;
use crate::index::merge::sqlite3_fts5_index_close_reader;
use crate::index::query::{
    sqlite3_fts5_index_close, sqlite3_fts5_index_load_config, sqlite3_fts5_index_open,
    sqlite3_fts5_index_reads,
};
use crate::parse::parse_match_with;
use crate::spine::{
    Fts5Config, Fts5Content, Fts5CursorState, Fts5Plan, Fts5Table, Fts5TransactionOp,
};
use crate::storage::{
    Fts5ShadowDdl, Fts5Storage, Fts5StorageContext, Fts5StorageStatement,
    Fts5StorageTokenizerLoader,
};
use crate::tokenize::tokenizer_preload;
use crate::types::{Fts5ConfigState, Fts5Pattern, FTS5_CORRUPT, FTS5_DEFAULT_RANK};
use core::printf::PrintfArg::{Integer, Text};
use core::sqliteint::{
    ConflictAction, DbError, DbResult, Encoding, FunctionContext, FunctionValue, IntegerParse,
    PrepareFlags, ResultCode, ScopedVtabSource, SqlHost, StatementId, StepOutcome, Value,
    VirtualTableId,
};
#[cfg(test)]
use core::sqliteint::{FuncDestructor, ResolvedCollation};
use core::util::atoi64;
use core::vdbemem::{real_same_as_int, real_to_i64, Mem};
use std::borrow::Cow;
use std::sync::Arc;
#[cfg(test)]
use std::{any::Any, cmp::Ordering};

pub const FTS5_BI_ORDER_RANK: u8 = 0x20;
pub const FTS5_BI_ORDER_ROWID: u8 = 0x40;
pub const FTS5_BI_ORDER_DESC: u8 = 0x80;
pub const FTS5_LOCALE_HDR_SIZE: usize = 16;

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut result = Vec::new();
    result.try_reserve_exact(bytes.len())?;
    result.extend_from_slice(bytes);
    Ok(result)
}

fn c_string(bytes: &[u8]) -> &[u8] {
    bytes.split(|&byte| byte == 0).next().unwrap_or_default()
}

fn misuse(message: &'static str) -> DbError {
    DbError::new(ResultCode::MISUSE, message)
}

fn table_error(code: ResultCode, format: &[u8], args: &[core::printf::PrintfArg<'_>]) -> DbError {
    match fts5_mprintf(format, args).and_then(|message| copy_bytes(&message)) {
        Ok(bytes) => DbError::from_bytes(code, bytes),
        Err(error) => error,
    }
}

fn after<T>(result: DbResult<T>, cleanup: DbResult<()>) -> DbResult<T> {
    result.and_then(|value| cleanup.map(|()| value))
}

pub trait Fts5ConnectHost: SqlHost {
    fn declare_fts5(&mut self, sql: &[u8]) -> DbResult<()>;
    fn enable_fts5_constraint_support(&mut self) -> DbResult<()>;
    fn mark_fts5_innocuous(&mut self) -> DbResult<()>;
}

pub struct Fts5FullTable {
    pub table: Fts5CallbackStorage,
    pub state: Fts5ConfigState,
    pub encoding: Encoding,
}

impl Fts5FullTable {
    pub fn create(
        host: &mut impl Fts5ConnectHost,
        registry: &Fts5RuntimeRegistry,
        args: &[&[u8]],
        encoding: Encoding,
    ) -> DbResult<Self> {
        Self::init(host, registry, args, encoding, true)
    }

    pub fn connect(
        host: &mut impl Fts5ConnectHost,
        registry: &Fts5RuntimeRegistry,
        args: &[&[u8]],
        encoding: Encoding,
    ) -> DbResult<Self> {
        Self::init(host, registry, args, encoding, false)
    }

    fn init(
        host: &mut impl Fts5ConnectHost,
        registry: &Fts5RuntimeRegistry,
        args: &[&[u8]],
        encoding: Encoding,
        create: bool,
    ) -> DbResult<Self> {
        let (mut config, mut state) = Fts5Config::parse(args)?;
        if create || tokenizer_preload(&config.tokenizer_args) {
            config.load_tokenizer(&mut state.tokenizer, |name, args| {
                registry.load_tokenizer(name, args)
            })?;
        }
        let index = sqlite3_fts5_index_open(host, &config, create)?;
        let storage = Fts5Storage::open(
            &mut Fts5StorageContext {
                host,
                config: &mut config,
                state: &mut state,
                locale_header: registry.locale_header(),
                load_tokenizer: &mut |name, args| registry.load_tokenizer(name, args),
            },
            encoding,
            create,
        );
        let storage = match storage {
            Ok(storage) => storage,
            Err(error) => return after(Err(error), sqlite3_fts5_index_close(index, host)),
        };
        let mut table = Self {
            table: Fts5Table::new(config, index, storage),
            state,
            encoding,
        };
        let result = (|| {
            let config = &mut table.table.config;
            config.declare_vtab(|sql| host.declare_fts5(sql))?;
            config.load(host, config.settings.cookie.wrapping_sub(1), encoding)?;
            if config.content == Fts5Content::Normal {
                host.enable_fts5_constraint_support()?;
            }
            host.mark_fts5_innocuous()
        })();
        match result {
            Ok(()) => Ok(table),
            Err(error) => after(Err(error), table.disconnect(host)),
        }
    }

    pub fn callbacks<'a>(
        &'a mut self,
        host: &'a mut dyn SqlHost,
        registry: &'a Fts5RuntimeRegistry,
    ) -> Fts5CallbackTable<'a> {
        Fts5CallbackTable {
            table: &mut self.table,
            state: &mut self.state,
            host,
            registry,
            encoding: self.encoding,
        }
    }

    pub fn disconnect(self, host: &mut dyn SqlHost) -> DbResult<()> {
        let _ = sqlite3_fts5_index_close(self.table.index, host);
        let _ = self.table.storage.close(host);
        Ok(())
    }

    /// Associate the host's virtual-table handle with this FTS5 instance.
    pub fn set_virtual_table_id(&mut self, id: VirtualTableId) {
        self.table.sql_id = Some(id);
    }

    /// The host keeps the table live while running this plan, disconnecting
    /// only after all shadow tables have been dropped successfully.
    pub fn prepare_destroy(&self) -> DbResult<Fts5ShadowDdl> {
        Fts5ShadowDdl::drop_all(&self.table.config, &self.state)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fts5ConstraintOp {
    Eq,
    Lt,
    Le,
    Gt,
    Ge,
    Match,
    Like,
    Glob,
    Other,
}

#[derive(Clone, Copy, Debug)]
pub struct Fts5Constraint {
    pub column: i32,
    pub op: Fts5ConstraintOp,
    pub usable: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Fts5OrderBy {
    pub column: i32,
    pub descending: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fts5ConstraintUse {
    pub argv_index: usize,
    pub omit: bool,
}

#[derive(Debug)]
pub struct Fts5IndexPlan {
    pub idx_num: u8,
    pub idx_str: Vec<u8>,
    pub usage: Vec<Fts5ConstraintUse>,
    pub order_by_consumed: bool,
    pub estimated_cost: f64,
    pub estimated_rows: i64,
    pub unique: bool,
}

fn append_column(code: &mut Vec<u8>, op: u8, column: i32) -> DbResult<()> {
    let formatted = fts5_mprintf(b"%d", &[Integer(i64::from(column))])?;
    code.try_reserve(1 + formatted.len())?;
    code.push(op);
    code.extend_from_slice(&formatted);
    Ok(())
}

pub fn fts5_best_index(
    config: &Fts5Config,
    state: &Fts5ConfigState,
    constraints: &[Fts5Constraint],
    order: &[Fts5OrderBy],
) -> DbResult<Fts5IndexPlan> {
    use Fts5ConstraintOp::*;
    if state.preparing {
        return Err(DbError::new(
            ResultCode::ERROR,
            "recursively defined fts5 content table",
        ));
    }
    let columns = i32::try_from(config.columns.len())
        .ok()
        .filter(|&n| n < i32::MAX)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many FTS5 columns"))?;
    let mut code = Vec::new();
    code.try_reserve(
        constraints
            .len()
            .checked_mul(11)
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "FTS5 plan is too large"))?,
    )?;
    let mut usage = Vec::new();
    usage.try_reserve_exact(constraints.len())?;
    usage.resize(constraints.len(), Fts5ConstraintUse::default());
    let mut args = 0;
    let mut rank = false;
    let mut eq = false;
    let mut lower = false;
    let mut upper = false;
    let mut matches = 0;
    for (i, &Fts5Constraint { column, op, usable }) in constraints.iter().enumerate() {
        let omit = if op == Match || (op == Eq && column >= columns) {
            if !usable || column < 0 {
                return Err(DbError::new(
                    ResultCode::CONSTRAINT,
                    "unusable FTS5 MATCH constraint",
                ));
            }
            if column == columns + 1 {
                if rank {
                    continue;
                }
                rank = true;
                code.push(b'r');
            } else {
                matches += 1;
                append_column(&mut code, b'M', column)?;
            }
            true
        } else if usable && column < 0 && op == Eq && !eq {
            eq = true;
            code.push(b'=');
            false
        } else if usable
            && (0..columns).contains(&column)
            && !config.columns[column as usize].unindexed
            && matches!(
                (state.tokenizer.pattern, op),
                (Fts5Pattern::Like, Like | Glob) | (Fts5Pattern::Glob, Glob)
            )
        {
            matches += 1;
            append_column(&mut code, if op == Glob { b'G' } else { b'L' }, column)?;
            false
        } else {
            continue;
        };
        args += 1;
        usage[i] = Fts5ConstraintUse {
            argv_index: args,
            omit,
        };
    }
    if !eq {
        for (i, &Fts5Constraint { column, op, usable }) in constraints.iter().enumerate() {
            if column >= 0 || !usable {
                continue;
            }
            match op {
                Lt | Le if !upper => {
                    upper = true;
                    code.push(b'<');
                }
                Gt | Ge if !lower => {
                    lower = true;
                    code.push(b'>');
                }
                _ => continue,
            }
            args += 1;
            usage[i].argv_index = args;
        }
    }
    let mut idx_num = 0;
    if let [key] = order {
        if key.column == columns + 1 && matches > 0 {
            idx_num = FTS5_BI_ORDER_RANK;
        } else if key.column == -1 && (!key.descending || !config.token_data) {
            idx_num = FTS5_BI_ORDER_ROWID;
        }
        if idx_num != 0 && key.descending {
            idx_num |= FTS5_BI_ORDER_DESC;
        }
    }
    let (mut estimated_cost, mut rows) = if eq {
        (if matches > 0 { 25000.0 } else { 25.0 }, 1)
    } else if matches > 0 {
        let cost = if lower ^ upper { 37500.0 } else { 50000.0 };
        (cost, (cost / 40.0) as i64)
    } else {
        let cost = match (lower, upper) {
            (true, true) => 750000.0,
            (false, false) => 3000000.0,
            _ => 2250000.0,
        };
        (cost, (cost / 4.0) as i64)
    };
    if !eq {
        for _ in 1..matches {
            estimated_cost *= 2.5;
            rows /= 2;
        }
    }
    Ok(Fts5IndexPlan {
        idx_num,
        idx_str: code,
        usage,
        order_by_consumed: idx_num != 0,
        estimated_cost,
        estimated_rows: rows.max(1),
        unique: eq,
    })
}

pub fn sqlite3_fts5_is_locale_value(blob: &[u8], header: &[u8; FTS5_LOCALE_HDR_SIZE]) -> bool {
    blob.len() > header.len() && blob.starts_with(header)
}

pub fn sqlite3_fts5_decode_locale_value<'a>(
    blob: &'a [u8],
    header: &[u8; FTS5_LOCALE_HDR_SIZE],
) -> DbResult<Option<(&'a [u8], &'a [u8])>> {
    if !sqlite3_fts5_is_locale_value(blob, header) {
        return Ok(None);
    }
    let payload = &blob[header.len()..];
    let separator = payload
        .iter()
        .position(|&byte| byte == 0)
        .ok_or_else(|| crate::types::standard_error(ResultCode::MISMATCH))?;
    Ok(Some((&payload[separator + 1..], &payload[..separator])))
}

fn numeric_value(value: FunctionValue<'_>) -> DbResult<Value> {
    let mut cell = value.copy_cell()?;
    if value.is_text() {
        let (real, status) = cell.real_value_rc()?;
        if status > 0 && status & 0x10 == 0 {
            if status & 2 == 0 {
                let nearest = real_to_i64(real);
                if real_same_as_int(real, nearest) {
                    return Ok(Value::Integer(nearest));
                }
                if let Value::Text { bytes, encoding } = cell.into_value()? {
                    if let IntegerParse::Exact(n) = atoi64(&bytes, encoding) {
                        return Ok(Value::Integer(n));
                    }
                }
            }
            return Ok(Value::Real(real));
        }
    }
    cell.into_value()
}

fn integer_limit(value: &Value) -> Option<i64> {
    match *value {
        Value::Integer(n) => Some(n),
        _ => None,
    }
}

struct RankSpec {
    name: Cow<'static, [u8]>,
    args: Vec<u8>,
}

impl RankSpec {
    fn parse(config: &Fts5Config, rank: Option<FunctionValue<'_>>) -> DbResult<Self> {
        if let Some(rank) = rank {
            let mut cell = rank.copy_cell()?;
            let text = cell.value_text(Encoding::Utf8)?;
            let result = text.map_or_else(
                || Err(DbError::new(ResultCode::ERROR, "NULL rank function")),
                fts5_config_parse_rank,
            );
            let (name, args) = result.map_err(|error| {
                if error.code == ResultCode::ERROR {
                    table_error(
                        ResultCode::ERROR,
                        b"parse error in rank function: %s",
                        &[Text(text)],
                    )
                } else {
                    error
                }
            })?;
            Ok(Self {
                name: Cow::Owned(name),
                args,
            })
        } else if let Some((name, args)) = &config.settings.rank {
            Ok(Self {
                name: Cow::Owned(copy_bytes(name)?),
                args: copy_bytes(args)?,
            })
        } else {
            Ok(Self {
                name: Cow::Borrowed(FTS5_DEFAULT_RANK),
                args: Vec::new(),
            })
        }
    }
}

enum QueryPlan {
    Match {
        expression: Arc<Fts5Expr>,
        rank: Arc<RankSpec>,
        sorted: bool,
    },
    Special(i64),
    Scan {
        equal: Option<Value>,
    },
}

/// Immutable filter input shared with the cursor's live iterators.
pub struct Fts5Query {
    plan: QueryPlan,
    order: Fts5ExprOrder,
    first: i64,
    last: i64,
    inst_token: bool,
}

fn next_column(code: &mut &[u8]) -> DbResult<usize> {
    let mut column = 0usize;
    let n = code.iter().take_while(|byte| byte.is_ascii_digit()).count();
    if n == 0 {
        return Err(misuse("FTS5 plan has no column number"));
    }
    for &byte in &code[..n] {
        column = column
            .checked_mul(10)
            .and_then(|n| n.checked_add(usize::from(byte - b'0')))
            .ok_or_else(|| misuse("FTS5 plan column number overflow"))?;
    }
    *code = &code[n..];
    Ok(column)
}

impl Fts5Query {
    pub fn prepare(
        table: &mut Fts5CallbackTable<'_>,
        cursor_id: i64,
        idx_num: u8,
        mut idx_str: &[u8],
        values: &[FunctionValue<'_>],
    ) -> DbResult<Self> {
        table.table.check_tokenizer_error()?;
        if table.state.preparing {
            return Err(DbError::new(
                ResultCode::ERROR,
                "recursively defined fts5 content table",
            ));
        }
        let result = Self::prepare_inner(table, cursor_id, idx_num, &mut idx_str, values);
        table.state.inst_token_query = false;
        result
    }

    fn prepare_inner(
        table: &mut Fts5CallbackTable<'_>,
        cursor_id: i64,
        idx_num: u8,
        idx_str: &mut &[u8],
        values: &[FunctionValue<'_>],
    ) -> DbResult<Self> {
        let mut rank = None;
        let mut equal = None;
        let mut lower = None;
        let mut upper = None;
        let mut expression = None;
        for &value in values {
            let (&op, rest) = idx_str
                .split_first()
                .ok_or_else(|| misuse("truncated FTS5 plan"))?;
            *idx_str = rest;
            match op {
                b'r' => rank = Some(value),
                b'=' => equal = Some(value),
                b'<' => upper = Some(value),
                b'>' => lower = Some(value),
                b'M' | b'L' | b'G' => {
                    let column = next_column(idx_str)?;
                    let mut cell = value.copy_cell()?;
                    cell.expand_blob()?;
                    let wrapped = if op == b'M' {
                        cell.callback_value()
                            .borrowed_blob()
                            .map(|blob| {
                                sqlite3_fts5_decode_locale_value(
                                    blob,
                                    table.registry.locale_header(),
                                )
                            })
                            .transpose()?
                            .flatten()
                    } else {
                        None
                    };
                    let (text, locale) = match wrapped {
                        Some((text, locale)) => (Some(text), Some(locale)),
                        None => (cell.value_text(Encoding::Utf8)?, None),
                    };
                    let config = &table.table.config;
                    if op == b'M' {
                        table.state.inst_token_query |=
                            value.subtype() == Some(FTS5_INSTTOKEN_SUBTYPE);
                        if let Some(directive) =
                            c_string(text.unwrap_or_default()).strip_prefix(b"*")
                        {
                            let start = directive.iter().take_while(|&&byte| byte == b' ').count();
                            let directive = &directive[start..];
                            let command = directive
                                .split(|&byte| byte == b' ')
                                .next()
                                .unwrap_or_default();
                            let value = if command.eq_ignore_ascii_case(b"id") {
                                cursor_id
                            } else if command.eq_ignore_ascii_case(b"reads") {
                                i64::from(sqlite3_fts5_index_reads(&table.table.index))
                            } else {
                                return Err(table_error(
                                    ResultCode::ERROR,
                                    b"unknown special query: %s",
                                    &[Text(Some(command))],
                                ));
                            };
                            return Ok(Self {
                                plan: QueryPlan::Special(value),
                                order: Fts5ExprOrder::Ascending,
                                first: i64::MIN,
                                last: i64::MAX,
                                inst_token: false,
                            });
                        }
                    } else if text.is_none() {
                        continue;
                    }
                    let state = &mut table.state.tokenizer;
                    let registry = table.registry;
                    let parse = |lexer: Fts5ExprLexer<'_>, config: &Fts5Config, phrase_to_and| {
                        let mut diagnostic = None;
                        parse_match_with(
                            lexer,
                            config,
                            phrase_to_and,
                            locale,
                            &mut |input, emit| {
                                config.tokenize(
                                    state,
                                    input.mode,
                                    Some(input.text),
                                    input.locale,
                                    |name, args| {
                                        registry.load_tokenizer_with_diagnostic(
                                            name,
                                            args,
                                            &mut diagnostic,
                                        )
                                    },
                                    emit,
                                )
                            },
                        )
                        .map_err(|error| {
                            if let Some(mut diagnostic) = diagnostic {
                                diagnostic.code = error.code;
                                diagnostic
                            } else {
                                error
                            }
                        })
                    };
                    let incoming = if op == b'M' {
                        Some(sqlite3_fts5_expr_new(
                            config,
                            false,
                            Some(column),
                            text.unwrap_or_default(),
                            parse,
                        )?)
                    } else {
                        sqlite3_fts5_expr_pattern(
                            config,
                            op == b'G',
                            Some(column),
                            text.unwrap_or_default(),
                            parse,
                        )?
                    };
                    expression = sqlite3_fts5_expr_and(expression, incoming)?;
                }
                _ => return Err(misuse("unknown FTS5 plan opcode")),
            }
        }
        if !idx_str.is_empty() {
            return Err(misuse("missing FTS5 plan arguments"));
        }
        let equal = equal.map(numeric_value).transpose()?;
        let limit = |value: Option<FunctionValue<'_>>, default| -> DbResult<i64> {
            let limit = match &equal {
                Some(value) => integer_limit(value),
                None => value
                    .map(numeric_value)
                    .transpose()?
                    .as_ref()
                    .and_then(integer_limit),
            };
            Ok(limit.unwrap_or(default))
        };
        let lower = limit(lower, i64::MIN)?;
        let upper = limit(upper, i64::MAX)?;
        let (order, first, last) = if idx_num & FTS5_BI_ORDER_DESC != 0 {
            (Fts5ExprOrder::Descending, upper, lower)
        } else {
            (Fts5ExprOrder::Ascending, lower, upper)
        };
        sqlite3_fts5_index_load_config(
            &mut table.table.index,
            table.host,
            &mut table.table.config,
            table.encoding,
        )?;
        let config = &table.table.config;
        let plan = if let Some(expression) = expression {
            QueryPlan::Match {
                expression: Arc::new(expression),
                rank: Arc::new(RankSpec::parse(config, rank)?),
                sorted: idx_num & FTS5_BI_ORDER_RANK != 0,
            }
        } else if config.content_table.is_none() {
            return Err(table_error(
                ResultCode::ERROR,
                b"%s: table does not support scanning",
                &[Text(Some(&config.table))],
            ));
        } else {
            QueryPlan::Scan { equal }
        };
        Ok(Self {
            plan,
            order,
            first,
            last,
            inst_token: table.state.inst_token_query,
        })
    }
}

fn step_content(
    state: &mut Fts5ConfigState,
    host: &mut dyn SqlHost,
    stmt: StatementId,
) -> DbResult<StepOutcome> {
    let previous = std::mem::replace(&mut state.preparing, true);
    let step = host.step(stmt);
    state.preparing = previous;
    step
}

struct ContentCursor {
    kind: Fts5StorageStatement,
    statement: Option<StatementId>,
    positioned: Option<i64>,
}

impl Default for ContentCursor {
    fn default() -> Self {
        Self {
            kind: Fts5StorageStatement::Lookup,
            statement: None,
            positioned: None,
        }
    }
}

impl ContentCursor {
    fn release(&mut self, storage: &mut Fts5Storage, host: &mut dyn SqlHost) -> DbResult<()> {
        self.positioned = None;
        self.statement
            .take()
            .map_or(Ok(()), |stmt| storage.stmt_release(host, self.kind, stmt))
    }

    fn next(
        &mut self,
        state: &mut Fts5ConfigState,
        host: &mut dyn SqlHost,
    ) -> DbResult<Option<i64>> {
        let stmt = self
            .statement
            .ok_or_else(|| misuse("FTS5 scan has no statement"))?;
        self.positioned = None;
        match step_content(state, host, stmt) {
            Ok(StepOutcome::Row) => {
                let rowid = host.column_value(stmt, 0)?.int_value();
                self.positioned = Some(rowid);
                Ok(Some(rowid))
            }
            _ => host.reset(stmt).map(|()| None),
        }
    }
}

impl Fts5ContentCursor for ContentCursor {
    fn seek(
        &mut self,
        ctx: &mut Fts5StorageContext<'_>,
        storage: &mut Fts5Storage,
        rowid: i64,
        _report_error: bool,
    ) -> DbResult<StatementId> {
        let stmt = match self.statement {
            Some(stmt) => stmt,
            None => {
                let stmt = storage.stmt(ctx, self.kind)?;
                self.statement = Some(stmt);
                stmt
            }
        };
        if self.positioned != Some(rowid) {
            self.positioned = None;
            ctx.host.reset(stmt)?;
            ctx.host.bind(stmt, 1, &Value::Integer(rowid))?;
            match step_content(ctx.state, ctx.host, stmt) {
                Ok(StepOutcome::Row) => self.positioned = Some(rowid),
                _ => {
                    ctx.host.reset(stmt)?;
                    return Err(table_error(
                        FTS5_CORRUPT,
                        b"fts5: missing row %lld from content table %s",
                        &[Integer(rowid), Text(ctx.config.content_table.as_deref())],
                    ));
                }
            }
        }
        Ok(stmt)
    }

    fn open_query(&mut self) -> DbResult<Box<dyn Fts5ContentCursor>> {
        Ok(Box::new(Self::default()))
    }

    fn close_query(
        mut self: Box<Self>,
        ctx: &mut Fts5StorageContext<'_>,
        storage: &mut Fts5Storage,
    ) -> DbResult<()> {
        self.release(storage, ctx.host)
    }
}

struct ResolvedRank {
    auxiliary: Option<Fts5AuxiliaryId>,
    args: Vec<Mem<'static>>,
    statement: Option<StatementId>,
}

impl ResolvedRank {
    fn resolve(table: &mut Fts5CallbackTable<'_>, spec: &RankSpec) -> DbResult<Self> {
        let mut args = Vec::new();
        let mut statement = None;
        if !spec.args.is_empty() {
            let sql = fts5_mprintf(b"SELECT %s", &[Text(Some(&spec.args))])?;
            let stmt = table
                .host
                .prepare(&sql, PrepareFlags::PERSISTENT.union(PrepareFlags::FROM_DDL))?
                .ok_or_else(|| misuse("FTS5 rank argument SQL produced no statement"))?;
            let result = (|| {
                if table.host.step(stmt)? != StepOutcome::Row {
                    return Err(DbError::new(
                        ResultCode::ERROR,
                        "FTS5 rank arguments returned no row",
                    ));
                }
                let mut in_string = false;
                let mut count = 1;
                // RankSpec accepts only literals; doubled quotes cancel each other.
                for &byte in &spec.args {
                    if byte == b'\'' {
                        in_string = !in_string;
                    } else if byte == b',' && !in_string {
                        count += 1;
                    }
                }
                args.try_reserve_exact(count)?;
                for index in 0..count {
                    let cell = table.host.column_value(stmt, index)?.copy_cell()?;
                    let mut owned = Mem::from_value(Value::Null, Default::default());
                    owned.copy_from(&cell)?;
                    args.push(owned);
                }
                Ok(())
            })();
            if let Err(error) = result {
                let _ = table.host.finalize(stmt);
                return Err(error);
            }
            statement = Some(stmt);
        }
        Ok(Self {
            auxiliary: table.registry.find_function(&spec.name),
            args,
            statement,
        })
    }

    fn values(&self) -> DbResult<Vec<FunctionValue<'_>>> {
        let mut args = Vec::new();
        args.try_reserve_exact(self.args.len())?;
        args.extend(self.args.iter().map(Mem::callback_value));
        Ok(args)
    }
}

pub struct Fts5Cursor {
    id: i64,
    pub state: Fts5CursorState,
    rowid: Option<i64>,
    special: i64,
    last: i64,
    content: ContentCursor,
    expression: Option<Fts5ExprCursor>,
    sorter: Option<Fts5Sorter>,
    rank_spec: Option<Arc<RankSpec>>,
    rank: Option<ResolvedRank>,
    cache: Fts5CallbackCache,
}

impl Fts5Cursor {
    pub fn open<'cursor>(
        table: &mut Fts5CallbackTable<'_>,
        existing: impl IntoIterator<Item = &'cursor mut Fts5CursorState>,
    ) -> DbResult<Self> {
        table.transaction(Fts5TransactionOp::Begin, existing)?;
        Ok(Self::new(table.registry.allocate_cursor_id()?))
    }

    fn new(id: i64) -> Self {
        Self {
            id,
            state: Fts5CursorState::default(),
            rowid: None,
            special: 0,
            last: i64::MAX,
            content: ContentCursor::default(),
            expression: None,
            sorter: None,
            rank_spec: None,
            rank: None,
            cache: Fts5CallbackCache::default(),
        }
    }

    pub fn id(&self) -> i64 {
        self.id
    }

    pub fn close(mut self, table: &mut Fts5CallbackTable<'_>) -> DbResult<()> {
        self.reset(table)
    }

    pub fn reset(&mut self, table: &mut Fts5CallbackTable<'_>) -> DbResult<()> {
        let _ = self.content.release(&mut table.table.storage, table.host);
        if let Some(mut sorter) = self.sorter.take() {
            let _ = sorter.finalize(table, &mut self.expression);
        }
        let _ = self.expression.take().map_or(Ok(()), |expr| {
            expr.close(&mut table.table.index, table.host)
        });
        self.cache.reset_query();
        if let Some(stmt) = self.rank.take().and_then(|rank| rank.statement) {
            let _ = table.host.finalize(stmt);
        }
        self.rank_spec = None;
        self.state = Fts5CursorState::default();
        self.content = ContentCursor::default();
        self.rowid = None;
        self.special = 0;
        sqlite3_fts5_index_close_reader(&mut table.table.index, table.host);
        Ok(())
    }

    /// Reset before replacing the immutable query owned by the host.
    pub fn release_query(mut self, table: &mut Fts5CallbackTable<'_>) -> DbResult<Self> {
        self.reset(table)?;
        Ok(Fts5Cursor {
            cache: std::mem::take(&mut self.cache),
            ..Fts5Cursor::new(self.id)
        })
    }

    pub fn filter(
        &mut self,
        table: &mut Fts5CallbackTable<'_>,
        query: &Fts5Query,
    ) -> DbResult<()> {
        table.table.check_tokenizer_error()?;
        if self.state.plan.is_some() {
            self.reset(table)?;
        }
        let result = self.first(table, query);
        if result.is_err() {
            return result.and(self.reset(table));
        }
        result
    }

    fn first(
        &mut self,
        table: &mut Fts5CallbackTable<'_>,
        query: &Fts5Query,
    ) -> DbResult<()> {
        self.last = query.last;
        match &query.plan {
            QueryPlan::Special(value) => {
                self.state.plan = Some(Fts5Plan::Special);
                self.special = *value;
                self.rowid = Some(0);
            }
            QueryPlan::Scan { equal } => {
                let kind = if equal.is_some() {
                    self.state.plan = Some(Fts5Plan::Rowid);
                    Fts5StorageStatement::Lookup
                } else {
                    self.state.plan = Some(Fts5Plan::Scan);
                    match query.order {
                        Fts5ExprOrder::Ascending => Fts5StorageStatement::ScanAsc,
                        Fts5ExprOrder::Descending => Fts5StorageStatement::ScanDesc,
                    }
                };
                let stmt = table.with_storage(|ctx, _, storage| storage.stmt(ctx, kind))?;
                self.content.kind = kind;
                self.content.statement = Some(stmt);
                if let Some(value) = equal {
                    table.host.bind(stmt, 1, value)?;
                } else {
                    table.host.bind(stmt, 1, &Value::Integer(query.first))?;
                    table.host.bind(stmt, 2, &Value::Integer(query.last))?;
                }
                self.rowid = self.content.next(table.state, table.host)?;
            }
            QueryPlan::Match {
                expression,
                rank,
                sorted,
            } => {
                self.rank_spec = Some(Arc::clone(rank));
                if *sorted {
                    self.state.plan = Some(Fts5Plan::SortedMatch);
                    self.first_sorted(table, query, expression, rank)?;
                } else {
                    self.state.plan = Some(Fts5Plan::Match);
                    self.start_match(
                        table,
                        expression,
                        query.order,
                        query.first,
                        query.inst_token,
                    )?;
                }
            }
        }
        Ok(())
    }

    fn start_match(
        &mut self,
        table: &mut Fts5CallbackTable<'_>,
        expression: &Arc<Fts5Expr>,
        order: Fts5ExprOrder,
        first: i64,
        inst_token: bool,
    ) -> DbResult<()> {
        let expr = self
            .expression
            .insert(Fts5ExprCursor::new(Arc::clone(expression))?);
        // The current expression port reads the persistent bit for prefix
        // mappings. Limit the query override to opening these iterators.
        let old = table.table.config.settings.inst_token;
        table.table.config.settings.inst_token |= inst_token;
        let result = expr.first(&mut table.expr_index(), first, self.last, order);
        table.table.config.settings.inst_token = old;
        self.rowid = expr.rowid();
        result
    }

    pub fn eof(&self) -> bool {
        self.rowid.is_none()
    }

    pub fn rowid(&self) -> DbResult<i64> {
        self.rowid
            .ok_or_else(|| misuse("FTS5 cursor is not positioned"))
    }

    pub fn next(&mut self, table: &mut Fts5CallbackTable<'_>) -> DbResult<()> {
        self.rowid()?;
        self.cache.reset_row();
        match self.state.plan {
            Some(Fts5Plan::Match | Fts5Plan::Source) => {
                self.content.positioned = None;
                let expr = self.expression.as_mut().expect("MATCH expression");
                let result = table.advance_match(&mut self.state, expr, &mut self.cache, self.last);
                self.rowid = expr.rowid();
                result
            }
            Some(Fts5Plan::Special) => {
                self.rowid = None;
                Ok(())
            }
            Some(Fts5Plan::SortedMatch) => {
                self.content.positioned = None;
                self.rowid = self
                    .sorter
                    .as_mut()
                    .expect("rank sorter")
                    .next(table, &mut self.expression)?;
                Ok(())
            }
            Some(Fts5Plan::Rowid | Fts5Plan::Scan) => {
                self.rowid = None;
                self.rowid = self.content.next(table.state, table.host)?;
                Ok(())
            }
            None => Err(misuse("FTS5 cursor has no plan")),
        }
    }

    pub fn invoke_auxiliary(
        &mut self,
        table: &mut Fts5CallbackTable<'_>,
        auxiliary: Fts5AuxiliaryId,
        sql: &mut dyn FunctionContext,
        args: &[FunctionValue<'_>],
    ) -> DbResult<()> {
        let sorted = self
            .sorter
            .as_ref()
            .map(|sorter| sorter.poslists(table.table.config.detail))
            .transpose()?;
        let callback = Fts5CursorCallbacks::new(
            table,
            Fts5CallbackRow {
                cursor_id: self.id,
                plan: self.state.plan,
                rowid: self.rowid()?,
                special: self.special,
                expression: self.expression.as_mut(),
                sorted: sorted.as_ref(),
                content: &mut self.content,
                cache: &mut self.cache,
            },
        );
        fts5_api_callback(auxiliary, sql, args, |_| Some(callback), || {});
        Ok(())
    }

    pub fn column(
        &mut self,
        table: &mut Fts5CallbackTable<'_>,
        sql: &mut dyn FunctionContext,
        column: i32,
        no_change: bool,
    ) -> DbResult<()> {
        let rowid = self.rowid()?;
        let is_rank = matches!(
            self.state.plan,
            Some(Fts5Plan::Match | Fts5Plan::SortedMatch)
        ) && usize::try_from(column).ok()
            == Some(table.table.config.columns.len() + 1);
        if is_rank && self.rank.is_none() {
            self.rank = Some(ResolvedRank::resolve(
                table,
                self.rank_spec.as_deref().expect("rank specification"),
            )?);
        }
        let rank = self.rank.as_ref().filter(|_| is_rank);
        let auxiliary = rank
            .map(|rank| {
                rank.auxiliary.ok_or_else(|| {
                    table_error(
                        ResultCode::ERROR,
                        b"no such function: %s",
                        &[Text(Some(
                            &self.rank_spec.as_deref().expect("rank specification").name,
                        ))],
                    )
                })
            })
            .transpose()?;
        let args = rank.map(ResolvedRank::values).transpose()?;
        let sorted = self
            .sorter
            .as_ref()
            .map(|sorter| sorter.poslists(table.table.config.detail))
            .transpose()?;
        let mut callback = Fts5CursorCallbacks::new(
            table,
            Fts5CallbackRow {
                cursor_id: self.id,
                plan: self.state.plan,
                rowid,
                special: self.special,
                expression: self.expression.as_mut(),
                sorted: sorted.as_ref(),
                content: &mut self.content,
                cache: &mut self.cache,
            },
        );
        callback.column(sql, column, no_change, || {
            let auxiliary = auxiliary.ok_or_else(|| misuse("FTS5 rank was not resolved"))?;
            Ok(Fts5Rank {
                auxiliary,
                args: args.as_deref().unwrap_or_default(),
            })
        })
    }

    fn first_sorted(
        &mut self,
        table: &mut Fts5CallbackTable<'_>,
        query: &Fts5Query,
        expression: &Arc<Fts5Expr>,
        spec: &RankSpec,
    ) -> DbResult<()> {
        let comma = if spec.args.is_empty() {
            b"".as_slice()
        } else {
            b", "
        };
        let config = &table.table.config;
        let direction = match query.order {
            Fts5ExprOrder::Ascending => b"ASC".as_slice(),
            Fts5ExprOrder::Descending => b"DESC".as_slice(),
        };
        let sql = fts5_mprintf(
            b"SELECT rowid, rank FROM %Q.%Q ORDER BY %s(\"%w\"%s%s) %s",
            &[
                Text(Some(&config.database)),
                Text(Some(&config.table)),
                Text(Some(&spec.name)),
                Text(Some(&config.table)),
                Text(Some(comma)),
                Text(Some(&spec.args)),
                Text(Some(direction)),
            ],
        )?;
        let table_id = table
            .table
            .sql_id
            .ok_or_else(|| misuse("FTS5 table has no SQL host handle"))?;
        let statement = table
            .host
            .prepare(&sql, PrepareFlags::PERSISTENT)?
            .ok_or_else(|| misuse("FTS5 sort SQL produced no statement"))?;
        // The sort key may be descending; the source scan is always ascending.
        let (first, last) = match query.order {
            Fts5ExprOrder::Ascending => (query.first, query.last),
            Fts5ExprOrder::Descending => (query.last, query.first),
        };
        let sorter = self.sorter.insert(Fts5Sorter {
            statement,
            table_id,
            source: None,
            expression: Arc::clone(expression),
            first,
            last,
            inst_token: query.inst_token,
            poslists: Vec::new(),
        });
        self.rowid = sorter.next(table, &mut self.expression)?;
        Ok(())
    }
}

struct Fts5Sorter {
    statement: StatementId,
    table_id: VirtualTableId,
    source: Option<Box<Fts5Cursor>>,
    expression: Arc<Fts5Expr>,
    first: i64,
    last: i64,
    inst_token: bool,
    poslists: Vec<u8>,
}

impl Fts5Sorter {
    fn with_source<T>(
        &mut self,
        table: &mut Fts5CallbackTable<'_>,
        expression: &mut Option<Fts5ExprCursor>,
        operation: impl FnOnce(
            &mut dyn SqlHost,
            StatementId,
            VirtualTableId,
            &mut dyn ScopedVtabSource,
        ) -> DbResult<T>,
    ) -> DbResult<T> {
        operation(
            table.host,
            self.statement,
            self.table_id,
            &mut SortSource {
                table: table.table,
                state: table.state,
                registry: table.registry,
                encoding: table.encoding,
                cursor: &mut self.source,
                expression,
                query: &self.expression,
                first: self.first,
                last: self.last,
                inst_token: self.inst_token,
            },
        )
    }

    fn next(
        &mut self,
        table: &mut Fts5CallbackTable<'_>,
        expression: &mut Option<Fts5ExprCursor>,
    ) -> DbResult<Option<i64>> {
        let step = self.with_source(table, expression, |host, stmt, id, source| {
            host.step_with_vtab_source(stmt, id, source)
        })?;
        if step == StepOutcome::Done {
            return Ok(None);
        }
        let rowid = table.host.column_value(self.statement, 0)?.int_value();
        self.poslists = copy_bytes(
            table
                .host
                .column_blob(self.statement, 1)?
                .unwrap_or_default(),
        )?;
        Ok(Some(rowid))
    }

    fn finalize(
        &mut self,
        table: &mut Fts5CallbackTable<'_>,
        expression: &mut Option<Fts5ExprCursor>,
    ) -> DbResult<()> {
        if self.source.is_none() {
            return table.host.finalize(self.statement);
        }
        self.with_source(table, expression, |host, stmt, id, source| {
            host.finalize_with_vtab_source(stmt, id, source)
        })
    }

    fn poslists(&self, detail: crate::spine::Fts5Detail) -> DbResult<Fts5SortedPoslists<'_>> {
        Fts5SortedPoslists::new(&self.poslists, self.expression.phrase_count(), detail)
    }
}

struct SortSource<'a> {
    table: &'a mut Fts5CallbackStorage,
    state: &'a mut Fts5ConfigState,
    registry: &'a Fts5RuntimeRegistry,
    encoding: Encoding,
    cursor: &'a mut Option<Box<Fts5Cursor>>,
    expression: &'a mut Option<Fts5ExprCursor>,
    query: &'a Arc<Fts5Expr>,
    first: i64,
    last: i64,
    inst_token: bool,
}

impl SortSource<'_> {
    fn with_cursor<T>(
        &mut self,
        host: &mut dyn SqlHost,
        callback: impl FnOnce(&mut Fts5Cursor, &mut Fts5CallbackTable<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        let cursor = self
            .cursor
            .as_deref_mut()
            .ok_or_else(|| misuse("FTS5 sort source is not open"))?;
        // The source borrows the outer expression only during a cursor operation.
        cursor.expression = self.expression.take();
        let result = callback(
            cursor,
            &mut Fts5CallbackTable {
                table: self.table,
                state: self.state,
                host,
                registry: self.registry,
                encoding: self.encoding,
            },
        );
        *self.expression = cursor.expression.take();
        result
    }

    fn opened_cursor(&self) -> DbResult<&Fts5Cursor> {
        self.cursor
            .as_deref()
            .ok_or_else(|| misuse("FTS5 sort source is not open"))
    }

    fn outcome(cursor: &Fts5Cursor) -> StepOutcome {
        if cursor.eof() {
            StepOutcome::Done
        } else {
            StepOutcome::Row
        }
    }
}

impl ScopedVtabSource for SortSource<'_> {
    fn open(&mut self, _: &mut dyn SqlHost) -> DbResult<()> {
        if self.cursor.is_some() {
            return Err(misuse("FTS5 sort source is already open"));
        }
        let mut cursor = Fts5Cursor::new(self.registry.allocate_cursor_id()?);
        cursor.state.plan = Some(Fts5Plan::Source);
        cursor.last = self.last;
        *self.cursor = Some(Box::new(cursor));
        Ok(())
    }

    fn close(&mut self, host: &mut dyn SqlHost) {
        if let Some(cursor) = self.cursor.take() {
            let _ = cursor.close(&mut Fts5CallbackTable {
                table: self.table,
                state: self.state,
                host,
                registry: self.registry,
                encoding: self.encoding,
            });
        }
    }

    fn rewind(&mut self, host: &mut dyn SqlHost) -> DbResult<StepOutcome> {
        let (expr, first, inst_token) = (self.query, self.first, self.inst_token);
        self.with_cursor(host, |cursor, table| {
            if let Some(old) = cursor.expression.take() {
                let _ = old.close(&mut table.table.index, table.host);
            }
            cursor.cache.reset_query();
            let _ = cursor.content.release(&mut table.table.storage, table.host);
            cursor.start_match(table, expr, Fts5ExprOrder::Ascending, first, inst_token)?;
            Ok(Self::outcome(cursor))
        })
    }

    fn next(&mut self, host: &mut dyn SqlHost) -> DbResult<StepOutcome> {
        self.with_cursor(host, |cursor, table| {
            cursor.next(table)?;
            Ok(Self::outcome(cursor))
        })
    }

    fn rowid(&self) -> DbResult<i64> {
        self.opened_cursor()?.rowid()
    }

    fn column(
        &mut self,
        host: &mut dyn SqlHost,
        column: usize,
        ctx: &mut dyn FunctionContext,
    ) -> DbResult<()> {
        let column =
            i32::try_from(column).map_err(|_| crate::types::standard_error(ResultCode::RANGE))?;
        self.with_cursor(host, |cursor, table| {
            cursor.column(table, ctx, column, false)
        })
    }

    fn call_auxiliary(
        &mut self,
        host: &mut dyn SqlHost,
        name: &[u8],
        ctx: &mut dyn FunctionContext,
        args: &[FunctionValue<'_>],
    ) -> DbResult<()> {
        let id = self
            .registry
            .find_function(name)
            .ok_or_else(|| misuse("unknown FTS5 sort auxiliary"))?;
        // The FTS5 dispatch ABI includes the hidden cursor argument.
        let cursor = Mem::from_value(
            Value::Integer(self.opened_cursor()?.id()),
            Default::default(),
        );
        let mut values = Vec::new();
        values.try_reserve_exact(args.len() + 1)?;
        values.push(cursor.callback_value());
        values.extend_from_slice(args);
        self.with_cursor(host, |cursor, table| {
            cursor.invoke_auxiliary(table, id, ctx, &values)
        })
    }
}

#[cfg(test)]
enum RankKey {
    Null,
    Integer(i64),
    Real(f64),
    Text(Vec<u8>),
    Blob(Vec<u8>),
}

#[cfg(test)]
impl RankKey {
    fn from_cell(mut cell: Mem<'_>, encoding: Encoding) -> DbResult<Self> {
        cell.change_encoding(encoding)?;
        cell.expand_blob()?;
        Ok(match cell.into_value()? {
            Value::Null | Value::NoChange => Self::Null,
            Value::Integer(n) | Value::IntReal(n) => Self::Integer(n),
            Value::Real(n) if n.is_nan() => Self::Null,
            Value::Real(n) => Self::Real(n),
            Value::Text { bytes, .. } => Self::Text(bytes),
            Value::Blob(bytes) => Self::Blob(bytes),
            Value::ZeroBlob(_) | Value::BlobWithZeros { .. } => {
                return Err(misuse("FTS5 sort key BLOB was not expanded"));
            }
        })
    }

    fn class(&self) -> u8 {
        match self {
            Self::Null => 0,
            Self::Integer(_) | Self::Real(_) => 1,
            Self::Text(_) => 2,
            Self::Blob(_) => 3,
        }
    }

    fn compare(&self, other: &Self) -> Ordering {
        fn integer_real(integer: i64, real: f64) -> Ordering {
            let end = -(i64::MIN as f64);
            if real >= end {
                Ordering::Less
            } else if real < -end {
                Ordering::Greater
            } else {
                integer.cmp(&(real as i64)).then_with(|| {
                    (integer as f64)
                        .partial_cmp(&real)
                        .expect("non-NaN sort key")
                })
            }
        }
        use RankKey::*;
        match (self, other) {
            (Integer(a), Integer(b)) => a.cmp(b),
            (Real(a), Real(b)) => a.partial_cmp(b).expect("non-NaN sort key"),
            (Integer(a), Real(b)) => integer_real(*a, *b),
            (Real(a), Integer(b)) => integer_real(*b, *a).reverse(),
            (Text(a), Text(b)) | (Blob(a), Blob(b)) => a.cmp(b),
            _ => self.class().cmp(&other.class()),
        }
    }
}

#[cfg(test)]
struct RankResult {
    encoding: Encoding,
    result: Mem<'static>,
    error: Option<DbError>,
    aggregate: Option<Box<dyn Any + Send>>,
    limit: usize,
}

#[cfg(test)]
impl RankResult {
    fn new(encoding: Encoding) -> Self {
        Self {
            encoding,
            result: Mem::from_value(Value::Null, Default::default()),
            error: None,
            aggregate: None,
            limit: core::sqlitelimit::SQLITE_MAX_LENGTH as usize,
        }
    }

    fn finish(self) -> DbResult<RankKey> {
        if let Some(error) = self.error {
            return Err(error);
        }
        RankKey::from_cell(self.result, self.encoding)
    }
}

fn is_contentless(config: &Fts5Config, include_unindexed: bool) -> bool {
    config.content == Fts5Content::None
        || (include_unindexed && config.content == Fts5Content::Unindexed)
}

fn special_insert(
    table: &mut Fts5CallbackTable<'_>,
    load_tokenizer: &mut Fts5StorageTokenizerLoader<'_>,
    command: &[u8],
    argument: FunctionValue<'_>,
) -> DbResult<()> {
    let equal = |name| command.eq_ignore_ascii_case(name);
    if equal(b"delete-all") || equal(b"rebuild") {
        let config = &table.table.config;
        if equal(b"delete-all") && config.content == Fts5Content::Normal {
            return Err(DbError::new(
                ResultCode::ERROR,
                "'delete-all' may only be used with a contentless or external content fts5 table",
            ));
        }
        if equal(b"rebuild") && is_contentless(config, true) {
            return Err(DbError::new(
                ResultCode::ERROR,
                "'rebuild' may not be used with a contentless fts5 table",
            ));
        }
        table.with_storage_loader(load_tokenizer, |ctx, index, storage| {
            if equal(b"delete-all") {
                storage.delete_all(ctx, index)
            } else {
                storage.rebuild(ctx, index)
            }
        })?;
        let config = &mut table.table.config;
        config.settings.cookie = config.settings.cookie.wrapping_sub(1);
        sqlite3_fts5_index_load_config(&mut table.table.index, table.host, config, table.encoding)
    } else if equal(b"optimize") {
        table.with_storage(|ctx, index, storage| storage.optimize(ctx, index))
    } else if equal(b"merge") {
        table.with_storage(|ctx, index, storage| {
            storage.merge(ctx, index, argument.int_value() as i32)
        })
    } else if equal(b"integrity-check") {
        table.with_storage_loader(load_tokenizer, |ctx, index, storage| {
            storage.integrity(ctx, index, argument.int_value() as i32)
        })
    } else {
        // The update dispatcher already marked all of the host's MATCH cursors.
        table.flush(std::iter::empty())?;
        if equal(b"flush") {
            return Ok(());
        }
        sqlite3_fts5_index_load_config(
            &mut table.table.index,
            table.host,
            &mut table.table.config,
            table.encoding,
        )?;
        let cell = argument.copy_cell()?;
        let encoding = cell.encoding();
        let mut value = cell.into_value()?;
        if table
            .table
            .config
            .set_value(command, &mut value, encoding)?
            == ConfigValueStatus::Rejected
        {
            return Err(DbError::new(ResultCode::ERROR, "SQL logic error"));
        }
        table.with_storage(|ctx, index, storage| {
            storage.config_value(ctx, index, command, Some(&value), 0)
        })
    }
}

fn indexed_update_is_content_only(
    config: &Fts5Config,
    values: &[FunctionValue<'_>],
    rowid_changed: bool,
) -> DbResult<bool> {
    let mut changed = false;
    let mut unchanged = false;
    for (column, value) in config.columns.iter().zip(values) {
        if !column.unindexed {
            unchanged |= value.is_no_change();
            changed |= !value.is_no_change();
        }
    }
    if !changed && !rowid_changed {
        Ok(true)
    } else if !config.contentless_delete || unchanged {
        Err(table_error(
            ResultCode::ERROR,
            if config.contentless_delete {
                b"cannot UPDATE a subset of columns on fts5 contentless-delete table: %s"
            } else {
                b"cannot UPDATE contentless fts5 table: %s"
            },
            &[Text(Some(&config.table))],
        ))
    } else {
        Ok(false)
    }
}

fn storage_insert(
    ctx: &mut Fts5StorageContext<'_>,
    index: &mut Fts5Index,
    storage: &mut Fts5Storage,
    rowid: &Value,
    values: &[FunctionValue<'_>],
) -> DbResult<i64> {
    let rowid = storage.content_insert(ctx, false, rowid, values)?;
    storage.index_insert(ctx, index, values, rowid)?;
    Ok(rowid)
}

fn update_inner(
    table: &mut Fts5CallbackTable<'_>,
    load_tokenizer: &mut Fts5StorageTokenizerLoader<'_>,
    args: &[FunctionValue<'_>],
    conflict: ConflictAction,
) -> DbResult<Option<i64>> {
    let config = &table.table.config;
    let old = match args[0].copy_cell()?.into_value()? {
        Value::Null => None,
        Value::Integer(rowid) => Some(rowid),
        _ => return Err(misuse("invalid FTS5 old rowid")),
    };
    if args.len() == 1 {
        let rowid = old.ok_or_else(|| misuse("FTS5 delete has no rowid"))?;
        if is_contentless(config, true) && !config.contentless_delete {
            return Err(table_error(
                ResultCode::ERROR,
                b"cannot DELETE from contentless fts5 table: %s",
                &[Text(Some(&config.table))],
            ));
        }
        table.with_storage_loader(load_tokenizer, |ctx, index, storage| {
            storage.delete(ctx, index, rowid, None, false)
        })?;
        return Ok(None);
    }
    let ncol = config.columns.len();
    let values = &args[2..2 + ncol];
    let command = args[2 + ncol];
    if old.is_none() && !command.is_null() {
        let mut command = command.copy_cell()?;
        let command = c_string(
            command
                .value_text(Encoding::Utf8)?
                .ok_or_else(|| misuse("FTS5 command has no text"))?,
        );
        if config.content != Fts5Content::Normal && command.eq_ignore_ascii_case(b"delete") {
            if config.contentless_delete {
                return Err(DbError::new(
                    ResultCode::ERROR,
                    "'delete' may not be used with a contentless_delete=1 table",
                ));
            }
            if let Value::Integer(rowid) = args[1].copy_cell()?.into_value()? {
                table.with_storage_loader(load_tokenizer, |ctx, index, storage| {
                    storage.delete(ctx, index, rowid, Some(values), false)
                })?;
            }
        } else {
            special_insert(table, load_tokenizer, command, args[3 + ncol])?;
        }
        return Ok(None);
    }

    let rowid = numeric_value(args[1])?;
    let integer_rowid = integer_limit(&rowid);
    if !config.locale {
        for &value in values {
            let mut cell = value.copy_cell()?;
            cell.expand_blob()?;
            if cell.callback_value().borrowed_blob().is_some_and(|blob| {
                sqlite3_fts5_is_locale_value(blob, table.registry.locale_header())
            }) {
                return Err(DbError::new(
                    ResultCode::MISMATCH,
                    "fts5_locale() requires locale=1",
                ));
            }
        }
    }
    let replace = conflict == ConflictAction::Replace
        && (config.content == Fts5Content::Normal || config.contentless_delete);
    let Some(old) = old else {
        return table.with_storage_loader(load_tokenizer, |ctx, index, storage| {
            if let (true, Some(rowid)) = (replace, integer_rowid) {
                storage.delete(ctx, index, rowid, None, false)?;
            }
            storage_insert(ctx, index, storage, &rowid, values).map(Some)
        });
    };

    let new = match rowid {
        Value::Integer(n) | Value::IntReal(n) => n,
        Value::Real(n) => real_to_i64(n),
        _ => args[1].int_value(),
    };
    let content_only =
        is_contentless(config, true) && indexed_update_is_content_only(config, values, old != new)?;
    if integer_rowid.is_none() {
        return Err(DbError::new(ResultCode::MISMATCH, "datatype mismatch"));
    }
    table.with_storage_loader(load_tokenizer, |ctx, index, storage| {
        let rowid = Value::Integer(new);
        let result = (|| {
            if old != new && !replace {
                // Detect a duplicate destination before mutating postings.
                storage.find_delete_row(ctx, old)?;
                let new = storage.content_insert(ctx, false, &rowid, values)?;
                storage.delete(ctx, index, old, None, false)?;
                storage.index_insert(ctx, index, values, new)?;
                Ok(new)
            } else if content_only {
                storage.find_delete_row(ctx, old)?;
                storage.content_insert(ctx, true, &rowid, values)
            } else {
                storage.delete(ctx, index, old, None, true)?;
                if old != new {
                    storage.delete(ctx, index, new, None, false)?;
                }
                storage_insert(ctx, index, storage, &rowid, values)
            }
        })();
        let _ = storage.release_delete_row(ctx.host);
        result.map(Some)
    })
}

/// Dispatch xUpdate with SQLite's old/new rowid, column, and hidden arguments.
/// `cursors` contains only open cursors for this table.
pub fn fts5_update<'a>(
    table: &mut Fts5CallbackTable<'_>,
    args: &[FunctionValue<'_>],
    conflict: ConflictAction,
    cursors: impl IntoIterator<Item = &'a mut Fts5CursorState>,
) -> Result<Option<i64>, Fts5UpdateError> {
    table.table.check_tokenizer_error()?;
    let config = &mut table.table.config;
    if args.len() != 1 && args.len().checked_sub(4) != Some(config.columns.len()) {
        return Err(misuse("wrong number of FTS5 update arguments").into());
    }
    if config.settings.page_size.is_none() {
        config.load(table.host, config.settings.cookie, table.encoding)?;
    }
    table.trip_match_cursors(cursors)?;
    let registry = table.registry;
    let mut tokenizer_diagnostic = None;
    let result = update_inner(
        table,
        &mut |name, args| {
            registry.load_tokenizer_with_diagnostic(name, args, &mut tokenizer_diagnostic)
        },
        args,
        conflict,
    );
    let tokenizer_error = table.table.storage.tokenize_error();
    sqlite3_fts5_index_close_reader(&mut table.table.index, table.host);
    table
        .table
        .finish_update(tokenizer_error, result)
        .map_err(|error| {
            // A nested statement's constraint message is not FTS5's zErrMsg.
            if let Some(diagnostic) = tokenizer_diagnostic {
                Fts5UpdateError::Diagnostic(diagnostic)
            } else if error.code.primary() == ResultCode::CONSTRAINT {
                Fts5UpdateError::Code(error.code)
            } else {
                Fts5UpdateError::Diagnostic(error)
            }
        })
}

#[derive(Debug, PartialEq, Eq)]
pub enum Fts5UpdateError {
    Code(ResultCode),
    Diagnostic(DbError),
}

impl From<DbError> for Fts5UpdateError {
    fn from(error: DbError) -> Self {
        Self::Diagnostic(error)
    }
}

#[cfg(test)]
impl FunctionContext for RankResult {
    fn connection_encoding(&self) -> Encoding {
        self.encoding
    }

    fn set_result(&mut self, value: Value) {
        let len = match &value {
            Value::Text { bytes, .. } | Value::Blob(bytes) => bytes.len(),
            _ => 0,
        };
        if len > self.limit {
            self.set_error(crate::types::standard_error(ResultCode::TOOBIG));
            return;
        }
        self.result = Mem::from_value(value, Default::default());
    }

    fn set_result_transient(&mut self, bytes: &[u8], encoding: Option<Encoding>) {
        match copy_bytes(bytes) {
            Ok(bytes) => self.set_result(match encoding {
                Some(encoding) => Value::Text { bytes, encoding },
                None => Value::Blob(bytes),
            }),
            Err(error) => self.set_error(error),
        }
    }

    fn set_result_pointer(
        &mut self,
        value: Box<dyn Any + Send + Sync>,
        tag: &[u8],
        destructor: Option<FuncDestructor>,
    ) {
        if let Err(error) = self.result.set_pointer(value, tag, destructor) {
            self.set_error(error);
        }
    }

    fn set_result_subtype(&mut self, subtype: u8) {
        self.result.set_subtype(Some(subtype));
    }

    fn argument_subtype(&self, _index: usize) -> Option<u8> {
        // The arguments are SQL literals in the rank specification.
        None
    }

    fn set_error(&mut self, error: DbError) {
        if !self
            .error
            .as_ref()
            .is_some_and(|error| error.code == ResultCode::NOMEM)
        {
            self.error = Some(error);
        }
    }

    fn set_error_nomem(&mut self) {
        self.set_error(DbError::new(ResultCode::NOMEM, "out of memory"));
    }

    fn aggregate_state(&mut self) -> &mut Option<Box<dyn Any + Send>> {
        &mut self.aggregate
    }

    fn collation(&self) -> Option<ResolvedCollation<'_>> {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index::format::{Fts5Structure, FTS5_AVERAGES_ROWID, FTS5_STRUCTURE_ROWID};
    use crate::index::query::{sqlite3_fts5_index_begin_write, sqlite3_fts5_index_write};
    use crate::spine::{
        Fts5Auxiliary, Fts5Token, Fts5TokenCallback, Fts5TokenizeInput, Fts5Tokenizer,
        Fts5TokenizerFactory,
    };
    use crate::types::{Fts5Context, Fts5Registration};
    use core::sqliteint::{BlobId, BlobMode, VariableNumber};
    use std::collections::BTreeMap;
    use std::ops::ControlFlow;
    use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};
    use std::sync::{Arc, Mutex};

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    fn cell(value: Value) -> Mem<'static> {
        Mem::from_value(value, Default::default())
    }

    #[test]
    fn best_index_selects_one_rank_and_equality_without_omitting_rowid_or_patterns() {
        use Fts5ConstraintOp::*;
        let (mut config, mut state) =
            Fts5Config::parse(&[b"fts5", b"main", b"ft", b"a", b"b UNINDEXED"]).unwrap();
        state.tokenizer.pattern = Fts5Pattern::Like;
        let constraint = |column, op| Fts5Constraint {
            column,
            op,
            usable: true,
        };
        let order = |column| {
            [Fts5OrderBy {
                column,
                descending: true,
            }]
        };
        let constraints = [
            constraint(-1, Ge),
            constraint(0, Like),
            constraint(1, Glob),
            constraint(3, Eq),
            constraint(3, Match),
            constraint(2, Match),
            constraint(-1, Eq),
        ];
        let plan = fts5_best_index(&config, &state, &constraints, &order(3)).unwrap();
        assert_eq!(plan.idx_str, b"L0rM2=");
        assert_eq!(plan.idx_num, FTS5_BI_ORDER_RANK | FTS5_BI_ORDER_DESC);
        assert!(plan.unique && plan.order_by_consumed);
        assert_eq!((plan.estimated_cost, plan.estimated_rows), (25000.0, 1));
        assert_eq!(
            plan.usage
                .iter()
                .map(|use_| (use_.argv_index, use_.omit))
                .collect::<Vec<_>>(),
            [
                (0, false),
                (1, false),
                (0, false),
                (2, true),
                (0, false),
                (3, true),
                (4, false)
            ],
        );
        config.token_data = true;
        let ranges = [
            constraint(-1, Le),
            constraint(-1, Gt),
            constraint(2, Match),
            constraint(0, Match),
        ];
        let plan = fts5_best_index(&config, &state, &ranges, &order(-1)).unwrap();
        assert!(!plan.order_by_consumed && !plan.unique);
        assert_eq!(plan.idx_str, b"M2M0<>");
        assert_eq!((plan.estimated_cost, plan.estimated_rows), (125000.0, 625));
        let rejected = Fts5Constraint {
            usable: false,
            ..constraint(2, Match)
        };
        assert_eq!(
            fts5_best_index(&config, &state, &[rejected], &[])
                .unwrap_err()
                .code,
            ResultCode::CONSTRAINT,
        );
        state.preparing = true;
        assert_eq!(
            fts5_best_index(&config, &state, &[], &[])
                .unwrap_err()
                .message_bytes(),
            b"recursively defined fts5 content table",
        );
    }

    #[test]
    fn limits_preserve_integer_precision_without_coercing_sql_reals_or_blobs() {
        for (value, expected) in [
            (text(b"9223372036854775807"), Some(i64::MAX)),
            (text(b"-9223372036854775808"), Some(i64::MIN)),
            (text(b"9007199254740993"), Some(9_007_199_254_740_993)),
            (text(b"9223372036854775808"), None),
            (text(b"3.0"), None),
            (text(b"3e0"), None),
            (Value::Real(3.0), None),
            (Value::Blob(b"3".to_vec()), None),
        ] {
            assert_eq!(
                integer_limit(&numeric_value(cell(value).callback_value()).unwrap()),
                expected
            );
        }
    }

    #[test]
    fn locale_values_are_connection_scoped_and_use_the_first_nul_separator() {
        let header = [9; FTS5_LOCALE_HDR_SIZE];
        assert_eq!(sqlite3_fts5_decode_locale_value(&header, &header), Ok(None));
        let mut blob = header.to_vec();
        blob.extend_from_slice(b"fr-\xff");
        assert_eq!(
            sqlite3_fts5_decode_locale_value(&blob, &header)
                .unwrap_err()
                .code,
            ResultCode::MISMATCH,
        );
        blob.extend_from_slice(b"\0a\0\xff");
        assert_eq!(sqlite3_fts5_decode_locale_value(&blob, &[0; 16]), Ok(None));
        assert_eq!(
            sqlite3_fts5_decode_locale_value(&blob, &header),
            Ok(Some((&b"a\0\xff"[..], &b"fr-\xff"[..]))),
        );
    }

    struct Tokenizer;

    impl Fts5TokenizerFactory for Tokenizer {
        fn create(&self, _: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> {
            Ok(Box::new(Self))
        }
    }

    impl Fts5Tokenizer for Tokenizer {
        fn tokenize(
            &self,
            input: Fts5TokenizeInput<'_>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            if input.text == b"bad" {
                return Err(DbError::new(ResultCode::ERROR, "tokenizer failed"));
            }
            emit(Fts5Token {
                text: input.locale.unwrap_or(input.text),
                start: 0,
                end: input.text.len(),
                flags: 0,
            })
        }
    }

    struct Rank;

    impl<'a> Fts5Auxiliary<Fts5Context<'a>> for Rank {
        fn call(
            &self,
            cursor: &mut Fts5Context<'a>,
            sql: &mut dyn FunctionContext,
            args: &[FunctionValue<'_>],
        ) {
            assert_eq!(
                args.iter()
                    .map(|value| value.int_value())
                    .collect::<Vec<_>>(),
                [0, 1]
            );
            match cursor.inst_count() {
                Ok(count) => sql.set_result(Value::Integer(i64::from(count))),
                Err(error) => sql.set_error(error),
            }
        }
    }

    fn registry() -> Fts5Registry {
        let mut registry = Fts5Registry::new(|_| Ok(())).unwrap();
        let mut overload = |_: &[u8]| Ok(());
        let mut api = registry.registration_api(&mut overload);
        assert!(api
            .create_tokenizer_v2(
                b"test",
                Fts5Registration {
                    implementation: Box::new(Tokenizer),
                    user_data: None,
                }
            )
            .is_ok());
        assert!(api
            .create_function(
                b"bm25",
                Fts5Registration {
                    implementation: Box::new(Rank),
                    user_data: None,
                }
            )
            .is_ok());
        registry
    }

    const SORT_TABLE_ID: VirtualTableId = VirtualTableId(47);

    struct Statement {
        rows: Vec<Vec<Mem<'static>>>,
        values: Vec<Vec<Value>>,
        step: usize,
        bound: Vec<(VariableNumber, Value)>,
        content_lookup: bool,
        sort: Option<(Vec<u8>, Vec<u8>, bool)>,
        source_open: bool,
        rank_args: bool,
        drop_table: bool,
    }

    struct Host {
        id: u32,
        statements: BTreeMap<u32, Statement>,
        structure: Vec<u8>,
        blob_rowid: Option<i64>,
        events: Vec<&'static str>,
        seen_bounds: Vec<(VariableNumber, Value)>,
        content: BTreeMap<i64, Vec<Value>>,
        rank_sql: Vec<Vec<u8>>,
        deny_sort: bool,
        sort_lifecycle: Arc<Mutex<Vec<&'static str>>>,
        deny_repeat_rank_select: bool,
        ignore_rank_column: bool,
        ignore_rowid_column: bool,
        rank_limit: Option<usize>,
        content_step_error: Option<DbError>,
        reset_results: std::collections::VecDeque<DbResult<()>>,
        finalize_error: Option<DbError>,
    }

    impl Host {
        fn new() -> Self {
            Self {
                id: 0,
                statements: BTreeMap::new(),
                structure: Fts5Structure::default().encode(0).unwrap(),
                blob_rowid: None,
                events: Vec::new(),
                seen_bounds: Vec::new(),
                content: BTreeMap::new(),
                rank_sql: Vec::new(),
                deny_sort: false,
                sort_lifecycle: Default::default(),
                deny_repeat_rank_select: false,
                ignore_rank_column: false,
                ignore_rowid_column: false,
                rank_limit: None,
                content_step_error: None,
                reset_results: Default::default(),
                finalize_error: None,
            }
        }

        fn authorize_rank_select(&mut self, sql: &[u8]) -> DbResult<()> {
            self.rank_sql.push(sql.to_vec());
            if self.deny_repeat_rank_select && self.rank_sql.len() > 1 {
                return Err(DbError::new(ResultCode::AUTH, "second rank SELECT denied"));
            }
            Ok(())
        }

        fn halt_sort(
            &mut self,
            stmt: StatementId,
            source: &mut dyn ScopedVtabSource,
            finalizing: bool,
        ) {
            let statement = self.statements.get_mut(&stmt.0).unwrap();
            if std::mem::take(&mut statement.source_open) {
                if finalizing {
                    self.sort_lifecycle.lock().unwrap().push("sort profiled");
                }
                source.close(self);
                if !finalizing {
                    self.sort_lifecycle.lock().unwrap().push("sort profiled");
                }
            }
        }
    }

    impl SqlHost for Host {
        fn prepare(&mut self, sql: &[u8], flags: PrepareFlags) -> DbResult<Option<StatementId>> {
            let content_lookup = sql.starts_with(b"SELECT ") && sql.ends_with(b" T.'rowid'=?");
            let mut sort = None;
            let mut rank_args = false;
            let values = if sql.starts_with(b"SELECT k, v FROM ") {
                vec![vec![text(b"version"), Value::Integer(4)]]
            } else if sql.ends_with(b".data_version") {
                vec![vec![Value::Integer(1)]]
            } else if matches!(sql, b"SELECT 'a,b', 1" | b"SELECT 1.0" | b"SELECT 1") {
                rank_args = true;
                assert!(flags.contains(PrepareFlags::PERSISTENT.union(PrepareFlags::FROM_DDL)));
                self.authorize_rank_select(sql)?;
                vec![crate::config::sort_rank_args(&sql[b"SELECT ".len()..], Encoding::Utf8)?
                    .into_iter()
                    .map(Mem::into_value)
                    .collect::<DbResult<Vec<_>>>()?]
            } else if sql.starts_with(b"SELECT rowid, rank FROM ") {
                assert_eq!(flags, PrepareFlags::PERSISTENT);
                self.authorize_rank_select(sql)?;
                if self.deny_sort {
                    return Err(DbError::new(
                        ResultCode::AUTH,
                        "access to ft.rank is prohibited",
                    ));
                }
                let sql = std::str::from_utf8(sql).unwrap();
                let (_, order) = sql.split_once(" ORDER BY ").unwrap();
                let (name, args) = order.split_once("(\"ft\"").unwrap();
                let (args, dir) = args.rsplit_once(") ").unwrap();
                sort = Some((
                    name.as_bytes().to_vec(),
                    args.strip_prefix(", ").unwrap_or(args).as_bytes().to_vec(),
                    dir == "DESC",
                ));
                Vec::new()
            } else if sql.ends_with(b" DESC") {
                [9, 4]
                    .into_iter()
                    .map(|rowid| {
                        self.content
                            .get(&rowid)
                            .cloned()
                            .unwrap_or_else(|| vec![Value::Integer(rowid)])
                    })
                    .collect()
            } else if sql.starts_with(b"DROP TABLE") || sql.ends_with(b"=?") {
                Vec::new()
            } else {
                panic!("unexpected SQL: {}", String::from_utf8_lossy(sql));
            };
            let rows = values
                .iter()
                .map(|row| row.iter().cloned().map(cell).collect())
                .collect();
            self.id += 1;
            self.statements.insert(
                self.id,
                Statement {
                    rows,
                    values,
                    step: 0,
                    bound: Vec::new(),
                    content_lookup,
                    sort,
                    source_open: false,
                    rank_args,
                    drop_table: sql.starts_with(b"DROP TABLE"),
                },
            );
            Ok(Some(StatementId(self.id)))
        }

        fn bind(
            &mut self,
            stmt: StatementId,
            parameter: VariableNumber,
            value: &Value,
        ) -> DbResult<()> {
            self.statements
                .get_mut(&stmt.0)
                .unwrap()
                .bound
                .push((parameter, value.clone()));
            self.seen_bounds.push((parameter, value.clone()));
            Ok(())
        }

        fn step(&mut self, stmt: StatementId) -> DbResult<StepOutcome> {
            if let Some(error) = self.content_step_error.take() {
                return Err(error);
            }
            let statement = self.statements.get_mut(&stmt.0).unwrap();
            if statement.content_lookup && statement.step == 0 {
                let Some((1, rowid)) = statement.bound.last() else {
                    panic!("content lookup without a rowid");
                };
                let rowid = cell(rowid.clone()).callback_value().int_value();
                statement.values = self.content.get(&rowid).cloned().into_iter().collect();
                statement.rows = statement
                    .values
                    .iter()
                    .map(|row| row.iter().cloned().map(cell).collect())
                    .collect();
            }

            statement.step += 1;
            Ok(if statement.step <= statement.rows.len() {
                StepOutcome::Row
            } else {
                StepOutcome::Done
            })
        }

        fn step_with_vtab_source(
            &mut self,
            stmt: StatementId,
            table: VirtualTableId,
            source: &mut dyn ScopedVtabSource,
        ) -> DbResult<StepOutcome> {
            assert_eq!(table, SORT_TABLE_ID);
            let statement = &self.statements[&stmt.0];
            let (name, args, descending) = statement.sort.clone().expect("sort SELECT");
            let initialize = statement.step == 0;
            let result = (|| {
                if !initialize {
                    return self.step(stmt);
                }
                self.events.push("sort statement traced");
                let values = crate::config::sort_rank_args(&args, Encoding::Utf8)?;
                let args: Vec<_> = values.iter().map(Mem::callback_value).collect();
                let mut rows = Vec::new();
                source.open(self)?;
                self.statements.get_mut(&stmt.0).unwrap().source_open = true;
                let mut step = source.rewind(self)?;
                while step == StepOutcome::Row {
                    let mut key = RankResult::new(Encoding::Utf8);
                    if let Some(limit) = self.rank_limit {
                        key.limit = limit;
                    }
                    if name.eq_ignore_ascii_case(b"length") || name.eq_ignore_ascii_case(b"substr") {
                        let mut hidden = RankResult::new(Encoding::Utf8);
                        source.column(self, 1, &mut hidden)?;
                        let id = hidden.result.callback_value().int_value().to_string();
                        if name.eq_ignore_ascii_case(b"substr") {
                            let start = usize::try_from(args[0].int_value() - 1).unwrap();
                            key.set_result(text(id.as_bytes().get(start..).unwrap_or_default()));
                        } else {
                            key.set_result(Value::Integer(id.len() as i64));
                        }
                    } else {
                        source.call_auxiliary(self, &name, &mut key, &args)?;
                    }
                    let mut poslists = RankResult::new(Encoding::Utf8);
                    if !self.ignore_rank_column {
                        source.column(self, 2, &mut poslists)?;
                    }
                    let rowid = if self.ignore_rowid_column {
                        Value::Null
                    } else {
                        Value::Integer(source.rowid()?)
                    };
                    rows.push((key.finish()?, vec![rowid, poslists.result.into_value()?]));
                    step = source.next(self)?;
                }
                rows.sort_by(|(a, _), (b, _)| {
                    let order = a.compare(b);
                    if descending {
                        order.reverse()
                    } else {
                        order
                    }
                });
                let statement = self.statements.get_mut(&stmt.0).unwrap();
                statement.values = rows.into_iter().map(|(_, row)| row).collect();
                statement.rows = statement
                    .values
                    .iter()
                    .map(|row| row.iter().cloned().map(cell).collect())
                    .collect();
                self.step(stmt)
            })();
            if !matches!(result, Ok(StepOutcome::Row)) {
                self.halt_sort(stmt, source, false);
            }
            result
        }

        fn finalize_with_vtab_source(
            &mut self,
            stmt: StatementId,
            table: VirtualTableId,
            source: &mut dyn ScopedVtabSource,
        ) -> DbResult<()> {
            assert_eq!(table, SORT_TABLE_ID);
            self.halt_sort(stmt, source, true);
            self.finalize(stmt)
        }
        fn column(&self, stmt: StatementId, column: usize) -> DbResult<&Value> {
            let statement = &self.statements[&stmt.0];
            Ok(&statement.values[statement.step - 1][column])
        }

        fn column_value(&self, stmt: StatementId, column: usize) -> DbResult<FunctionValue<'_>> {
            let statement = &self.statements[&stmt.0];
            Ok(statement.rows[statement.step - 1][column].callback_value())
        }

        fn column_blob(&mut self, stmt: StatementId, column: usize) -> DbResult<Option<&[u8]>> {
            Ok(match self.column(stmt, column)? {
                Value::Blob(bytes) => Some(bytes),
                Value::Null => None,
                other => panic!("unexpected BLOB projection {other:?}"),
            })
        }
        fn reset(&mut self, stmt: StatementId) -> DbResult<()> {
            self.statements.get_mut(&stmt.0).unwrap().step = 0;
            self.reset_results.pop_front().unwrap_or(Ok(()))
        }
        fn clear_bindings(&mut self, stmt: StatementId) -> DbResult<()> {
            self.statements.get_mut(&stmt.0).unwrap().bound.clear();
            Ok(())
        }
        fn finalize(&mut self, stmt: StatementId) -> DbResult<()> {
            let statement = self.statements.remove(&stmt.0).unwrap();
            assert!(!statement.source_open);
            if statement.rank_args {
                self.events.push("rank arguments profiled");
                self.sort_lifecycle.lock().unwrap().push("rank arguments profiled");
            }
            if statement.drop_table {
                Ok(())
            } else {
                self.finalize_error.take().map_or(Ok(()), Err)
            }
        }
        fn changes(&self) -> i64 {
            unreachable!()
        }
        fn last_insert_rowid(&self) -> i64 {
            unreachable!()
        }
        fn set_last_insert_rowid(&mut self, _: i64) {
            unreachable!()
        }
        fn blob_open(
            &mut self,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            rowid: i64,
            _: BlobMode,
        ) -> DbResult<BlobId> {
            assert!(matches!(rowid, FTS5_STRUCTURE_ROWID | FTS5_AVERAGES_ROWID));
            self.blob_rowid = Some(rowid);
            Ok(BlobId(1))
        }
        fn blob_reopen(&mut self, _: BlobId, rowid: i64) -> DbResult<()> {
            assert!(matches!(rowid, FTS5_STRUCTURE_ROWID | FTS5_AVERAGES_ROWID));
            self.blob_rowid = Some(rowid);
            Ok(())
        }
        fn blob_size(&self, _: BlobId) -> DbResult<usize> {
            Ok(if self.blob_rowid == Some(FTS5_STRUCTURE_ROWID) {
                self.structure.len()
            } else {
                0
            })
        }
        fn blob_read(&mut self, _: BlobId, offset: usize, out: &mut [u8]) -> DbResult<()> {
            if self.blob_rowid == Some(FTS5_STRUCTURE_ROWID) {
                out.copy_from_slice(&self.structure[offset..offset + out.len()]);
            } else {
                assert!(out.is_empty());
            }
            Ok(())
        }
        fn blob_write(&mut self, _: BlobId, _: usize, _: &[u8]) -> DbResult<()> {
            unreachable!()
        }
        fn blob_close(&mut self, _: BlobId) -> DbResult<()> {
            self.blob_rowid = None;
            Ok(())
        }
    }

    impl Fts5ConnectHost for Host {
        fn declare_fts5(&mut self, sql: &[u8]) -> DbResult<()> {
            assert!(sql.starts_with(b"CREATE TABLE x("));
            self.events.push("declared");
            Ok(())
        }
        fn enable_fts5_constraint_support(&mut self) -> DbResult<()> {
            self.events.push("constraint support");
            Ok(())
        }
        fn mark_fts5_innocuous(&mut self) -> DbResult<()> {
            self.events.push("innocuous");
            Ok(())
        }
    }

    fn posting(table: &mut Fts5CallbackTable<'_>, rowid: i64, positions: i32) {
        sqlite3_fts5_index_begin_write(
            &mut table.table.index,
            table.host,
            &mut table.table.config,
            table.encoding,
            false,
            rowid,
        )
        .unwrap();
        for offset in 0..positions {
            sqlite3_fts5_index_write(
                &mut table.table.index,
                &table.table.config,
                0,
                offset,
                b"key",
            )
            .unwrap();
        }
    }

    #[test]
    fn reconnect_defers_tokenizer_construction_and_keeps_its_diagnostic() {
        struct FailingTokenizer(Arc<AtomicUsize>);

        impl Fts5TokenizerFactory for FailingTokenizer {
            fn create(&self, _: &[&[u8]]) -> DbResult<Box<dyn Fts5Tokenizer>> {
                self.0.fetch_add(1, AtomicOrdering::Relaxed);
                Err(DbError::new(ResultCode::CONSTRAINT, "constructor failed"))
            }
        }

        let attempts = Arc::new(AtomicUsize::new(0));
        let mut registry = registry();
        assert!(registry
            .registration_api(&mut |_| Ok(()))
            .create_tokenizer_v2(
                b"failing",
                Fts5Registration {
                    implementation: Box::new(FailingTokenizer(attempts.clone())),
                    user_data: None,
                },
            )
            .is_ok());
        let mut host = Host::new();
        let mut table = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[
                b"fts5",
                b"main",
                b"ft",
                b"a",
                b"tokenize=failing",
                b"content=''",
                b"columnsize=0",
            ],
            Encoding::Utf8,
        )
        .unwrap();
        let mut table = table.callbacks(&mut host, &registry);
        let prepare = |table: &mut Fts5CallbackTable<'_>, input| {
            Fts5Query::prepare(table, 1, 0, b"M1", &[cell(text(input)).callback_value()])
                .err()
                .expect("expected MATCH preparation to fail")
        };
        let syntax = prepare(&mut table, b"@");
        assert_eq!(syntax.code, ResultCode::ERROR);
        assert_eq!(syntax.message_bytes(), b"fts5: syntax error near \"@\"");
        assert_eq!(attempts.load(AtomicOrdering::Relaxed), 0);
        for (index, input) in [b"term".as_slice(), b"term @"].into_iter().enumerate() {
            let constructor = prepare(&mut table, input);
            assert_eq!(constructor.code, ResultCode::CONSTRAINT);
            assert_eq!(
                constructor.message_bytes(),
                b"error in tokenizer constructor"
            );
            assert_eq!(attempts.load(AtomicOrdering::Relaxed), index + 1);
        }
        let args = [
            cell(Value::Null),
            cell(Value::Integer(1)),
            cell(text(b"term")),
            cell(Value::Null),
            cell(Value::Null),
        ];
        assert_eq!(
            fts5_update(
                &mut table,
                &args.each_ref().map(Mem::callback_value),
                ConflictAction::Abort,
                [],
            ),
            Err(Fts5UpdateError::Diagnostic(DbError::new(
                ResultCode::CONSTRAINT,
                "error in tokenizer constructor",
            )))
        );
    }

    #[test]
    fn phrase_scan_keeps_text_locale_and_connection_cursor_ids_in_step() {
        struct PhraseRows;

        impl Fts5Auxiliary<Fts5Context<'_>> for PhraseRows {
            fn call(
                &self,
                cursor: &mut Fts5Context<'_>,
                sql: &mut dyn FunctionContext,
                _: &[FunctionValue<'_>],
            ) {
                let mut visited = Vec::new();
                let result = cursor.query_phrase(0, None, &mut |child| {
                    let rowid = child.rowid();
                    let (text, locale) = match rowid {
                        7 => (b"first".as_slice(), b"en_US".as_slice()),
                        13 => (b"second".as_slice(), b"de_DE".as_slice()),
                        _ => panic!("unexpected phrase result: {rowid}"),
                    };
                    assert_eq!(child.column_text(0)?, Some(text));
                    assert_eq!(child.column_locale(0)?, Some(locale));
                    visited.push(rowid);
                    Ok(ControlFlow::Continue(()))
                });
                assert_eq!(visited, [7, 13]);
                match result {
                    Ok(()) => sql.set_result(Value::Integer(visited.len() as i64)),
                    Err(error) => sql.set_error(error),
                }
            }
        }

        let mut registry = registry();
        assert!(registry
            .registration_api(&mut |_| Ok(()))
            .create_function(
                b"phrase_rows",
                Fts5Registration {
                    implementation: Box::new(PhraseRows),
                    user_data: None,
                },
            )
            .is_ok());
        let mut host = Host::new();
        host.content
            .insert(7, vec![Value::Integer(7), text(b"first"), text(b"en_US")]);
        host.content.insert(
            13,
            vec![Value::Integer(13), text(b"second"), text(b"de_DE")],
        );
        let mut table = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a", b"locale=1"],
            Encoding::Utf8,
        )
        .unwrap();
        let mut table = table.callbacks(&mut host, &registry);
        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        posting(&mut table, 7, 1);
        posting(&mut table, 13, 1);
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            0,
            b"M1",
            &[cell(text(b"key")).callback_value()],
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        let mut sql = RankResult::new(Encoding::Utf8);
        cursor
            .invoke_auxiliary(
                &mut table,
                registry.find_function(b"phrase_rows").unwrap(),
                &mut sql,
                &[cell(Value::Integer(cursor.id())).callback_value()],
            )
            .unwrap();
        assert!(matches!(sql.finish().unwrap(), RankKey::Integer(2)));
        assert_eq!(cursor.rowid(), Ok(7));
        cursor.close(&mut table).unwrap();

        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            0,
            b"M1",
            &[cell(text(b"*id")).callback_value()],
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        let mut sql = RankResult::new(Encoding::Utf8);
        cursor.column(&mut table, &mut sql, 1, false).unwrap();
        assert!(matches!(sql.finish().unwrap(), RankKey::Integer(3)));
        cursor.close(&mut table).unwrap();
    }

    #[test]
    fn localized_update_is_searchable_through_the_match_cursor() {
        let registry = registry();
        let mut host = Host::new();
        let mut table = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[
                b"fts5",
                b"main",
                b"ft",
                b"a",
                b"content=''",
                b"columnsize=0",
                b"locale=1",
                b"tokenize=test",
            ],
            Encoding::Utf8,
        )
        .unwrap();
        let mut table = table.callbacks(&mut host, &registry);
        let localized = |text: &[u8]| {
            let mut blob = registry.locale_header().to_vec();
            blob.extend_from_slice(b"key\0");
            blob.extend_from_slice(text);
            cell(Value::Blob(blob))
        };
        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        let args = [
            cell(Value::Null),
            cell(Value::Integer(i64::MAX)),
            localized(b"document\0text"),
            cell(Value::Null),
            cell(Value::Null),
        ];
        let args = args.each_ref().map(Mem::callback_value);
        assert_eq!(
            fts5_update(&mut table, &args, ConflictAction::Abort, []),
            Ok(Some(i64::MAX))
        );
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            0,
            b"M1",
            &[localized(b"query").callback_value()],
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        assert_eq!(cursor.rowid(), Ok(i64::MAX));
        cursor.next(&mut table).unwrap();
        assert!(cursor.eof());
        cursor.close(&mut table).unwrap();
    }

    #[test]
    fn sorted_match_uses_ascending_source_rowids_and_preserves_position_lists() {
        let registry = registry();
        let mut host = Host::new();
        let mut table = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a"],
            Encoding::Utf8,
        )
        .unwrap();
        table.set_virtual_table_id(SORT_TABLE_ID);
        assert_eq!(host.events, ["declared", "constraint support", "innocuous"]);
        let mut table = table.callbacks(&mut host, &registry);
        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        posting(&mut table, 1, 1);
        posting(&mut table, 4, 2);
        posting(&mut table, 6, 1);
        posting(&mut table, 9, 2);
        posting(&mut table, 12, 3);
        let mut blob = registry.locale_header().to_vec();
        blob.extend_from_slice(b"key\0ignored\0text");
        let args = [
            cell(Value::Blob(blob)),
            cell(text(b"BM25('a,b', 1)")),
            cell(Value::Integer(4)),
            cell(text(b"10")),
        ];
        let args = args.each_ref().map(Mem::callback_value);
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            FTS5_BI_ORDER_RANK | FTS5_BI_ORDER_DESC,
            b"M1r><",
            &args,
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        for (rowid, count) in [(4, 2), (9, 2), (6, 1)] {
            assert_eq!(cursor.rowid(), Ok(rowid));
            let mut sql = RankResult::new(Encoding::Utf8);
            cursor.column(&mut table, &mut sql, 2, false).unwrap();
            assert!(matches!(sql.finish().unwrap(), RankKey::Integer(n) if n == count));
            cursor.next(&mut table).unwrap();
        }
        assert!(cursor.eof());
        let mut cursor = cursor.release_query(&mut table).unwrap();
        let scalar_rank = cell(text(b"length()"));
        let expr = cell(text(b"key"));
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            FTS5_BI_ORDER_RANK,
            b"M1r",
            &[expr.callback_value(), scalar_rank.callback_value()],
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        assert_eq!(cursor.rowid(), Ok(1));
        let mut sql = RankResult::new(Encoding::Utf8);
        assert_eq!(
            cursor
                .column(&mut table, &mut sql, 0, false)
                .unwrap_err()
                .code,
            FTS5_CORRUPT
        );
        assert_eq!(
            cursor
                .column(&mut table, &mut sql, 2, false)
                .unwrap_err()
                .message_bytes(),
            b"no such function: length"
        );
        cursor.close(&mut table).unwrap();
        assert_eq!(
            host.events
                .iter()
                .filter(|&&e| e == "sort statement traced")
                .count(),
            2
        );
        assert!(host
            .rank_sql
            .iter()
            .any(|sql| sql.ends_with(b"ORDER BY length(\"ft\") ASC")));
    }

    #[test]
    fn sorted_match_propagates_authorizer_denial_before_default_rank_runs() {
        let registry = registry();
        let mut host = Host::new();
        host.deny_sort = true;
        let mut table = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a"],
            Encoding::Utf8,
        )
        .unwrap();
        table.set_virtual_table_id(SORT_TABLE_ID);
        let mut table = table.callbacks(&mut host, &registry);
        for rank in [b"bm25()".as_slice(), b"length()"] {
            let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                FTS5_BI_ORDER_RANK,
                b"M1r",
                &[
                    cell(text(b"key")).callback_value(),
                    cell(text(rank)).callback_value(),
                ],
            )
            .unwrap();
            let error = cursor.filter(&mut table, &query).unwrap_err();
            assert_eq!(
                error,
                DbError::new(ResultCode::AUTH, "access to ft.rank is prohibited")
            );
            assert!(cursor.eof());
            cursor.close(&mut table).unwrap();
        }
        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            0,
            b"M1",
            &[cell(text(b"*id")).callback_value()],
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        let mut sql = RankResult::new(Encoding::Utf8);
        cursor.column(&mut table, &mut sql, 1, false).unwrap();
        assert!(matches!(sql.finish().unwrap(), RankKey::Integer(3)));
        cursor.close(&mut table).unwrap();
        assert_eq!(
            host.rank_sql,
            [
                b"SELECT rowid, rank FROM 'main'.'ft' ORDER BY bm25(\"ft\") ASC".as_slice(),
                b"SELECT rowid, rank FROM 'main'.'ft' ORDER BY length(\"ft\") ASC".as_slice()
            ]
        );
    }

    #[test]
    fn sorted_source_close_and_profile_follow_step_and_finalize_order() {
        struct TrackedAuxdata(Arc<Mutex<Vec<&'static str>>>);

        impl Drop for TrackedAuxdata {
            fn drop(&mut self) {
                self.0.lock().unwrap().push("auxdata destroyed");
            }
        }

        struct Rank(Arc<Mutex<Vec<&'static str>>>);

        impl Fts5Auxiliary<Fts5Context<'_>> for Rank {
            fn call(
                &self,
                cursor: &mut Fts5Context<'_>,
                sql: &mut dyn FunctionContext,
                _: &[FunctionValue<'_>],
            ) {
                if cursor.aux_data().is_none() {
                    if let Err(error) =
                        cursor.set_aux_data(Some(Box::new(TrackedAuxdata(self.0.clone()))))
                    {
                        sql.set_error(error);
                        return;
                    }
                }
                sql.set_result(Value::Integer(cursor.rowid()));
            }
        }

        let mut registry = registry();
        let mut host = Host::new();
        let lifecycle = host.sort_lifecycle.clone();
        registry
            .registration_api(&mut |_| Ok(()))
            .create_function(
                b"tracked_rank",
                Fts5Registration {
                    implementation: Box::new(Rank(lifecycle.clone())),
                    user_data: None,
                },
            )
            .unwrap();
        let mut live = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a"],
            Encoding::Utf8,
        )
        .unwrap();
        live.set_virtual_table_id(SORT_TABLE_ID);
        let mut table = live.callbacks(&mut host, &registry);
        posting(&mut table, 1, 1);
        for exhaust in [true, false] {
            lifecycle.lock().unwrap().clear();
            let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                FTS5_BI_ORDER_RANK,
                b"M1r",
                &[
                    cell(text(b"key")).callback_value(),
                    cell(text(b"tracked_rank()")).callback_value(),
                ],
            )
            .unwrap();
            cursor.filter(&mut table, &query).unwrap();
            assert_eq!(cursor.rowid(), Ok(1));
            assert!(lifecycle.lock().unwrap().is_empty());
            if exhaust {
                cursor.next(&mut table).unwrap();
                assert!(cursor.eof());
                assert_eq!(*lifecycle.lock().unwrap(), ["auxdata destroyed", "sort profiled"]);
            }
            cursor.close(&mut table).unwrap();
            let expected = if exhaust {
                ["auxdata destroyed", "sort profiled"]
            } else {
                ["sort profiled", "auxdata destroyed"]
            };
            assert_eq!(*lifecycle.lock().unwrap(), expected);
        }
    }

    #[test]
    fn missing_rank_auxiliary_keeps_arguments_live_until_after_sort_finalize() {
        let registry = registry();
        let mut host = Host::new();
        let lifecycle = host.sort_lifecycle.clone();
        let mut live = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a"],
            Encoding::Utf8,
        )
        .unwrap();
        live.set_virtual_table_id(SORT_TABLE_ID);
        let mut table = live.callbacks(&mut host, &registry);
        posting(&mut table, 1, 1);
        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            FTS5_BI_ORDER_RANK,
            b"M1r",
            &[
                cell(text(b"key")).callback_value(),
                cell(text(b"substr(1)")).callback_value(),
            ],
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        assert_eq!(cursor.rowid(), Ok(1));
        let mut sql = RankResult::new(Encoding::Utf8);
        let error = cursor.column(&mut table, &mut sql, 2, false).unwrap_err();
        assert_eq!(error.message_bytes(), b"no such function: substr");
        assert!(lifecycle.lock().unwrap().is_empty());
        cursor.close(&mut table).unwrap();
        assert_eq!(*lifecycle.lock().unwrap(), ["sort profiled", "rank arguments profiled"]);
    }

    #[test]
    fn argument_bearing_sort_authorizes_only_the_sort_select_until_rank_is_projected() {
        struct WeightedRank;

        impl Fts5Auxiliary<Fts5Context<'_>> for WeightedRank {
            fn call(
                &self,
                cursor: &mut Fts5Context<'_>,
                sql: &mut dyn FunctionContext,
                args: &[FunctionValue<'_>],
            ) {
                let [weight] = args else {
                    panic!("expected a single rank argument");
                };
                assert_eq!(
                    weight.copy_cell().unwrap().into_value(),
                    Ok(Value::Real(1.0))
                );
                sql.set_result(Value::Integer(-i64::from(cursor.inst_count().unwrap())));
            }
        }

        let mut registry = registry();
        registry
            .registration_api(&mut |_| Ok(()))
            .create_function(
                b"bm25",
                Fts5Registration {
                    implementation: Box::new(WeightedRank),
                    user_data: None,
                },
            )
            .unwrap();
        let mut host = Host::new();
        host.deny_repeat_rank_select = true;
        let mut live = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a"],
            Encoding::Utf8,
        )
        .unwrap();
        live.set_virtual_table_id(SORT_TABLE_ID);
        let mut table = live.callbacks(&mut host, &registry);
        posting(&mut table, 7, 1);
        posting(&mut table, 9, 2);
        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            FTS5_BI_ORDER_RANK,
            b"M1r",
            &[
                cell(text(b"key")).callback_value(),
                cell(text(b"bm25(1.0)")).callback_value(),
            ],
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        assert_eq!(cursor.rowid(), Ok(9));
        cursor.next(&mut table).unwrap();
        assert_eq!(cursor.rowid(), Ok(7));

        let mut sql = RankResult::new(Encoding::Utf8);
        assert_eq!(
            cursor.column(&mut table, &mut sql, 2, false),
            Err(DbError::new(ResultCode::AUTH, "second rank SELECT denied"))
        );
        cursor.close(&mut table).unwrap();
        assert_eq!(
            host.rank_sql,
            [
                b"SELECT rowid, rank FROM 'main'.'ft' ORDER BY bm25(\"ft\", 1.0) ASC".as_slice(),
                b"SELECT 1.0",
            ]
        );
    }

    #[test]
    fn match_auxiliary_dispatch_preserves_metadata_and_typed_results() {
        struct Metadata;
        impl Fts5Auxiliary<Fts5Context<'_>> for Metadata {
            fn call(
                &self,
                cursor: &mut Fts5Context<'_>,
                sql: &mut dyn FunctionContext,
                args: &[FunctionValue<'_>],
            ) {
                let [subtyped, pointer] = args else {
                    panic!("expected two SQL arguments")
                };
                let subtype = subtyped.subtype().unwrap();
                let payload = pointer
                    .with_pointer(b"input", |value: &i64| *value)
                    .unwrap();
                sql.set_result_pointer(
                    Box::new((cursor.rowid(), subtype, payload)),
                    b"output",
                    None,
                );
            }
        }
        let mut registry = registry();
        registry
            .registration_api(&mut |_| Ok(()))
            .create_function(
                b"metadata",
                Fts5Registration {
                    implementation: Box::new(Metadata),
                    user_data: None,
                },
            )
            .unwrap();
        let mut host = Host::new();
        let mut live = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a", b"locale=1"],
            Encoding::Utf8,
        )
        .unwrap();
        let mut table = live.callbacks(&mut host, &registry);
        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        posting(&mut table, 17, 1);
        let mut malformed = registry.locale_header().to_vec();
        malformed.extend_from_slice(b"truncated-locale");
        let error = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            0,
            b"M1",
            &[cell(Value::Blob(malformed)).callback_value()],
        )
        .err()
        .unwrap();
        assert_eq!(error, crate::types::standard_error(ResultCode::MISMATCH));
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            0,
            b"M1",
            &[cell(text(b"key")).callback_value()],
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        let mut subtyped = cell(Value::Integer(1));
        subtyped.set_subtype(Some(b'J'));
        let mut pointer = Mem::default();
        pointer.set_pointer(42_i64, b"input", None).unwrap();
        let hidden = cell(Value::Integer(cursor.id()));
        let mut sql = RankResult::new(Encoding::Utf8);
        cursor
            .invoke_auxiliary(
                &mut table,
                registry.find_function(b"metadata").unwrap(),
                &mut sql,
                &[
                    hidden.callback_value(),
                    subtyped.callback_value(),
                    pointer.callback_value(),
                ],
            )
            .unwrap();
        assert!(sql.error.is_none());
        assert_eq!(
            sql.result
                .with_pointer(b"output", |value: &Box<dyn Any + Send + Sync>| {
                    value.downcast_ref::<(i64, u8, i64)>().copied()
                })
                .flatten(),
            Some((17, b'J', 42))
        );
        cursor.close(&mut table).unwrap();
    }

    #[test]
    fn sorted_rank_honors_authorizer_substitutions_for_both_dispatch_paths() {
        let registry = registry();
        let mut host = Host::new();
        host.ignore_rank_column = true;
        host.ignore_rowid_column = true;
        let mut live = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a"],
            Encoding::Utf8,
        )
        .unwrap();
        live.set_virtual_table_id(SORT_TABLE_ID);
        let mut table = live.callbacks(&mut host, &registry);
        posting(&mut table, 7, 1);
        for rank in [b"bm25(0, 1)".as_slice(), b"length()"] {
            let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                FTS5_BI_ORDER_RANK,
                b"M1r",
                &[
                    cell(text(b"key")).callback_value(),
                    cell(text(rank)).callback_value(),
                ],
            )
            .unwrap();
            cursor.filter(&mut table, &query).unwrap();
            assert_eq!(cursor.rowid(), Ok(0));
            assert_eq!(
                cursor
                    .sorter
                    .as_ref()
                    .unwrap()
                    .poslists(crate::spine::Fts5Detail::Full)
                    .unwrap()
                    .get(0),
                Ok(&[][..])
            );
            cursor.close(&mut table).unwrap();
        }
    }

    #[test]
    fn sorts_use_host_result_limits_and_keep_rank_arguments_live_until_close() {
        struct LargeRank;
        impl Fts5Auxiliary<Fts5Context<'_>> for LargeRank {
            fn call(
                &self,
                _: &mut Fts5Context<'_>,
                sql: &mut dyn FunctionContext,
                _: &[FunctionValue<'_>],
            ) {
                sql.set_result_transient(&[b'x'; 150], Some(Encoding::Utf8));
            }
        }
        let mut registry = registry();
        registry
            .registration_api(&mut |_| Ok(()))
            .create_function(
                b"large_rank",
                Fts5Registration {
                    implementation: Box::new(LargeRank),
                    user_data: None,
                },
            )
            .unwrap();
        let mut host = Host::new();
        host.rank_limit = Some(100);
        let mut live = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a"],
            Encoding::Utf8,
        )
        .unwrap();
        live.set_virtual_table_id(SORT_TABLE_ID);
        let mut table = live.callbacks(&mut host, &registry);
        posting(&mut table, 7, 1);
        {
            let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                FTS5_BI_ORDER_RANK,
                b"M1r",
                &[
                    cell(text(b"key")).callback_value(),
                    cell(text(b"large_rank()")).callback_value(),
                ],
            )
            .unwrap();
            assert_eq!(
                cursor.filter(&mut table, &query),
                Err(crate::types::standard_error(ResultCode::TOOBIG))
            );
            cursor.close(&mut table).unwrap();
        }
        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        let query = Fts5Query::prepare(
            &mut table,
            cursor.id(),
            0,
            b"M1r",
            &[
                cell(text(b"key")).callback_value(),
                cell(text(b"bm25('a,b', 1)")).callback_value(),
            ],
        )
        .unwrap();
        cursor.filter(&mut table, &query).unwrap();
        let mut sql = RankResult::new(Encoding::Utf8);
        cursor.column(&mut table, &mut sql, 2, false).unwrap();
        assert!(matches!(sql.finish().unwrap(), RankKey::Integer(1)));
        let stmt = cursor.rank.as_ref().unwrap().statement.unwrap();
        assert_eq!(table.host.column_value(stmt, 1).unwrap().int_value(), 1);
        cursor.close(&mut table).unwrap();
        assert_eq!(host.events.last(), Some(&"rank arguments profiled"));
        assert!(!host.statements.contains_key(&stmt.0));
    }

    #[test]
    fn snippet_scan_without_match_keeps_nomem_only_without_a_column_candidate() {
        let mut registry = registry();
        crate::aux::sqlite3_fts5_aux_init(&mut registry.registration_api(&mut |_| Ok(()))).unwrap();
        let mut host = Host::new();
        host.content
            .insert(9, vec![Value::Integer(9), text(b"one")]);
        let mut live = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a", b"columnsize=0"],
            Encoding::Utf8,
        )
        .unwrap();
        let mut table = live.callbacks(&mut host, &registry);
        let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
        let query =
            Fts5Query::prepare(&mut table, cursor.id(), FTS5_BI_ORDER_DESC, b"", &[]).unwrap();
        cursor.filter(&mut table, &query).unwrap();
        assert_eq!(cursor.state.plan, Some(Fts5Plan::Scan));
        let auxiliary = registry.find_function(b"snippet").unwrap();
        for column in [1, 0] {
            let args = [
                cell(Value::Integer(cursor.id())),
                cell(Value::Integer(column)),
                cell(text(b"[")),
                cell(text(b"]")),
                cell(text(b"...")),
                cell(Value::Integer(5)),
            ];
            let mut sql = RankResult::new(Encoding::Utf8);
            cursor
                .invoke_auxiliary(
                    &mut table,
                    auxiliary,
                    &mut sql,
                    &args.each_ref().map(Mem::callback_value),
                )
                .unwrap();
            if column == 1 {
                assert_eq!(
                    sql.error,
                    Some(crate::types::standard_error(ResultCode::NOMEM))
                );
            } else {
                assert!(sql.error.is_none());
                assert_eq!(sql.result.into_value(), Ok(text(b"one")));
            }
        }
        cursor.close(&mut table).unwrap();
    }

    #[test]
    fn sorted_retokenization_uses_the_expression_rowid_before_reconstruction() {
        struct RankByRowid;
        impl Fts5Auxiliary<Fts5Context<'_>> for RankByRowid {
            fn call(
                &self,
                cursor: &mut Fts5Context<'_>,
                sql: &mut dyn FunctionContext,
                _: &[FunctionValue<'_>],
            ) {
                sql.set_result(Value::Integer(cursor.rowid()));
            }
        }
        struct InstanceToken;
        impl Fts5Auxiliary<Fts5Context<'_>> for InstanceToken {
            fn call(
                &self,
                cursor: &mut Fts5Context<'_>,
                sql: &mut dyn FunctionContext,
                _: &[FunctionValue<'_>],
            ) {
                match cursor.inst_token(0, 0) {
                    Ok(Some(token)) => sql.set_result_transient(token, Some(Encoding::Utf8)),
                    Ok(None) => sql.set_result(Value::Null),
                    Err(error) => sql.set_error(error),
                }
            }
        }
        let mut registry = Fts5Registry::new(|_| Ok(())).unwrap();
        let mut register = |_: &[u8]| Ok(());
        let mut api = registry.registration_api(&mut register);
        crate::tokenize::tokenizer_init(&mut api, |_, _| unreachable!("Porter not requested"))
            .unwrap();
        for (name, implementation) in [
            (
                b"by_rowid".as_slice(),
                Box::new(RankByRowid) as Box<crate::types::Fts5ExtensionFunction>,
            ),
            (b"instance_token".as_slice(), Box::new(InstanceToken)),
        ] {
            api.create_function(
                name,
                Fts5Registration {
                    implementation,
                    user_data: None,
                },
            )
            .unwrap();
        }
        let mut host = Host::new();
        host.content
            .insert(1, vec![Value::Integer(1), text(b"key both alpha")]);
        host.content
            .insert(2, vec![Value::Integer(2), text(b"key beta")]);
        let mut live = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[b"fts5", b"main", b"ft", b"a", b"detail=none", b"prefix=3"],
            Encoding::Utf8,
        )
        .unwrap();
        live.set_virtual_table_id(SORT_TABLE_ID);
        let mut table = live.callbacks(&mut host, &registry);
        posting(&mut table, 1, 1);
        sqlite3_fts5_index_write(&mut table.table.index, &table.table.config, 0, 1, b"both")
            .unwrap();
        sqlite3_fts5_index_write(&mut table.table.index, &table.table.config, 0, 1, b"alpha")
            .unwrap();
        posting(&mut table, 2, 1);
        sqlite3_fts5_index_write(&mut table.table.index, &table.table.config, 0, 2, b"beta")
            .unwrap();

        for (expr, trailing_match, expected_token) in [
            (b"key*".as_slice(), true, None),
            (b"key* AND both", false, None),
            (b"alp* OR bet*", true, Some(b"alpha".as_slice())),
        ] {
            let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                FTS5_BI_ORDER_RANK,
                b"M1r",
                &[
                    cell(text(expr)).callback_value(),
                    cell(text(b"by_rowid()")).callback_value(),
                ],
            )
            .unwrap();
            cursor.filter(&mut table, &query).unwrap();
            assert_eq!(cursor.rowid(), Ok(1));
            let mut sql = RankResult::new(Encoding::Utf8);
            cursor
                .invoke_auxiliary(
                    &mut table,
                    registry.find_function(b"instance_token").unwrap(),
                    &mut sql,
                    &[cell(Value::Integer(cursor.id())).callback_value()],
                )
                .unwrap();
            match (sql.finish().unwrap(), expected_token) {
                (RankKey::Null, None) => {}
                (RankKey::Text(actual), Some(expected)) => assert_eq!(actual, expected),
                _ => panic!("unexpected reconstructed token for {expr:?}"),
            }
            cursor.next(&mut table).unwrap();
            if trailing_match {
                assert_eq!(cursor.rowid(), Ok(2));
            } else {
                assert!(cursor.eof());
            }
            cursor.close(&mut table).unwrap();
        }
    }

    #[test]
    fn content_scan_and_lookup_take_the_nonrow_result_from_reset() {
        let registry = registry();
        let step = DbError::new(ResultCode::BUSY, "step status");
        let reset = DbError::new(ResultCode::IOERR, "reset diagnostic");
        for fail_reset in [false, true] {
            let mut host = Host::new();
            let mut live = Fts5FullTable::connect(
                &mut host,
                &registry,
                &[b"fts5", b"main", b"ft", b"a"],
                Encoding::Utf8,
            )
            .unwrap();
            let mut table = live.callbacks(&mut host, &registry);
            let mut cursor = Fts5Cursor::new(registry.allocate_cursor_id().unwrap());
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                FTS5_BI_ORDER_ROWID | FTS5_BI_ORDER_DESC,
                b"><",
                &[
                    cell(Value::Integer(1)).callback_value(),
                    cell(Value::Integer(9)).callback_value(),
                ],
            )
            .unwrap();
            host.content_step_error = Some(step.clone());
            host.reset_results = [if fail_reset {
                Err(reset.clone())
            } else {
                Ok(())
            }]
            .into();
            let mut table = live.callbacks(&mut host, &registry);
            assert_eq!(
                cursor.filter(&mut table, &query),
                if fail_reset {
                    Err(reset.clone())
                } else {
                    Ok(())
                }
            );
            assert!(cursor.eof());
            cursor.close(&mut table).unwrap();

            host.content_step_error = Some(step.clone());
            host.reset_results = [
                Ok(()),
                if fail_reset {
                    Err(reset.clone())
                } else {
                    Ok(())
                },
            ]
            .into();
            let mut table = live.callbacks(&mut host, &registry);
            let mut content = ContentCursor::default();
            let error = table
                .with_storage(|ctx, _, storage| content.seek(ctx, storage, 7, true))
                .unwrap_err();
            if fail_reset {
                assert_eq!(error, reset);
            } else {
                assert_eq!(error.code, FTS5_CORRUPT);
                assert!(error.message_bytes().starts_with(b"fts5: missing row 7"));
            }
            content
                .release(&mut table.table.storage, table.host)
                .unwrap();
        }
    }

    #[test]
    fn cursor_close_and_destroy_discard_cleanup_only_errors() {
        let registry = registry();
        let mut host = Host::new();
        let mut live = Some(
            Fts5FullTable::connect(
                &mut host,
                &registry,
                &[b"fts5", b"main", b"ft", b"a"],
                Encoding::Utf8,
            )
            .unwrap(),
        );
        let failure = DbError::new(ResultCode::IOERR, "cleanup failed");
        {
            let mut table = live.as_mut().unwrap().callbacks(&mut host, &registry);
            let mut cursor = Fts5Cursor::new(registry.allocate_cursor_id().unwrap());
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                FTS5_BI_ORDER_ROWID | FTS5_BI_ORDER_DESC,
                b"><",
                &[
                    cell(Value::Integer(1)).callback_value(),
                    cell(Value::Integer(9)).callback_value(),
                ],
            )
            .unwrap();
            cursor.filter(&mut table, &query).unwrap();
            assert!(!cursor.eof());
            host.reset_results.push_back(Err(failure.clone()));
            let mut table = live.as_mut().unwrap().callbacks(&mut host, &registry);
            cursor.close(&mut table).unwrap();
        }
        assert!(host.reset_results.is_empty());
        host.finalize_error = Some(failure);
        let table = live.as_ref().unwrap();
        table.prepare_destroy().unwrap().execute(&mut host).unwrap();
        assert_eq!(live.take().unwrap().disconnect(&mut host), Ok(()));
        assert!(live.is_none() && host.statements.is_empty() && host.finalize_error.is_none());
    }

    #[test]
    fn scan_refilters_to_special_without_reusing_the_previous_row() {
        let registry = registry();
        let mut host = Host::new();
        let mut live = Some(
            Fts5FullTable::connect(
                &mut host,
                &registry,
                &[b"fts5", b"main", b"ft", b"a"],
                Encoding::Utf8,
            )
            .unwrap(),
        );
        {
            let mut table = live.as_mut().unwrap().callbacks(&mut host, &registry);
            let mut cursor = Fts5Cursor::open(&mut table, []).unwrap();
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                FTS5_BI_ORDER_ROWID | FTS5_BI_ORDER_DESC,
                b"><",
                &[
                    cell(Value::Integer(4)).callback_value(),
                    cell(Value::Integer(9)).callback_value(),
                ],
            )
            .unwrap();
            cursor.filter(&mut table, &query).unwrap();
            assert_eq!(cursor.rowid(), Ok(9));
            cursor.next(&mut table).unwrap();
            assert_eq!(cursor.rowid(), Ok(4));
            let mut cursor = cursor.release_query(&mut table).unwrap();
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                0,
                b"=",
                &[cell(text(b"4.0")).callback_value()],
            )
            .unwrap();
            cursor.filter(&mut table, &query).unwrap();
            assert!(cursor.eof());
            let mut cursor = cursor.release_query(&mut table).unwrap();
            let query = Fts5Query::prepare(
                &mut table,
                cursor.id(),
                0,
                b"M1",
                &[cell(text(b"*  ID ignored")).callback_value()],
            )
            .unwrap();
            cursor.filter(&mut table, &query).unwrap();
            assert_eq!(cursor.rowid(), Ok(0));
            let mut sql = RankResult::new(Encoding::Utf8);
            cursor.column(&mut table, &mut sql, 1, false).unwrap();
            assert!(matches!(sql.finish().unwrap(), RankKey::Integer(1)));
            cursor.next(&mut table).unwrap();
            assert!(cursor.eof());
            cursor.close(&mut table).unwrap();
        }
        assert_eq!(
            host.seen_bounds,
            [
                (1, Value::Integer(9)),
                (2, Value::Integer(4)),
                (1, Value::Real(4.0))
            ]
        );
        let table = live.as_ref().unwrap();
        table.prepare_destroy().unwrap().execute(&mut host).unwrap();
        live.take().unwrap().disconnect(&mut host).unwrap();
        assert!(live.is_none() && host.statements.is_empty());
    }

    #[test]
    fn rejected_contentless_writes_trip_only_match_cursors() {
        let registry = registry();
        let mut host = Host::new();
        let mut table = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[
                b"fts5",
                b"main",
                b"ft",
                b"a",
                b"b",
                b"c UNINDEXED",
                b"content=''",
                b"contentless_delete=1",
            ],
            Encoding::Utf8,
        )
        .unwrap();
        let no_change = cell(Value::NoChange);
        let change = cell(text(b"value"));
        let no_change = no_change.callback_value();
        let change = change.callback_value();
        let columns = [no_change, no_change, change];
        assert!(indexed_update_is_content_only(&table.table.config, &columns, false).unwrap());
        assert!(!indexed_update_is_content_only(
            &table.table.config,
            &[change, change, change],
            true
        )
        .unwrap());
        let rowid = cell(Value::Integer(7));
        let rowid = rowid.callback_value();
        let null = cell(Value::Null);
        let null = null.callback_value();
        let mut matched = Fts5CursorState {
            plan: Some(Fts5Plan::Match),
            needs_reseek: false,
        };
        let mut sorted = Fts5CursorState {
            plan: Some(Fts5Plan::SortedMatch),
            needs_reseek: false,
        };
        let mut table = table.callbacks(&mut host, &registry);
        let Fts5UpdateError::Diagnostic(error) = fts5_update(
            &mut table,
            &[rowid, rowid, change, no_change, change, null, null],
            ConflictAction::Replace,
            [&mut matched, &mut sorted],
        )
        .unwrap_err() else {
            panic!("expected an FTS5 diagnostic");
        };
        assert_eq!(
            error.message_bytes(),
            b"cannot UPDATE a subset of columns on fts5 contentless-delete table: ft"
        );
        assert!(matched.needs_reseek && !sorted.needs_reseek);
    }

    #[test]
    fn failed_document_tokenization_blocks_filter_and_sync_until_rollback() {
        let registry = registry();
        let mut host = Host::new();
        let mut table = Fts5FullTable::connect(
            &mut host,
            &registry,
            &[
                b"fts5",
                b"main",
                b"ft",
                b"a",
                b"content=''",
                b"columnsize=0",
            ],
            Encoding::Utf8,
        )
        .unwrap();
        let args = [
            cell(Value::Null),
            cell(Value::Integer(5)),
            cell(text(b"bad")),
            cell(Value::Null),
            cell(Value::Null),
        ];
        let args = args.each_ref().map(Mem::callback_value);
        let mut table = table.callbacks(&mut host, &registry);
        let Fts5UpdateError::Diagnostic(error) =
            fts5_update(&mut table, &args, ConflictAction::Abort, []).unwrap_err()
        else {
            panic!("expected an FTS5 diagnostic");
        };
        assert_eq!(error.message_bytes(), b"tokenizer failed");
        let special = cell(text(b"*id"));
        assert!(matches!(
            Fts5Query::prepare(&mut table, 1, 0, b"M1", &[special.callback_value()]),
            Err(error) if error.message_bytes() == b"fts5 tokenizer error",
        ));
        let error = table
            .transaction(Fts5TransactionOp::Sync, std::iter::empty())
            .unwrap_err();
        assert_eq!(error.message_bytes(), b"fts5 tokenizer error");
        table
            .transaction(Fts5TransactionOp::Rollback, std::iter::empty())
            .unwrap();
        assert!(Fts5Query::prepare(&mut table, 1, 0, b"M1", &[special.callback_value()]).is_ok());
    }
}
