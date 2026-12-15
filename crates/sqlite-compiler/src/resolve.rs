//! Prepare-time binding of SQL expressions to sources, functions and result columns.

use std::{mem, sync::Arc};

use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{
    Affinity, AuthorizerDecision, Bitmask, ColumnFlags, ConflictAction, ConnectionFlags, DbError,
    DbFlags, DbId, DbResult, Expr, ExprArguments, ExprDetail, ExprFlags, ExprList, ExprListItem,
    ExprListRef, ExprLiteral, ExprNameKind, ExprNameMatch, ExprOp, ExprOrigin, FuncDef,
    FunctionId, FunctionImplementation, JoinType, NameContextId, NameContextUse, NameFlags, OnOrUsing, Parse,
    ResolverScopes, ResultCode, SchemaId, SchemaLoadState, SchemaRoot, Select, SelectFlags,
    SelectId, SourceArguments, SourceBinding, SrcItem, SrcList, Table, TableFlags, TableId,
    TriggerOp, UnresolvedFunction, WalkControl, Walker, Window, BMS, SQLITE_FUNC_CONSTANT,
    SQLITE_FUNC_INTERNAL, SQLITE_FUNC_MINMAX, SQLITE_FUNC_SLOCHNG, SQLITE_FUNC_UNLIKELY,
    SQLITE_FUNC_WINDOW, SQLITE_SUBTYPE, XN_ROWID,
};
use core::sqliteint::{PrepareFlags, SQLITE_FUNC_DIRECT, SQLITE_FUNC_UNSAFE};
use core::util::atof;
use syntax::parse::{
    TK_AGG_FUNCTION, TK_BETWEEN, TK_BLOB, TK_CASE, TK_CAST, TK_COLLATE, TK_COLUMN, TK_DOT, TK_EQ,
    TK_EXISTS, TK_FLOAT, TK_FUNCTION, TK_GE, TK_GT, TK_ID, TK_IN, TK_INTEGER, TK_IS, TK_ISNOT,
    TK_ISNULL, TK_LE, TK_LT, TK_NE, TK_NOTNULL, TK_NULL, TK_ORDER, TK_ROW, TK_SELECT, TK_STRING,
    TK_TRIGGER, TK_TRUEFALSE, TK_TRUTH, TK_UMINUS, TK_UPLUS, TK_VARIABLE,
};

use crate::auth::{
    auth_check, auth_context_pop, auth_context_push, auth_read, auth_read_col, SQLITE_FUNCTION,
};
use crate::expr::analysis_subqueries::{expr_id_to_true_false, expr_is_integer, is_rowid};
use crate::expr::ast_affinity::{
    expr_add_collate_string, expr_alloc, expr_check_height, expr_function_usable, expr_int32,
    expr_list_append, expr_order_by_aggregate_error, expr_vector_size,
};
use crate::expr::matching_aggregates::{
    expr_compare, references_src_list, ExprComparison, SrcListReference,
};
use crate::select::compound::sqlite3_select_wrong_num_terms_error;
use crate::select::output::{column_index, converted_order_by_coll, src_item_column_used};
use crate::select::resolve_aggregate::{
    select_add_type_info, select_check_on_clauses, select_expand, SelectPrepServices,
};
use crate::spine::CompileContext;
use crate::walker::walk_expr_nn;
use crate::window::{window_link, window_unlink, window_update, WindowAst};

const EXCLUDED_TABLE_NUMBER: i32 = 2;
const COLUMN_LIMIT: usize = 2;
const EXPR_DEPTH_LIMIT: usize = 3;
const SEEN: NameFlags = NameFlags::HAS_AGG
    .union(NameFlags::HAS_WIN)
    .union(NameFlags::MIN_MAX_AGG)
    .union(NameFlags::ORDER_AGG);

type Compile<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn sql_error(message: impl Into<std::borrow::Cow<'static, str>>) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn bytes_error(parts: &[&[u8]]) -> DbError {
    let mut bytes = Vec::new();
    let size = parts
        .iter()
        .try_fold(0usize, |len, part| len.checked_add(part.len()));
    let Some(size) = size else {
        return DbError::new(ResultCode::TOOBIG, "diagnostic too large");
    };
    if let Err(error) = bytes.try_reserve_exact(size) {
        return error.into();
    }
    for part in parts {
        bytes.extend_from_slice(part);
    }
    DbError::from_bytes(ResultCode::ERROR, bytes)
}

fn record_error(
    compile: &mut Compile<'_, '_, '_>,
    error: DbError,
    expr: Option<&Expr>,
) -> DbResult<()> {
    emit_error(compile, &error, expr)?;
    Err(error)
}

fn emit_error(
    compile: &mut Compile<'_, '_, '_>,
    error: &DbError,
    expr: Option<&Expr>,
) -> DbResult<()> {
    compile.with_diagnostics(|parse, diagnostics| {
        diagnostics.error_msg(parse, error.clone());
        if let Some(expr) = expr {
            diagnostics.record_error_offset_of_expr(expr);
        }
        Ok(())
    })
}

fn continue_after_diagnostic(error: DbError) -> DbResult<()> {
    if error.code == ResultCode::ERROR {
        Ok(())
    } else {
        Err(error)
    }
}

fn token(expr: &Expr) -> DbResult<&[u8]> {
    match &expr.literal {
        ExprLiteral::Token(bytes) => Ok(bytes),
        _ => Err(internal("missing SQL token during name resolution")),
    }
}

fn left(expr: &Expr) -> DbResult<&Expr> {
    expr.left
        .as_deref()
        .ok_or_else(|| internal("missing left expression operand"))
}

fn right(expr: &Expr) -> DbResult<&Expr> {
    expr.right
        .as_deref()
        .ok_or_else(|| internal("missing right expression operand"))
}

fn rename(compile: &mut Compile<'_, '_, '_>) -> bool {
    compile.tail().mode.in_rename_object()
}

fn incr_agg_depth(walker: &mut Walker<'_, '_, u32>, expr: &mut Expr) -> WalkControl {
    if expr.op == ExprOp::Token(TK_AGG_FUNCTION) {
        expr.op2 = expr.op2.wrapping_add(walker.context as u8);
    }
    WalkControl::Continue
}

fn incr_agg_function_depth(expr: &mut Expr, depth: u32) {
    if depth != 0 {
        let mut parse = Parse::default();
        let mut walker = Walker {
            parse: &mut parse,
            expr_callback: Some(incr_agg_depth),
            select_callback: None,
            select_exit: None,
            depth: 0,
            code: 0,
            flags: 0,
            context: depth,
        };
        walk_expr_nn(&mut walker, expr);
    }
}

fn resolve_set_one_expr_subtype_arg(mut expr: &mut Expr, deep: bool) {
    loop {
        expr.flags.insert(ExprFlags::SUBTYPE_ARG);
        match expr.op {
            ExprOp::Token(TK_SELECT) => {
                if let ExprArguments::Select(select) = &mut expr.arguments {
                    resolve_set_expr_subtype_arg(&mut select.result, deep);
                }
            }
            ExprOp::Token(TK_UPLUS | TK_CAST | TK_COLLATE) => {
                if let Some(left) = expr.left.as_deref_mut() {
                    expr = left;
                    continue;
                }
            }
            ExprOp::Token(TK_CASE) => {
                if let ExprArguments::List(args) = &mut expr.arguments {
                    resolve_set_expr_subtype_arg(args, deep);
                }
            }
            ExprOp::Token(TK_FUNCTION | TK_AGG_FUNCTION) if deep => {
                if let ExprArguments::List(args) = &mut expr.arguments {
                    resolve_set_expr_subtype_arg(args, true);
                }
            }
            _ => {}
        }
        break;
    }
}

fn resolve_set_expr_subtype_arg(list: &mut ExprList, deep: bool) {
    for item in &mut list.0 {
        resolve_set_one_expr_subtype_arg(&mut item.expr, deep);
    }
}

fn resolve_alias(
    compile: &mut Compile<'_, '_, '_>,
    ast: &mut impl WindowAst,
    original: &Expr,
    target: &Expr,
    depth: u32,
) -> DbResult<Expr> {
    let mut copy = ast.duplicate_expr(original)?;
    incr_agg_function_depth(&mut copy, depth);
    if target.op == ExprOp::Token(TK_COLLATE) {
        let limit = compile.connection().limits[EXPR_DEPTH_LIMIT];
        copy = compile.with_diagnostics(|parse, diagnostics| {
            expr_add_collate_string(parse, copy, token(target)?, limit, diagnostics)
        })?;
    }
    if target.flags.contains(ExprFlags::SUBTYPE_ARG) {
        resolve_set_one_expr_subtype_arg(&mut copy, true);
    }
    Ok(copy)
}

pub(crate) fn match_e_name(
    item: &ExprListItem,
    database: Option<&[u8]>,
    table: Option<&[u8]>,
    column: Option<&[u8]>,
    allow_implicit_rowid: bool,
) -> Option<ExprNameMatch> {
    let kind = match item.name_kind {
        ExprNameKind::Table => ExprNameMatch::Column,
        ExprNameKind::Rowid if allow_implicit_rowid => ExprNameMatch::ImplicitRowid,
        _ => return None,
    };
    let mut span = item.name.as_deref()?.splitn(3, |&b| b == b'.');
    let (db, tab, col) = (span.next()?, span.next()?, span.next()?);
    if database.is_none_or(|name| name.eq_ignore_ascii_case(db))
        && table.is_none_or(|name| name.eq_ignore_ascii_case(tab))
        && column.is_none_or(|name| match kind {
            ExprNameMatch::Column => name.eq_ignore_ascii_case(col),
            ExprNameMatch::ImplicitRowid => is_rowid(name),
        })
    {
        Some(kind)
    } else {
        None
    }
}

fn are_double_quoted_strings_enabled(
    load: SchemaLoadState,
    flags: ConnectionFlags,
    context: NameFlags,
) -> bool {
    let dml = flags.contains(ConnectionFlags::DQS_DML);
    load != SchemaLoadState::Idle
        || if context.contains(NameFlags::IS_DDL) {
            flags.contains(ConnectionFlags::DQS_DDL)
                || (dml
                    && flags.contains(ConnectionFlags::WRITE_SCHEMA)
                    && !flags.contains(ConnectionFlags::DEFENSIVE))
        } else {
            dml
        }
}

fn generated_column(table: &Table, column: u16) -> DbResult<bool> {
    let col = table
        .columns
        .get(usize::from(column))
        .ok_or_else(|| internal("column usage index out of range"))?;
    Ok(table.flags.intersects(TableFlags::HAS_GENERATED)
        && col.flags.intersects(ColumnFlags::GENERATED))
}

pub(crate) fn expr_col_used(table: &Table, column: u16) -> DbResult<Bitmask> {
    Ok(if generated_column(table, column)? {
        if table.columns.len() >= BMS as usize {
            Bitmask::MAX
        } else {
            (1 << table.columns.len()) - 1
        }
    } else {
        1 << u32::from(column).min(BMS - 1)
    })
}

fn is_valid_schema_table_name(name: &[u8], table: &Table, qualified: bool) -> bool {
    if table.root != SchemaRoot::Page(1) {
        return false;
    }
    let ordinary = name.eq_ignore_ascii_case(b"sqlite_schema");
    if table.name.as_ref() == b"sqlite_temp_master" {
        name.eq_ignore_ascii_case(b"sqlite_temp_schema")
            || (qualified && (ordinary || name.eq_ignore_ascii_case(b"sqlite_master")))
    } else {
        ordinary
    }
}

fn not_valid_impl(flags: NameFlags, what: &str) -> DbError {
    let context = if flags.contains(NameFlags::IDX_EXPR) {
        "index expressions"
    } else if flags.contains(NameFlags::IS_CHECK) {
        "CHECK constraints"
    } else if flags.contains(NameFlags::GEN_COL) {
        "generated columns"
    } else {
        "partial index WHERE clauses"
    };
    sql_error(format!("{what} prohibited in {context}"))
}

pub(crate) fn resolve_not_valid(
    compile: &mut Compile<'_, '_, '_>,
    flags: NameFlags,
    prohibited: NameFlags,
    what: &str,
    expr: &mut Expr,
    invalidate: bool,
) -> DbResult<()> {
    debug_assert!(NameFlags::SELF_REF.contains(prohibited));
    if !flags.intersects(prohibited) {
        return Ok(());
    }
    if invalidate {
        expr.op = ExprOp::Token(TK_NULL);
    }
    emit_error(compile, &not_valid_impl(flags, what), Some(expr))
}

fn expr_probability(expr: &Expr) -> Option<i32> {
    if expr.op != ExprOp::Token(TK_FLOAT) {
        return None;
    }
    let (value, status) = atof(token(expr).ok()?);
    (status > 0 && (0.0..=1.0).contains(&value)).then_some((value * 134_217_728.0) as i32)
}

/// State owned by the caller of the binder, rather than by the catalog:
/// statement-local tables and AST identities, and the active DML target.
pub(crate) trait ResolverServices: SelectPrepServices + WindowAst {
    fn remember_window_function(&mut self, _id: FunctionId, _function: &FuncDef) -> DbResult<()> {
        Ok(())
    }
    fn result_columns(&self, select: SelectId) -> DbResult<&ExprList>;
    /// Duplicate through the statement's AST owner, including CTE and window identities.
    fn copy_external_alias(&mut self, select: SelectId, column: usize) -> DbResult<Expr>;
    /// Lend the owner's definitions while allowing its AST copier to run.
    fn with_window_definitions<T>(
        &mut self,
        select: SelectId,
        update: impl FnOnce(&mut Self, &[Window]) -> DbResult<T>,
    ) -> DbResult<T>;
    /// Link against the current head of the owning SELECT, including frame compatibility.
    fn link_external_window(&mut self, select: SelectId, window: &Window) -> DbResult<()>;
    /// Transfer the rename provenance to the bound column, not to a source alias.
    fn remap_column_tokens(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        original: &Expr,
        bound: &mut Expr,
        table_uses_alias: bool,
    ) -> DbResult<()>;
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Scope {
    External(NameContextId),
    Local(usize),
}

#[derive(Clone, Copy)]
enum Subqueries {
    Resolve,
    Skip,
}

#[derive(Default)]
struct LocalScope {
    parent: Option<Scope>,
    flags: NameFlags,
    references: u32,
    nested: u32,
    source: SrcList,
    self_reference: bool,
    aliases: Option<ExprList>,
    window_defs: Vec<Window>,
    pending_windows: Select,
}

#[derive(Clone, Copy)]
struct ColumnMatch {
    source: usize,
    table: TableId,
    schema: Option<SchemaId>,
    cursor: i32,
    column: i16,
    nullable: bool,
    alias: bool,
}

impl ColumnMatch {
    fn expr(self, origin: ExprOrigin, flags: ExprFlags) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, origin);
        expr.flags = flags.union(ExprFlags::LEAF);
        expr.table_or_register = self.cursor;
        expr.column_or_variable = self.column;
        expr.aggregate_index = -1;
        expr.detail = ExprDetail::Table(Some(self.table));
        if self.nullable {
            expr.flags.insert(ExprFlags::CAN_BE_NULL);
        }
        expr
    }
}

fn cursor(source: &SrcItem, self_reference: bool) -> DbResult<i32> {
    if self_reference {
        Ok(-1)
    } else {
        source
            .cursor
            .and_then(|id| i32::try_from(id.0).ok())
            .ok_or_else(|| internal("source cursor missing during name resolution"))
    }
}

fn column_match(
    source: &SrcItem,
    source_index: usize,
    table: &Table,
    db: Option<DbId>,
    column: i16,
    self_reference: bool,
) -> DbResult<ColumnMatch> {
    Ok(ColumnMatch {
        source: source_index,
        table: source
            .table
            .ok_or_else(|| internal("unbound source table"))?,
        schema: db.map(|_| table.schema),
        cursor: cursor(source, self_reference)?,
        column,
        nullable: source
            .join
            .intersects(JoinType::LEFT.union(JoinType::LEFT_OF_RIGHT_JOIN)),
        alias: source.alias.is_some(),
    })
}

pub(crate) fn create_column_expr(
    compile: &mut Compile<'_, '_, '_>,
    services: &impl ResolverServices,
    sources: &mut SrcList,
    source: usize,
    column: i32,
) -> DbResult<Expr> {
    let item = sources
        .0
        .get_mut(source)
        .ok_or_else(|| internal("source index out of range"))?;
    let (table, db) = services.source_table(compile, item)?;
    let (column, used, generated) = if column == i32::from(XN_ROWID) {
        if !table.has_rowid() {
            return Err(internal("rowid requested from a WITHOUT ROWID table"));
        }
        (XN_ROWID, 0, false)
    } else {
        let column = u16::try_from(column).map_err(|_| internal("invalid source column"))?;
        if table.integer_primary_key_column == Some(column) {
            (XN_ROWID, 0, false)
        } else {
            (
                signed_column(column)?,
                expr_col_used(table, column)?,
                generated_column(table, column)?,
            )
        }
    };
    let binding = column_match(item, source, table, db, column, false)?;
    let mut expr = expr_alloc(ExprOp::Column, None, false)?;
    expr.table_or_register = binding.cursor;
    expr.column_or_variable = column;
    expr.detail = ExprDetail::Table(Some(binding.table));
    if generated {
        item.col_used = used;
    } else {
        item.col_used |= used;
    }
    Ok(expr)
}

fn signed_column(column: u16) -> DbResult<i16> {
    i16::try_from(column).map_err(|_| internal("column index out of range"))
}

struct Name<'a> {
    db: Option<&'a [u8]>,
    table: Option<&'a [u8]>,
    column: &'a [u8],
    quoted: bool,
}

pub(crate) fn column_reference_parts(expr: &Expr) -> DbResult<(Option<&Expr>, Option<&Expr>, &Expr)> {
    if expr.op != ExprOp::Token(TK_DOT) {
        return Ok((None, None, expr));
    }
    let (lhs, rhs) = (left(expr)?, right(expr)?);
    if rhs.op == ExprOp::Token(TK_DOT) {
        Ok((Some(lhs), Some(left(rhs)?), right(rhs)?))
    } else {
        Ok((None, Some(lhs), rhs))
    }
}

impl<'a> Name<'a> {
    fn from_expr(expr: &'a Expr) -> DbResult<Self> {
        let (db, table, column) = column_reference_parts(expr)?;
        Ok(Self {
            db: db.map(token).transpose()?,
            table: table.map(token).transpose()?,
            column: token(column)?,
            quoted: column.flags.contains(ExprFlags::DBL_QUOTED),
        })
    }

    fn error(&self, ambiguous: bool) -> DbError {
        let prefix: &[u8] = if ambiguous {
            b"ambiguous column name: "
        } else {
            b"no such column: "
        };
        match (self.db, self.table) {
            (Some(db), Some(table)) => bytes_error(&[prefix, db, b".", table, b".", self.column]),
            (_, Some(table)) => bytes_error(&[prefix, table, b".", self.column]),
            _ if self.quoted && !ambiguous => bytes_error(&[
                prefix,
                b"\"",
                self.column,
                b"\" - should this be a string literal in single-quotes?",
            ]),
            _ => bytes_error(&[prefix, self.column]),
        }
    }
}

#[derive(Default)]
struct Matches {
    count: usize,
    last: Option<ColumnMatch>,
    rowids: usize,
    rowid: Option<ColumnMatch>,
    full: Vec<ColumnMatch>,
}

fn extend_fj_match(matches: &mut Matches, binding: ColumnMatch) -> DbResult<()> {
    matches.full.try_reserve(1)?;
    matches.full.push(binding);
    Ok(())
}

impl Matches {
    fn add_column(
        &mut self,
        join: JoinType,
        uses_column: bool,
        column: ColumnMatch,
    ) -> DbResult<bool> {
        if let Some(previous) = self.last {
            if previous.source == column.source || !uses_column {
                self.full.clear();
            } else if !join.contains(JoinType::RIGHT) {
                return Ok(false);
            } else if !join.contains(JoinType::LEFT) {
                self.count = 0;
                self.full.clear();
            } else {
                extend_fj_match(self, previous)?;
            }
        }
        self.count += 1;
        self.last = Some(column);
        Ok(true)
    }

    fn add_rowid(&mut self, column: ColumnMatch) {
        if self.count == 0 {
            self.rowids += 1;
            self.rowid = Some(column);
        }
    }
}

pub(crate) struct Resolver<'a, 'scope, S> {
    services: &'a mut S,
    external: &'a mut ResolverScopes<'scope>,
    local: Vec<LocalScope>,
    probing: bool,
}

impl<'a, 'scope, S: ResolverServices> Resolver<'a, 'scope, S> {
    pub(crate) fn new(services: &'a mut S, scopes: &'a mut ResolverScopes<'scope>) -> Self {
        Self {
            services,
            external: scopes,
            local: Vec::new(),
            probing: false,
        }
    }

    fn push(&mut self, frame: LocalScope) -> DbResult<Scope> {
        self.local.try_reserve(1)?;
        let index = self.local.len();
        self.local.push(frame);
        Ok(Scope::Local(index))
    }

    fn parent(&self, scope: Scope) -> Option<Scope> {
        match scope {
            Scope::Local(id) => self.local[id].parent,
            Scope::External(id) => self.external.context(id).parent().map(Scope::External),
        }
    }

    fn flags(&mut self, scope: Scope) -> &mut NameFlags {
        match scope {
            Scope::Local(id) => &mut self.local[id].flags,
            Scope::External(id) => &mut self.external.context_mut(id).flags,
        }
    }

    fn references(&mut self, scope: Scope) -> &mut u32 {
        match scope {
            Scope::Local(id) => &mut self.local[id].references,
            Scope::External(id) => &mut self.external.context_mut(id).references,
        }
    }

    fn nested(&mut self, scope: Scope) -> &mut u32 {
        match scope {
            Scope::Local(id) => &mut self.local[id].nested,
            Scope::External(id) => &mut self.external.context_mut(id).nested_selects,
        }
    }

    fn sources(&self, scope: Scope) -> Option<&SrcList> {
        match scope {
            Scope::Local(id) => Some(&self.local[id].source),
            Scope::External(id) => self
                .external
                .context(id)
                .source()
                .map(|id| self.external.sources(id)),
        }
    }

    fn sources_mut(&mut self, scope: Scope) -> Option<&mut SrcList> {
        match scope {
            Scope::Local(id) => Some(&mut self.local[id].source),
            Scope::External(id) => self
                .external
                .context(id)
                .source()
                .map(|id| self.external.sources_mut(id)),
        }
    }

    fn reference(&mut self, start: Scope, matched: Scope) {
        let mut scope = start;
        loop {
            let refs = self.references(scope);
            *refs = refs.saturating_add(1);
            if scope == matched {
                break;
            }
            scope = self
                .parent(scope)
                .expect("matched scope is on the lookup chain");
        }
    }

    fn error(
        &self,
        compile: &mut Compile<'_, '_, '_>,
        error: DbError,
        expr: Option<&Expr>,
    ) -> DbResult<()> {
        if self.probing {
            Err(error)
        } else {
            record_error(compile, error, expr)
        }
    }

    fn note_error(
        &self,
        compile: &mut Compile<'_, '_, '_>,
        error: DbError,
        expr: Option<&Expr>,
    ) -> DbResult<()> {
        if self.probing {
            return Err(error);
        }
        emit_error(compile, &error, expr)?;
        continue_after_diagnostic(error)
    }

    fn scan_scope(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        name: &Name<'_>,
        db: Option<DbId>,
    ) -> DbResult<Matches> {
        let mut matches = Matches::default();
        let renaming = rename(compile);
        let self_ref = matches!(scope, Scope::Local(id) if self.local[id].self_reference);
        let services = &*self.services;
        let sources = match scope {
            Scope::Local(id) => &mut self.local[id].source,
            Scope::External(id) => {
                let Some(source) = self.external.context(id).source() else {
                    return Ok(matches);
                };
                self.external.sources_mut(source)
            }
        };
        for (index, source) in sources.0.iter_mut().enumerate() {
            let (table, table_db) = services.source_table(compile, source)?;
            let join = source.join;
            let uses_column = matches!(&source.on_or_using, OnOrUsing::Using(list)
                if crate::build::indexes::id_list_index(list, name.column).is_some());
            let mut found_nested_column = false;
            if source.is_nested_from() {
                let mut binding = column_match(source, index, table, table_db, 0, self_ref)?;
                if let SourceBinding::Subquery(subquery) = &mut source.binding {
                    for (i, item) in subquery.select.result.0.iter_mut().enumerate() {
                        let Some(kind) =
                            match_e_name(item, name.db, name.table, Some(name.column), true)
                        else {
                            continue;
                        };
                        binding.column = i16::try_from(i)
                            .map_err(|_| internal("nested FROM column out of range"))?;
                        if kind == ExprNameMatch::Column {
                            if !matches.add_column(join, uses_column, binding)? {
                                continue;
                            }
                            found_nested_column = true;
                        } else if matches.count == 0 {
                            matches.add_rowid(binding);
                        } else {
                            continue;
                        }
                        item.used = true;
                        if item.using_term {
                            break;
                        }
                    }
                    if found_nested_column || name.table.is_none() {
                        continue;
                    }
                }
            }
            if let Some(qualifier) = name.table {
                if name.db.is_some() && (db != table_db || db.is_none() && name.db != Some(b"*")) {
                    continue;
                }
                if let Some(alias) = &source.alias {
                    if !qualifier.eq_ignore_ascii_case(alias) {
                        continue;
                    }
                } else if !qualifier.eq_ignore_ascii_case(&table.name)
                    && !is_valid_schema_table_name(qualifier, table, name.db.is_some())
                {
                    continue;
                }
            }
            if let Some(column) = column_index(table, name.column) {
                let field = if !renaming && Some(column) == table.integer_primary_key_column {
                    XN_ROWID
                } else {
                    signed_column(column)?
                };
                let binding = column_match(source, index, table, table_db, field, self_ref)?;
                if matches.add_column(join, uses_column, binding)? {
                    src_item_column_used(source, column)?;
                }
            } else if matches.count == 0 && table.visible_rowid() {
                matches.add_rowid(column_match(
                    source, index, table, table_db, XN_ROWID, self_ref,
                )?);
            }
        }
        Ok(matches)
    }

    fn bind_column(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        original: &Expr,
        binding: ColumnMatch,
        implicit_rowid: bool,
    ) -> DbResult<Expr> {
        let mut expr = binding.expr(original.origin, original.flags);
        if implicit_rowid {
            expr.affinity = Affinity::Integer;
        }
        if rename(compile) {
            self.services
                .remap_column_tokens(compile, original, &mut expr, binding.alias)?;
        }
        if let Some(sources) = self.sources(scope) {
            let source = &sources.0[binding.source];
            let used = if let Ok(column) = u16::try_from(binding.column) {
                let (table, _) = self.services.source_table(compile, source)?;
                Some(expr_col_used(table, column)?)
            } else {
                None
            };
            let source = &mut self.sources_mut(scope).expect("same scope").0[binding.source];
            if let Some(mask) = used {
                source.col_used |= mask;
            } else {
                source.rowid_used = true;
            }
            let sources = self.sources(scope).expect("bound source");
            if binding.cursor < 0 {
                self.authorize_source_read(
                    compile,
                    &sources.0[binding.source],
                    binding.schema,
                    &mut expr,
                )?;
            } else {
                auth_read(compile, &mut expr, binding.schema, sources, None)?;
            }
        }
        Ok(expr)
    }

    fn authorize_source_read(
        &self,
        compile: &mut Compile<'_, '_, '_>,
        source: &SrcItem,
        lookup_schema: Option<SchemaId>,
        expr: &mut Expr,
    ) -> DbResult<()> {
        let Some(schema) = lookup_schema else {
            return Ok(());
        };
        if !compile.has_authorizer()
            || compile.connection().schema_load.busy != SchemaLoadState::Idle
            || rename(compile)
        {
            return Ok(());
        }
        // The source supplies the table and column; lookup supplies the callback database.
        let db = compile
            .connection()
            .databases
            .iter()
            .position(|db| db.schema == schema)
            .and_then(|index| u8::try_from(index).ok())
            .and_then(DbId::new)
            .ok_or_else(|| {
                DbError::new(ResultCode::SCHEMA, "authorization database is not attached")
            })?;
        let (table, _) = self.services.source_table(compile, source)?;
        let column = u16::try_from(expr.column_or_variable)
            .ok()
            .or(table.integer_primary_key_column);
        let name = match column {
            Some(column) => table
                .columns
                .get(usize::from(column))
                .ok_or_else(|| internal("authorization column out of range"))?
                .name
                .as_ref(),
            None => b"ROWID",
        };
        let name = copy_bytes(name)?;
        let table = copy_bytes(&table.name)?;
        if auth_read_col(compile, &table, &name, db)? == AuthorizerDecision::Ignore {
            expr.op = ExprOp::Token(TK_NULL);
        }
        Ok(())
    }

    fn authorize_alias_read(
        &self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        lookup_schema: Option<SchemaId>,
        expr: &mut Expr,
    ) -> DbResult<()> {
        match expr.op {
            ExprOp::Column => {
                let source = self.sources(scope).and_then(|sources| {
                    let cursor = u32::try_from(expr.table_or_register).ok()?;
                    sources.0.iter().find(|source| {
                        source.cursor.is_some_and(|id| id.0 == cursor) && source.table.is_some()
                    })
                });
                if let Some(source) = source {
                    self.authorize_source_read(compile, source, lookup_schema, expr)?;
                }
            }
            ExprOp::Token(TK_TRIGGER) => {
                if let Some(table) = compile.trigger_table() {
                    let source = SrcItem {
                        table: Some(table),
                        ..SrcItem::default()
                    };
                    self.authorize_source_read(compile, &source, lookup_schema, expr)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn try_alias(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        start: Scope,
        original: &Expr,
        depth: u32,
    ) -> DbResult<Option<Expr>> {
        let flags = *self.flags(scope);
        if !flags.contains(NameFlags::U_ELIST) {
            return Ok(None);
        }
        let results = match scope {
            Scope::Local(id) => self.local[id].aliases.as_ref(),
            Scope::External(id) => match self.external.context(id).context_use {
                NameContextUse::ResultColumns(select) => {
                    Some(self.services.result_columns(select)?)
                }
                _ => None,
            },
        };
        let Some((column, item)) =
            results.and_then(|list| resolve_as_name(list, original).map(|i| (i, &list.0[i])))
        else {
            return Ok(None);
        };
        let name = token(original)?;
        let error =
            if !flags.contains(NameFlags::ALLOW_AGG) && item.expr.flags.contains(ExprFlags::AGG) {
                Some(bytes_error(&[b"misuse of aliased aggregate ", name]))
            } else if item.expr.flags.contains(ExprFlags::WIN)
                && (start != scope || !flags.contains(NameFlags::ALLOW_WIN))
            {
                Some(bytes_error(&[b"misuse of aliased window function ", name]))
            } else if expr_vector_size(&item.expr)? != 1 {
                Some(sql_error("row value misused"))
            } else {
                None
            };
        if let Some(error) = error {
            self.error(compile, error, None)?;
        }
        // External result lists belong to the same service as the AST copier.
        let copy = match scope {
            Scope::External(id) => {
                let NameContextUse::ResultColumns(select) = self.external.context(id).context_use
                else {
                    return Err(internal("missing external result-list identity"));
                };
                self.services.copy_external_alias(select, column)?
            }
            Scope::Local(id) => {
                let results = self.local[id].aliases.as_ref().expect("local result set");
                resolve_alias(
                    compile,
                    self.services,
                    &results.0[column].expr,
                    original,
                    depth,
                )?
            }
        };
        let mut copy = copy;
        if matches!(scope, Scope::External(_)) {
            incr_agg_function_depth(&mut copy, depth);
            if original.flags.contains(ExprFlags::SUBTYPE_ARG) {
                resolve_set_one_expr_subtype_arg(&mut copy, true);
            }
        }
        if rename(compile) {
            compile.with_parse(|parse| {
                self.services.rename_expr_unmap(parse, original);
                Ok(())
            })?;
        }
        Ok(Some(copy))
    }

    fn pseudo_column(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        original: &Expr,
        name: &Name<'_>,
        lookup_schema: &mut Option<SchemaId>,
    ) -> DbResult<Option<Expr>> {
        if name.db.is_some() {
            return Ok(None);
        }
        let use_kind = match scope {
            Scope::External(id) => self.external.context(id).context_use,
            Scope::Local(_) => NameContextUse::None,
        };
        let (op, returning) =
            compile.with_parse(|parse| Ok((parse.trigger_op, parse.coding_returning)))?;
        let renaming = rename(compile);
        let mut target = None;
        if let (Some(op), Some(table)) = (op, compile.trigger_table()) {
            if returning {
                if let NameContextUse::BaseRegister(base) = use_kind {
                    let source = SrcItem {
                        table: Some(table),
                        ..SrcItem::default()
                    };
                    let (descriptor, _) = self.services.source_table(compile, &source)?;
                    if name.table.is_none_or(|name| {
                        name.eq_ignore_ascii_case(&descriptor.name)
                            || is_valid_schema_table_name(name, descriptor, false)
                    }) {
                        target = Some((table, i32::from(op != TriggerOp::Delete), Some(base)));
                    }
                }
            } else if let Some(qualifier) = name.table {
                if op != TriggerOp::Delete && qualifier.eq_ignore_ascii_case(b"new") {
                    target = Some((table, 1, None));
                } else if op != TriggerOp::Insert && qualifier.eq_ignore_ascii_case(b"old") {
                    target = Some((table, 0, None));
                }
            }
        }
        if name
            .table
            .is_some_and(|name| name.eq_ignore_ascii_case(b"excluded"))
        {
            if let NameContextUse::Upsert(id) = use_kind {
                let (table, base) = compile.upsert_target(id)?;
                if base.is_none() && !renaming {
                    return Err(internal("missing excluded row registers"));
                }
                target = Some((table, EXCLUDED_TABLE_NUMBER, base));
            }
        }
        let Some((table, row, base)) = target else {
            return Ok(None);
        };
        let source = SrcItem {
            table: Some(table),
            ..SrcItem::default()
        };
        let (descriptor, db) = self.services.source_table(compile, &source)?;
        *lookup_schema = db.map(|_| descriptor.schema);
        let column = match column_index(descriptor, name.column) {
            Some(column) if !renaming && Some(column) == descriptor.integer_primary_key_column => {
                XN_ROWID
            }
            Some(column) => signed_column(column)?,
            None if is_rowid(name.column) && descriptor.visible_rowid() => XN_ROWID,
            None => return Ok(None),
        };
        let mut expr = Expr::new(ExprOp::Column, original.origin);
        expr.flags = original.flags.union(ExprFlags::LEAF);
        expr.aggregate_index = -1;
        expr.table_or_register = row;
        expr.column_or_variable = column;
        expr.detail = ExprDetail::Table(Some(table));
        let excluded = row == EXCLUDED_TABLE_NUMBER;
        if excluded && renaming {
            self.services
                .remap_column_tokens(compile, original, &mut expr, true)?;
        } else if let Some(base) = base {
            let offset = storage_column(descriptor, column)?;
            let offset = if excluded {
                offset
            } else {
                let width = i64::try_from(descriptor.columns.len())
                    .map_err(|_| internal("trigger table too wide"))?;
                (width + 1) * i64::from(row) + offset + 1
            };
            expr.table_or_register = i32::try_from(i64::from(base.0) + offset)
                .map_err(|_| internal("trigger register out of range"))?;
            expr.op = ExprOp::Register;
            expr.op2 = TK_COLUMN;
            if renaming {
                self.services
                    .remap_column_tokens(compile, original, &mut expr, true)?;
            }
        } else {
            expr.op = ExprOp::Token(TK_TRIGGER);
            if column == XN_ROWID {
                expr.affinity = Affinity::Integer;
            } else {
                expr.affinity = original.affinity;
                compile.with_parse(|parse| {
                    let mask = if column >= 32 { u32::MAX } else { 1 << column };
                    if row == 0 {
                        parse.old_column_mask |= mask;
                    } else {
                        parse.new_column_mask |= mask;
                    }
                    Ok(())
                })?;
            }
            if renaming {
                self.services
                    .remap_column_tokens(compile, original, &mut expr, true)?;
            }
            let empty = SrcList::default();
            auth_read(
                compile,
                &mut expr,
                *lookup_schema,
                self.sources(scope).unwrap_or(&empty),
                Some(table),
            )?;
        }
        Ok(Some(expr))
    }

    fn lookup_name(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        start: Scope,
        original: &mut Expr,
        resolved: &mut Expr,
    ) -> DbResult<()> {
        let flags = *self.flags(start);
        let mut name = Name::from_expr(original)?;
        if flags.intersects(NameFlags::PART_IDX.union(NameFlags::IS_CHECK)) {
            name.db = None;
        }
        let (db, main_name) = {
            let conn = compile.connection();
            let db = name.db.and_then(|name| {
                conn.databases
                    .iter()
                    .position(|db| db.schema_name.eq_ignore_ascii_case(name))
                    .and_then(|index| u8::try_from(index).ok())
                    .and_then(DbId::new)
            });
            if db.is_none()
                && name
                    .db
                    .is_some_and(|name| name.eq_ignore_ascii_case(b"main"))
            {
                if let Some(main) = conn.databases.first() {
                    (Some(DbId::MAIN), Some(copy_bytes(&main.schema_name)?))
                } else {
                    (db, None)
                }
            } else {
                (db, None)
            }
        };
        if let Some(main) = main_name.as_deref() {
            name.db = Some(main);
        }

        let mut scope = Some(start);
        let mut depth = 0;
        let mut ambiguous = false;
        let mut lookup_schema = None;
        while let Some(current) = scope {
            let matches = self.scan_scope(compile, current, &name, db)?;
            if let Some(candidate) = matches.last.or(matches.rowid) {
                lookup_schema = candidate.schema;
            }
            if let Some(binding) = matches.last {
                if matches.count == 1 {
                    *resolved = self.bind_column(compile, current, original, binding, false)?;
                } else if matches.full.len() == matches.count - 1 {
                    let mut args = ExprList::default();
                    let sources = self.sources(current).expect("FULL JOIN has sources");
                    for mut column in matches.full.into_iter().chain([binding]) {
                        column.nullable = true;
                        let mut expr = column.expr(original.origin, ExprFlags::default());
                        self.authorize_source_read(
                            compile,
                            &sources.0[column.source],
                            lookup_schema,
                            &mut expr,
                        )?;
                        expr_list_append(&mut args, expr)?;
                    }
                    *resolved = expr_alloc(
                        ExprOp::Token(TK_FUNCTION),
                        Some(core::sqliteint::Token {
                            bytes: b"coalesce",
                            offset: 0,
                        }),
                        false,
                    )?;
                    resolved.flags = original.flags;
                    resolved.flags.remove(ExprFlags::LEAF);
                    resolved.origin = original.origin;
                    resolved.affinity = Affinity::Defer;
                    resolved.arguments = ExprArguments::List(args);
                } else {
                    ambiguous = true;
                    break;
                }
                self.reference(start, current);
                return Ok(());
            }
            if let Some(expr) =
                self.pseudo_column(compile, current, original, &name, &mut lookup_schema)?
            {
                *resolved = expr;
                self.reference(start, current);
                return Ok(());
            }
            let explicit_columns_only = self
                .flags(current)
                .intersects(NameFlags::IDX_EXPR.union(NameFlags::GEN_COL));
            if !explicit_columns_only && is_rowid(name.column) {
                if matches.rowids > 1 {
                    ambiguous = true;
                    break;
                }
                if let Some(binding) = matches.rowid {
                    *resolved = self.bind_column(compile, current, original, binding, true)?;
                    self.reference(start, current);
                    return Ok(());
                }
            }
            if name.table.is_none() {
                if let Some(mut alias) = self.try_alias(compile, current, start, original, depth)? {
                    self.authorize_alias_read(compile, current, lookup_schema, &mut alias)?;
                    *resolved = alias;
                    self.reference(start, current);
                    return Ok(());
                }
            }
            scope = self.parent(current);
            depth += 1;
        }

        if !ambiguous && name.table.is_none() {
            let conn = compile.connection();
            if name.quoted
                && are_double_quoted_strings_enabled(conn.schema_load.busy, conn.flags, flags)
            {
                sqlite3_log(
                    ResultCode::WARNING,
                    b"double-quoted string literal: \"%w\"",
                    &[PrintfArg::Text(Some(name.column))],
                    &mut PrintfContext::default(),
                )?;
                original.op = ExprOp::Token(TK_STRING);
                *resolved =
                    mem::replace(original, Expr::new(ExprOp::Token(TK_NULL), original.origin));
                return Ok(());
            }
            if !original
                .flags
                .intersects(ExprFlags::QUOTED.union(ExprFlags::INT_VALUE))
                && (name.column.eq_ignore_ascii_case(b"true")
                    || name.column.eq_ignore_ascii_case(b"false"))
            {
                let found = expr_id_to_true_false(original);
                debug_assert!(found);
                *resolved =
                    mem::replace(original, Expr::new(ExprOp::Token(TK_NULL), original.origin));
                return Ok(());
            }
        }
        compile.with_parse(|parse| {
            parse.check_schema = true;
            Ok(())
        })?;
        if let Scope::External(id) = start {
            let context = self.external.context_mut(id);
            context.errors = context.errors.saturating_add(1);
        }
        resolved.op = ExprOp::Token(TK_NULL);
        resolved.left = None;
        resolved.right = None;
        resolved.flags.insert(ExprFlags::LEAF);
        self.error(compile, name.error(ambiguous), Some(original))
    }

    fn can_be_null(
        &self,
        compile: &mut Compile<'_, '_, '_>,
        start: Scope,
        mut expr: &Expr,
    ) -> DbResult<bool> {
        while matches!(expr.op, ExprOp::Token(TK_UPLUS | TK_UMINUS)) {
            expr = left(expr)?;
        }
        let op = if expr.op == ExprOp::Register {
            ExprOp::Token(expr.op2)
        } else {
            expr.op
        };
        match op {
            ExprOp::Token(TK_INTEGER | TK_STRING | TK_FLOAT | TK_BLOB) => Ok(false),
            ExprOp::Column | ExprOp::Token(TK_COLUMN)
                if !expr.flags.contains(ExprFlags::CAN_BE_NULL) =>
            {
                let ExprDetail::Table(Some(id)) = expr.detail else {
                    return Ok(true);
                };
                let mut scope = Some(start);
                while let Some(current) = scope {
                    if let Some(source) = self.sources(current).and_then(|sources| {
                        sources.0.iter().find(|source| {
                            source.table == Some(id)
                                && (source.cursor.map(|id| i64::from(id.0)).unwrap_or(-1)
                                    == i64::from(expr.table_or_register))
                        })
                    }) {
                        let (table, _) = self.services.source_table(compile, source)?;
                        return Ok(if expr.column_or_variable == XN_ROWID {
                            !table.has_rowid()
                                || (core::sqliteint::VIEW_CAN_HAVE_ROWID && table.is_view())
                        } else {
                            table
                                .columns
                                .get(expr.column_or_variable as usize)
                                .is_none_or(|column| column.not_null == ConflictAction::None)
                        });
                    }
                    scope = self.parent(current);
                }
                Ok(true)
            }
            _ => Ok(true),
        }
    }

    fn resolve_null_test(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        start: Scope,
        expr: &mut Expr,
        subqueries: Subqueries,
    ) -> DbResult<()> {
        let mut saved = [None; 8];
        let mut scope = Some(start);
        for slot in &mut saved {
            let Some(current) = scope else { break };
            *slot = Some((current, *self.references(current)));
            scope = self.parent(current);
        }
        let operand = expr
            .left
            .as_deref_mut()
            .ok_or_else(|| internal("missing null test operand"))?;
        let errors = compile.parse_error_count()?;
        if self.walk_expr(compile, start, operand, subqueries)? == WalkControl::Abort
            || compile.parse_error_count()? != errors
        {
            return Ok(());
        }
        if rename(compile) || self.can_be_null(compile, start, operand)? {
            return Ok(());
        }
        let mut scope = Some(start);
        while let Some(current) = scope {
            if !self.flags(current).contains(NameFlags::WHERE) {
                return Ok(());
            }
            scope = self.parent(current);
        }
        expr.literal = ExprLiteral::Integer(u32::from(expr.op == ExprOp::Token(TK_NOTNULL)));
        expr.op = ExprOp::Token(TK_INTEGER);
        expr.flags.insert(ExprFlags::INT_VALUE);
        expr.left = None;
        for (scope, refs) in saved.into_iter().flatten() {
            *self.references(scope) = refs;
        }
        Ok(())
    }

    fn resolve_function(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        expr: &mut Expr,
        subqueries: Subqueries,
    ) -> DbResult<()> {
        let flags = *self.flags(scope);
        if flags.contains(NameFlags::FROM_DDL) {
            expr.flags.insert(ExprFlags::FROM_DDL);
        }
        let renaming = rename(compile);
        let is_window = expr.is_window_function();
        let arity = match &expr.arguments {
            ExprArguments::List(args) => i16::try_from(args.0.len())
                .map_err(|_| sql_error("too many arguments on function"))?,
            ExprArguments::None => 0,
            ExprArguments::Select(_) => {
                return Err(internal("function arguments contain a SELECT"))
            }
        };
        let name = token(expr)?;
        let connection = compile.connection();
        let encoding = connection.encoding;
        let load = connection.schema_load.busy;
        let internal_enabled =
            compile.is_nested() || connection.db_flags.contains(DbFlags::INTERNAL_FUNC);
        let connection_flags = connection.flags;
        // Snapshot overload metadata across authorization and argument resolution.
        let mut window_id = None;
        let mut retained_window = None;
        let function = compile
            .find_function(name, arity, encoding)
            .callable()
            .map(|def| {
                if is_window
                    && !renaming
                    && flags.contains(NameFlags::ALLOW_AGG.union(NameFlags::ALLOW_WIN))
                    && matches!(
                        def.implementation,
                        FunctionImplementation::Aggregate {
                            window: Some(_),
                            ..
                        }
                    )
                {
                    retained_window = compile.retain_function(def);
                    if retained_window.is_none() {
                        window_id = Some(compile.function_id(def));
                    }
                }
                FuncDef {
                    name: Arc::clone(&def.name),
                    arity: def.arity,
                    encoding: def.encoding,
                    flags: def.flags,
                    implementation: def.implementation.clone(),
                    destructor: def.destructor.clone(),
                }
            });
        let alternate = if function.is_none() {
            compile.find_function(name, -2, encoding).callable()
        } else {
            None
        };
        let wrong_arity = alternate.is_some();
        let mut unresolved =
            (function.is_none() && !wrong_arity).then_some(UnresolvedFunction::Unknown);
        let mut aggregate = false;
        let mut supports_window = alternate.is_some_and(|def| {
            matches!(
                &def.implementation,
                FunctionImplementation::Aggregate {
                    window: Some(_),
                    ..
                }
            )
        });
        if let Some(function) = &function {
            if let FunctionImplementation::Aggregate { window, .. } = &function.implementation {
                aggregate = true;
                supports_window = window.is_some();
            }
            if function.flags & SQLITE_FUNC_UNLIKELY != 0 {
                expr.flags.insert(ExprFlags::UNLIKELY);
                expr.table_or_register = if arity == 2 {
                    let ExprArguments::List(args) = &expr.arguments else {
                        return Err(internal("missing likelihood arguments"));
                    };
                    if let Some(probability) = expr_probability(&args.0[1].expr) {
                        probability
                    } else {
                        self.note_error(
                            compile,
                            bytes_error(&[
                                b"second argument to ",
                                token(expr)?,
                                b"() must be a constant between 0.0 and 1.0",
                            ]),
                            Some(expr),
                        )?;
                        -1
                    }
                } else if function.name.first() == Some(&b'u') {
                    8_388_608
                } else {
                    125_829_120
                };
            }
            match auth_check(compile, SQLITE_FUNCTION, None, Some(&function.name), None)? {
                AuthorizerDecision::Allow => {}
                decision => {
                    if decision == AuthorizerDecision::Deny {
                        self.note_error(
                            compile,
                            bytes_error(&[b"not authorized to use function: ", token(expr)?]),
                            Some(expr),
                        )?;
                        if let Scope::External(id) = scope {
                            let context = self.external.context_mut(id);
                            context.errors = context.errors.saturating_add(1);
                        }
                    }
                    expr.op = ExprOp::Token(TK_NULL);
                    return Ok(());
                }
            }
            if function.flags & SQLITE_SUBTYPE != 0 || expr.flags.contains(ExprFlags::SUBTYPE_ARG) {
                if let ExprArguments::List(args) = &mut expr.arguments {
                    resolve_set_expr_subtype_arg(args, false);
                }
            }
            if function.flags & (SQLITE_FUNC_CONSTANT | SQLITE_FUNC_SLOCHNG) != 0 {
                expr.flags.insert(ExprFlags::CONST_FUNC);
            }
            if function.flags & SQLITE_FUNC_CONSTANT == 0 {
                self.not_valid(
                    compile,
                    flags,
                    NameFlags::IDX_EXPR
                        .union(NameFlags::PART_IDX)
                        .union(NameFlags::GEN_COL),
                    "non-deterministic functions",
                    expr,
                    false,
                )?;
            } else {
                expr.op2 = (flags.0 & NameFlags::SELF_REF.0) as u8;
            }
            if function.flags & SQLITE_FUNC_INTERNAL != 0 && !internal_enabled {
                unresolved = Some(UnresolvedFunction::InternalOnly);
            } else if !renaming {
                if self.probing {
                    let prohibited = function.flags & SQLITE_FUNC_DIRECT != 0
                        || (function.flags & SQLITE_FUNC_UNSAFE != 0
                            && !connection_flags.contains(ConnectionFlags::TRUSTED_SCHEMA));
                    if prohibited
                        && (expr.flags.contains(ExprFlags::FROM_DDL)
                            || compile.with_parse(|parse| {
                                Ok(u32::from(parse.prep_flags) & PrepareFlags::FROM_DDL.0 != 0)
                            })?)
                    {
                        return Err(bytes_error(&[b"unsafe use of ", token(expr)?, b"()"]));
                    }
                } else {
                    if let Err(error) = compile.with_diagnostics(|parse, diagnostics| {
                        expr_function_usable(parse, expr, function, connection_flags, diagnostics)
                    }) {
                        continue_after_diagnostic(error)?;
                    }
                }
            }
        }

        if !renaming {
            let name = token(expr)?;
            let only_window = function
                .as_ref()
                .is_some_and(|f| f.flags & SQLITE_FUNC_WINDOW != 0);
            let error = if (function.is_some() || wrong_arity)
                && unresolved != Some(UnresolvedFunction::InternalOnly)
                && !supports_window
                && is_window
            {
                Some(bytes_error(&[
                    name,
                    b"() may not be used as a window function",
                ]))
            } else if aggregate
                && (!flags.contains(NameFlags::ALLOW_AGG)
                    || (only_window && !is_window)
                    || (is_window && !flags.contains(NameFlags::ALLOW_WIN)))
            {
                aggregate = false;
                Some(bytes_error(&[
                    if only_window || is_window {
                        b"misuse of window function "
                    } else {
                        b"misuse of aggregate function "
                    },
                    name,
                    b"()",
                ]))
            } else if wrong_arity {
                Some(bytes_error(&[
                    b"wrong number of arguments to function ",
                    name,
                    b"()",
                ]))
            } else if unresolved.is_some_and(|kind| load.reports_unresolved(kind)) {
                Some(bytes_error(&[b"no such function: ", name]))
            } else if !aggregate && expr.flags.contains(ExprFlags::WIN_FUNC) {
                Some(bytes_error(&[
                    b"FILTER may not be used with non-aggregate ",
                    name,
                    b"()",
                ]))
            } else {
                None
            };
            if let Some(error) = error {
                self.note_error(compile, error, Some(expr))?;
                if let Scope::External(id) = scope {
                    let context = self.external.context_mut(id);
                    context.errors = context.errors.saturating_add(1);
                }
            } else if !aggregate && expr.left.is_some() {
                if self.probing {
                    return Err(bytes_error(&[
                        b"ORDER BY may not be used with non-aggregate ",
                        name,
                        b"()",
                    ]));
                }
                compile.with_diagnostics(|parse, diagnostics| {
                    continue_after_diagnostic(expr_order_by_aggregate_error(
                        parse,
                        expr,
                        diagnostics,
                    ))
                })?;
            }
        } else {
            aggregate |= expr.flags.contains(ExprFlags::WIN_FUNC) || expr.left.is_some();
        }
        let allow = NameFlags::ALLOW_AGG.union(NameFlags::ALLOW_WIN);
        if aggregate && !renaming {
            let disallowed = if is_window {
                NameFlags::ALLOW_WIN
            } else {
                allow
            };
            self.flags(scope).remove(disallowed);
        }
        let result = (|| {
            // Each child walk has its own abort boundary. Only a fatal error
            // prevents starting the next walk.
            if let ExprArguments::List(args) = &mut expr.arguments {
                self.walk_list(compile, scope, args, subqueries)?;
            }
            if !aggregate {
                return Ok(());
            }
            if let Some(order) = expr.left.as_deref_mut() {
                let ExprArguments::List(terms) = &mut order.arguments else {
                    return Err(internal("missing aggregate ORDER BY terms"));
                };
                if order.op != ExprOp::Token(TK_ORDER) {
                    return Err(internal("invalid aggregate ORDER BY node"));
                }
                self.walk_list(compile, scope, terms, subqueries)?;
            }
            if is_window && compile.parse_error_count()? == 0 {
                let binding = if renaming {
                    None
                } else {
                    let function = function
                        .as_ref()
                        .ok_or_else(|| internal("missing resolved window overload"))?;
                    let id = if let Some(def) = retained_window.as_deref() {
                        compile.function_id(def)?
                    } else {
                        window_id.ok_or_else(|| internal("missing window overload identity"))??
                    };
                    self.services.remember_window_function(id, function)?;
                    Some((id, function))
                };
                let ExprDetail::Window(window) = &mut expr.detail else {
                    return Err(internal("missing window expression"));
                };
                let external_select = match scope {
                    Scope::External(context) => self.external.context(context).window_select,
                    Scope::Local(_) => None,
                };
                if let Some((id, function)) = binding {
                    let mut update = |services: &mut S, definitions: &[Window]| {
                        window_update(services, definitions, window, id, function)
                    };
                    let updated = match (scope, external_select) {
                        (Scope::Local(frame), _) => {
                            update(self.services, &self.local[frame].window_defs)
                        }
                        (_, Some(select)) => self.services.with_window_definitions(select, update),
                        _ => update(self.services, &[]),
                    };
                    match updated {
                        Ok(()) => {}
                        Err(error) if error.code == ResultCode::ERROR => {
                            self.note_error(compile, error, None)?;
                        }
                        Err(error) => return Err(error),
                    }
                }
                self.walk_list(compile, scope, &mut window.partition, subqueries)?;
                self.walk_list(compile, scope, &mut window.order_by, subqueries)?;
                if let Some(filter) = &mut window.filter {
                    self.walk_expr(compile, scope, filter, subqueries)?;
                }
                if let Scope::Local(id) = scope {
                    let owner = window
                        .owner
                        .ok_or_else(|| internal("window has no owner"))?;
                    let pending = &mut self.local[id].pending_windows.window_exprs;
                    pending.try_reserve(1)?;
                    pending.push(owner);
                } else if let Some(select) = external_select {
                    self.services.link_external_window(select, window)?;
                }
                self.flags(scope).insert(NameFlags::HAS_WIN);
                return Ok(());
            }
            expr.op = ExprOp::Token(TK_AGG_FUNCTION);
            if let ExprDetail::Window(window) = &mut expr.detail {
                if let Some(filter) = &mut window.filter {
                    self.walk_expr(compile, scope, filter, subqueries)?;
                }
            }
            expr.op2 = 0;
            let mut context = Some(scope);
            while let Some(current) = context {
                let sources = self.sources(current);
                let reference =
                    compile.with_parse(|parse| references_src_list(parse, expr, sources))?;
                if reference != SrcListReference::OtherOuterSource {
                    if let Some(function) = &function {
                        expr.op2 = expr.op2.wrapping_add(*self.nested(current) as u8);
                        let flags = (function.flags ^ NameFlags::ORDER_AGG.0)
                            & (SQLITE_FUNC_MINMAX | NameFlags::ORDER_AGG.0);
                        self.flags(current)
                            .insert(NameFlags::HAS_AGG.union(NameFlags(flags)));
                    }
                    break;
                }
                expr.op2 = expr
                    .op2
                    .wrapping_add(1u8.wrapping_add(*self.nested(current) as u8));
                context = self.parent(current);
            }
            Ok(())
        })();
        self.flags(scope).insert(NameFlags(flags.0 & allow.0));
        result
    }

    fn not_valid(
        &self,
        compile: &mut Compile<'_, '_, '_>,
        flags: NameFlags,
        prohibited: NameFlags,
        what: &str,
        expr: &mut Expr,
        invalidate: bool,
    ) -> DbResult<()> {
        if self.probing && flags.intersects(prohibited) {
            Err(not_valid_impl(flags, what))
        } else {
            resolve_not_valid(compile, flags, prohibited, what, expr, invalidate)
        }
    }

    fn resolve_expr_step(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        expr: &mut Expr,
        subqueries: Subqueries,
    ) -> DbResult<WalkControl> {
        use WalkControl::{Abort, Continue, Prune};
        let flags = *self.flags(scope);
        match expr.op {
            ExprOp::Token(TK_ROW) => {
                let source = self
                    .sources(scope)
                    .and_then(|sources| sources.0.first())
                    .ok_or_else(|| internal("generated row reference has no source"))?;
                expr.op = ExprOp::Column;
                expr.detail = ExprDetail::Table(source.table);
                expr.table_or_register = cursor(source, false)?;
                expr.column_or_variable = expr
                    .column_or_variable
                    .checked_sub(1)
                    .ok_or_else(|| internal("invalid generated row column"))?;
                expr.affinity = Affinity::Integer;
            }
            ExprOp::Token(TK_ISNULL | TK_NOTNULL) => {
                self.resolve_null_test(compile, scope, expr, subqueries)?;
                return Ok(Prune);
            }
            ExprOp::Token(TK_DOT | TK_ID) => {
                if expr.op == ExprOp::Token(TK_DOT) {
                    self.not_valid(
                        compile,
                        flags,
                        NameFlags::IDX_EXPR.union(NameFlags::GEN_COL),
                        "the \".\" operator",
                        expr,
                        false,
                    )?;
                }
                let mut original = mem::replace(expr, Expr::new(expr.op, expr.origin));
                self.lookup_name(compile, scope, &mut original, expr)?;
                return Ok(Prune);
            }
            ExprOp::Token(TK_FUNCTION) => {
                self.resolve_function(compile, scope, expr, subqueries)?;
                return Ok(Prune);
            }
            ExprOp::Token(TK_IN | TK_EXISTS | TK_SELECT)
                if matches!(expr.arguments, ExprArguments::Select(_)) =>
            {
                let refs = *self.references(scope);
                if expr.op == ExprOp::Token(TK_EXISTS) {
                    compile.with_parse(|parse| {
                        parse.has_exists = true;
                        Ok(())
                    })?;
                }
                self.not_valid(
                    compile,
                    flags,
                    NameFlags::SELF_REF,
                    "subqueries",
                    expr,
                    true,
                )?;
                if let ExprArguments::Select(select) = &mut expr.arguments {
                    if !flags.intersects(NameFlags::SELF_REF)
                        && matches!(subqueries, Subqueries::Resolve)
                    {
                        self.resolve_select_step(compile, select, Some(scope))?;
                    }
                    if refs != *self.references(scope) {
                        expr.flags.insert(ExprFlags::VAR_SELECT);
                        select.flags.insert(SelectFlags::CORRELATED);
                    }
                }
                self.flags(scope).insert(NameFlags::SUBQUERY);
            }
            ExprOp::Token(TK_VARIABLE) => {
                self.not_valid(
                    compile,
                    flags,
                    NameFlags::SELF_REF,
                    "parameters",
                    expr,
                    true,
                )?;
            }
            ExprOp::Token(
                TK_IS | TK_ISNOT | TK_BETWEEN | TK_EQ | TK_NE | TK_LT | TK_LE | TK_GT | TK_GE,
            ) => {
                let op = expr.op;
                if matches!(op, ExprOp::Token(TK_IS | TK_ISNOT)) {
                    let rhs = expr
                        .right
                        .as_deref_mut()
                        .ok_or_else(|| internal("missing IS operand"))?;
                    let test = skip_wrappers_mut(rhs)?;
                    if matches!(test.op, ExprOp::Token(TK_ID | TK_TRUEFALSE)) {
                        if self.resolve_expr_step(compile, scope, test, subqueries)? == Abort {
                            return Ok(Abort);
                        }
                        if test.op == ExprOp::Token(TK_TRUEFALSE) {
                            expr.op2 = if op == ExprOp::Token(TK_IS) {
                                TK_IS
                            } else {
                                TK_ISNOT
                            };
                            expr.op = ExprOp::Token(TK_TRUTH);
                            return Ok(Continue);
                        }
                    }
                }
                let width = expr_vector_size(left(expr)?)?;
                let valid = if op == ExprOp::Token(TK_BETWEEN) {
                    let ExprArguments::List(args) = &expr.arguments else {
                        return Err(internal("missing BETWEEN bounds"));
                    };
                    let [start, end] = args.0.as_slice() else {
                        return Err(internal("invalid BETWEEN bounds"));
                    };
                    expr_vector_size(&start.expr)? == width && expr_vector_size(&end.expr)? == width
                } else {
                    expr_vector_size(right(expr)?)? == width
                };
                if !valid {
                    self.error(compile, sql_error("row value misused"), Some(expr))?;
                }
            }
            _ => {}
        }
        Ok(if compile.parse_error_count()? == 0 {
            Continue
        } else {
            Abort
        })
    }

    fn walk_expr(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        mut expr: &mut Expr,
        subqueries: Subqueries,
    ) -> DbResult<WalkControl> {
        use WalkControl::{Abort, Continue, Prune};
        loop {
            match self.resolve_expr_step(compile, scope, expr, subqueries) {
                Ok(Abort) => return Ok(Abort),
                Ok(Prune) => return Ok(Continue),
                Ok(Continue) => {}
                Err(error) if !self.probing && compile.is_latched_sql_error(&error) => {
                    return Ok(Abort);
                }
                Err(error) => return Err(error),
            }
            if expr
                .flags
                .intersects(ExprFlags::LEAF.union(ExprFlags::TOKEN_ONLY))
            {
                return Ok(Continue);
            }
            if let Some(lhs) = &mut expr.left {
                if self.walk_expr(compile, scope, lhs, subqueries)? == Abort {
                    return Ok(Abort);
                }
            }
            if let Some(rhs) = &mut expr.right {
                expr = rhs;
                continue;
            }
            if let ExprArguments::List(list) = &mut expr.arguments {
                if self.walk_list(compile, scope, list, subqueries)? == Abort {
                    return Ok(Abort);
                }
            }
            if let ExprDetail::Window(window) = &mut expr.detail {
                if self.walk_list(compile, scope, &mut window.order_by, subqueries)? == Abort
                    || self.walk_list(compile, scope, &mut window.partition, subqueries)? == Abort
                {
                    return Ok(Abort);
                }
                if let Some(filter) = &mut window.filter {
                    if self.walk_expr(compile, scope, filter, subqueries)? == Abort {
                        return Ok(Abort);
                    }
                }
                for bound in [&mut window.start, &mut window.end] {
                    if let core::sqliteint::FrameBound::Preceding(expr)
                    | core::sqliteint::FrameBound::Following(expr) = bound
                    {
                        if self.walk_expr(compile, scope, expr, subqueries)? == Abort {
                            return Ok(Abort);
                        }
                    }
                }
            }
            return Ok(Continue);
        }
    }

    fn walk_list(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        list: &mut ExprList,
        subqueries: Subqueries,
    ) -> DbResult<WalkControl> {
        for item in &mut list.0 {
            if self.walk_expr(compile, scope, &mut item.expr, subqueries)? == WalkControl::Abort {
                return Ok(WalkControl::Abort);
            }
        }
        Ok(WalkControl::Continue)
    }

    fn resolve_expr(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        expr: &mut Expr,
    ) -> DbResult<()> {
        let subqueries = if self.flags(scope).contains(NameFlags::NO_SELECT) {
            Subqueries::Skip
        } else {
            Subqueries::Resolve
        };
        self.resolve_expr_with_subqueries(compile, scope, expr, subqueries)
    }

    fn resolve_expr_with_subqueries(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        expr: &mut Expr,
        subqueries: Subqueries,
    ) -> DbResult<()> {
        self.bind_expr(compile, scope, expr, subqueries)?;
        parse_ok(compile)
    }

    fn bind_expr(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        expr: &mut Expr,
        subqueries: Subqueries,
    ) -> DbResult<()> {
        let saved = NameFlags(self.flags(scope).0 & SEEN.0);
        self.flags(scope).remove(SEEN);
        let height = compile.tail().expression_height;
        let total = height.saturating_add(expr.height);
        let limit = compile.connection().limits[EXPR_DEPTH_LIMIT];
        let result = if core::sqlitelimit::SQLITE_MAX_EXPR_DEPTH > 0 && total > limit {
            if self.probing {
                Err(sql_error(format!(
                    "Expression tree is too large (maximum depth {limit})"
                )))
            } else {
                compile.with_diagnostics(|parse, diagnostics| {
                    expr_check_height(parse, total, limit, diagnostics)
                })
            }
        } else {
            compile.tail().expression_height = total;
            let result = self.walk_expr(compile, scope, expr, subqueries).map(|_| ());
            compile.tail().expression_height = height;
            result
        };
        expr.flags.insert(ExprFlags(
            self.flags(scope).0 & (NameFlags::HAS_AGG.0 | NameFlags::HAS_WIN.0),
        ));
        self.flags(scope).insert(saved);
        result
    }

    fn resolve_list(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        list: &mut ExprList,
    ) -> DbResult<()> {
        for item in &mut list.0 {
            self.resolve_expr_with_subqueries(compile, scope, &mut item.expr, Subqueries::Resolve)?;
        }
        Ok(())
    }

    pub(crate) fn resolve_expr_names(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        context: NameContextId,
        expr: &mut Expr,
    ) -> DbResult<()> {
        self.resolve_expr(compile, Scope::External(context), expr)
    }

    /// Generated FK predicates have no subqueries. A latched SQL error prunes
    /// the walk at the comparison, but does not stop the caller's FK loop.
    pub(crate) fn bind_fk_predicate(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        context: NameContextId,
        expr: &mut Expr,
    ) -> DbResult<()> {
        self.bind_expr(compile, Scope::External(context), expr, Subqueries::Skip)
    }

    pub(crate) fn resolve_expr_list_names(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        context: NameContextId,
        list: &mut ExprList,
    ) -> DbResult<()> {
        self.resolve_list(compile, Scope::External(context), list)
    }

    pub(crate) fn resolve_self_reference(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        table: Option<TableId>,
        mut flags: NameFlags,
        expr: Option<&mut Expr>,
        list: Option<&mut ExprList>,
    ) -> DbResult<()> {
        let mut source = SrcList::default();
        if let Some(table) = table {
            let item = SrcItem {
                table: Some(table),
                ..SrcItem::default()
            };
            let temp_schema = compile
                .connection()
                .databases
                .get(DbId::TEMP.index())
                .map(|db| db.schema);
            let (descriptor, db) = self.services.source_table(compile, &item)?;
            // A CREATE TABLE draft has a schema even before it has a catalog slot.
            let is_temp = match db {
                Some(db) => db == DbId::TEMP,
                None => temp_schema == Some(descriptor.schema),
            };
            if !is_temp {
                flags.insert(NameFlags::FROM_DDL);
            }
            source.0.try_reserve_exact(1)?;
            source.0.push(item);
        }
        let scope = self.push(LocalScope {
            flags: flags.union(NameFlags::IS_DDL),
            source,
            self_reference: true,
            ..LocalScope::default()
        })?;
        let result = (|| {
            if let Some(expr) = expr {
                self.resolve_expr(compile, scope, expr)?;
            }
            if let Some(list) = list {
                self.resolve_list(compile, scope, list)?;
            }
            Ok(())
        })();
        self.local.pop();
        result
    }
}

fn parse_ok(compile: &mut Compile<'_, '_, '_>) -> DbResult<()> {
    compile.with_parse(|parse| match &parse.error {
        Some(error) => Err(error.clone()),
        None if parse.errors != 0 => Err(sql_error("SQL name resolution failed")),
        None => Ok(()),
    })
}

fn skip_wrappers_mut(mut expr: &mut Expr) -> DbResult<&mut Expr> {
    loop {
        if expr.flags.contains(ExprFlags::UNLIKELY) {
            let ExprArguments::List(list) = &mut expr.arguments else {
                return Err(internal("missing likelihood argument list"));
            };
            expr = &mut list
                .0
                .first_mut()
                .ok_or_else(|| internal("missing likelihood operand"))?
                .expr;
        } else if expr.flags.contains(ExprFlags::SKIP) {
            expr = expr
                .left
                .as_deref_mut()
                .ok_or_else(|| internal("missing COLLATE operand"))?;
        } else {
            return Ok(expr);
        }
    }
}

fn resolve_as_name(result: &ExprList, expr: &Expr) -> Option<usize> {
    if expr.op != ExprOp::Token(TK_ID) {
        return None;
    }
    let name = token(expr).ok()?;
    result.0.iter().position(|item| {
        item.name_kind == ExprNameKind::Name
            && item
                .name
                .as_deref()
                .is_some_and(|alias| alias.eq_ignore_ascii_case(name))
    })
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum OrderGroup {
    Order,
    Group,
}

impl OrderGroup {
    fn name(self) -> &'static str {
        match self {
            Self::Order => "ORDER",
            Self::Group => "GROUP",
        }
    }
}

fn ordinal(number: usize) -> String {
    let suffix = match (number % 100, number % 10) {
        (11..=13, _) => "th",
        (_, 1) => "st",
        (_, 2) => "nd",
        (_, 3) => "rd",
        _ => "th",
    };
    format!("{number}{suffix}")
}

fn resolve_out_of_range_error(kind: OrderGroup, term: usize, max: usize) -> DbError {
    sql_error(format!(
        "{} {} BY term out of range - should be between 1 and {max}",
        ordinal(term),
        kind.name()
    ))
}

fn result_reference(item: &ExprListItem) -> u16 {
    match item.reference {
        ExprListRef::OrderBy { result_column, .. } => result_column,
        ExprListRef::CachedConstant(_) => 0,
    }
}

fn set_result_reference(item: &mut ExprListItem, column: u16) {
    let alias = match item.reference {
        ExprListRef::OrderBy { alias, .. } => alias,
        ExprListRef::CachedConstant(_) => 0,
    };
    item.reference = ExprListRef::OrderBy {
        result_column: column,
        alias,
    };
}

fn check_term_limit(
    compile: &mut Compile<'_, '_, '_>,
    terms: &ExprList,
    kind: OrderGroup,
) -> DbResult<()> {
    if terms.0.len() > compile.connection().limits[COLUMN_LIMIT].max(0) as usize {
        return record_error(
            compile,
            sql_error(format!("too many terms in {} BY clause", kind.name())),
            None,
        );
    }
    Ok(())
}

pub(crate) fn resolve_order_group_by(
    compile: &mut Compile<'_, '_, '_>,
    ast: &mut impl WindowAst,
    results: &ExprList,
    terms: &mut ExprList,
    kind: OrderGroup,
) -> DbResult<()> {
    if rename(compile) {
        return Ok(());
    }
    check_term_limit(compile, terms, kind)?;
    for (index, item) in terms.0.iter_mut().enumerate() {
        let reference = usize::from(result_reference(item));
        if reference == 0 || item.expr.aggregate.is_some() {
            continue;
        }
        let Some(original) = results.0.get(reference - 1) else {
            return record_error(
                compile,
                resolve_out_of_range_error(kind, index + 1, results.0.len()),
                None,
            );
        };
        item.expr = resolve_alias(compile, ast, &original.expr, &item.expr, 0)?;
    }
    Ok(())
}

fn resolve_remove_windows_cb(
    walker: &mut Walker<'_, '_, &mut Select>,
    expr: &mut Expr,
) -> WalkControl {
    if expr.flags.contains(ExprFlags::WIN_FUNC) {
        if let ExprDetail::Window(window) = &expr.detail {
            window_unlink(walker.context, window);
        }
    }
    WalkControl::Continue
}

pub(crate) fn window_remove_expr_from_select(select: &mut Select, expr: &mut Expr) {
    if select.window_exprs.is_empty() {
        return;
    }
    let mut parse = Parse::default();
    let mut walker = Walker {
        parse: &mut parse,
        expr_callback: Some(resolve_remove_windows_cb),
        select_callback: None,
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
        context: select,
    };
    walk_expr_nn(&mut walker, expr);
}

fn link_expr_windows<'a>(
    ast: &mut impl WindowAst,
    pending: &[core::sqliteint::ExprId],
    select: &mut Select,
    head: &mut Option<&'a Window>,
    mut expr: &'a Expr,
) -> DbResult<()> {
    loop {
        if let ExprDetail::Window(window) = &expr.detail {
            if window.owner.is_some_and(|owner| pending.contains(&owner)) {
                window_link(ast, select, window, *head)?;
                if head.is_none() {
                    *head = Some(window);
                }
            }
        }
        if expr
            .flags
            .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
        {
            return Ok(());
        }
        if let Some(left) = &expr.left {
            link_expr_windows(ast, pending, select, head, left)?;
        }
        if let Some(right) = &expr.right {
            expr = right;
            continue;
        }
        if let ExprArguments::List(args) = &expr.arguments {
            for item in &args.0 {
                link_expr_windows(ast, pending, select, head, &item.expr)?;
            }
        }
        return Ok(());
    }
}

fn link_select_windows(
    ast: &mut impl WindowAst,
    pending: &[core::sqliteint::ExprId],
    select: &mut Select,
) -> DbResult<()> {
    if pending.is_empty() {
        return Ok(());
    }
    // Link the original occurrences only, after ORDER BY has discarded copies.
    // This avoids making temporary copies of subqueries and their CTE references.
    let mut linked = Select::default();
    let mut head = None;
    for item in select.result.0.iter().chain(&select.order_by.0) {
        link_expr_windows(ast, pending, &mut linked, &mut head, &item.expr)?;
    }
    select.window_exprs = linked.window_exprs;
    select.flags.insert(linked.flags);
    Ok(())
}

fn resolve_rename_star_term(
    compile: &mut Compile<'_, '_, '_>,
    services: &mut impl ResolverServices,
    original: &ExprListItem,
    target: &mut Expr,
) -> DbResult<()> {
    if rename(compile)
        && original.star_name
        && original.expr.op == ExprOp::Column
        && target.op == ExprOp::Token(TK_ID)
    {
        let column = &original.expr;
        let mut bound = Expr::new(ExprOp::Column, target.origin);
        bound.table_or_register = column.table_or_register;
        bound.column_or_variable = column.column_or_variable;
        if let ExprDetail::Table(id) = column.detail {
            bound.detail = ExprDetail::Table(id);
        }
        services.remap_column_tokens(compile, target, &mut bound, false)?;
        target.op = bound.op;
        target.table_or_register = bound.table_or_register;
        target.column_or_variable = bound.column_or_variable;
        target.detail = bound.detail;
    }
    Ok(())
}

impl<S: ResolverServices> Resolver<'_, '_, S> {
    fn resolve_order_group_by_terms(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        frame: usize,
        terms: &mut ExprList,
        kind: OrderGroup,
    ) -> DbResult<()> {
        let scope = Scope::Local(frame);
        for (index, item) in terms.0.iter_mut().enumerate() {
            let expr = skip_wrappers_mut(&mut item.expr)?;
            let results = self.local[frame]
                .aliases
                .as_ref()
                .expect("result set resolved");
            if kind == OrderGroup::Order {
                if let Some(column) = resolve_as_name(results, expr) {
                    resolve_rename_star_term(compile, self.services, &results.0[column], expr)?;
                    set_result_reference(item, result_index(column)?);
                    continue;
                }
            }
            if let Some(column) = expr_is_integer(expr, None, true)? {
                let reference = u16::try_from(column).ok().filter(|c| *c != 0);
                let Some(reference) = reference else {
                    return self.error(
                        compile,
                        resolve_out_of_range_error(kind, index + 1, results.0.len()),
                        Some(expr),
                    );
                };
                set_result_reference(item, reference);
                continue;
            }
            self.resolve_expr(compile, scope, &mut item.expr)?;
            let local = &mut self.local[frame];
            let results = local.aliases.as_ref().expect("result set resolved");
            let mut matched = 0;
            for (column, result) in results.0.iter().enumerate() {
                if expr_compare(None, Some(&item.expr), Some(&result.expr), None)?
                    == ExprComparison::Equal
                {
                    matched = result_index(column)?;
                }
            }
            if matched != 0 {
                window_remove_expr_from_select(&mut local.pending_windows, &mut item.expr);
            }
            set_result_reference(item, matched);
        }
        let results = self.local[frame]
            .aliases
            .as_ref()
            .expect("result set resolved");
        resolve_order_group_by(compile, self.services, results, terms, kind)
    }

    fn resolve_order_by_term_to_expr_list(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        expr: &mut Expr,
    ) -> DbResult<Option<usize>> {
        let Scope::Local(frame) = scope else {
            return Err(internal("missing compound SELECT scope"));
        };
        let saved = compile.with_parse(|parse| Ok((parse.errors, parse.error.take())))?;
        let probing = mem::replace(&mut self.probing, true);
        let result = self.resolve_expr(compile, scope, expr);
        self.probing = probing;
        compile.with_parse(|parse| {
            (parse.errors, parse.error) = saved;
            Ok(())
        })?;
        if let Err(error) = result {
            return match error.code {
                ResultCode::ERROR | ResultCode::AUTH => Ok(None),
                _ => Err(error),
            };
        }
        let results = self.local[frame]
            .aliases
            .as_ref()
            .expect("result set resolved");
        for (i, item) in results.0.iter().enumerate() {
            if expr_compare(None, Some(&item.expr), Some(expr), None)? != ExprComparison::Different
            {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    fn resolve_compound_arm_order(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        scope: Scope,
        frame: usize,
        order: &mut ExprList,
    ) -> DbResult<()> {
        for (index, item) in order.0.iter_mut().enumerate() {
            if item.done {
                continue;
            }
            let target = skip_wrappers_mut(&mut item.expr)?;
            let results = self.local[frame]
                .aliases
                .as_ref()
                .expect("result set resolved");
            let column = if let Some(column) = expr_is_integer(target, None, true)? {
                let column = usize::try_from(column).ok().and_then(|c| c.checked_sub(1));
                let Some(column) = column.filter(|&c| c < results.0.len()) else {
                    return self.error(
                        compile,
                        resolve_out_of_range_error(OrderGroup::Order, index + 1, results.0.len()),
                        Some(target),
                    );
                };
                Some(column)
            } else if let Some(column) = resolve_as_name(results, target) {
                resolve_rename_star_term(compile, self.services, &results.0[column], target)?;
                Some(column)
            } else {
                let mut copy = self.services.duplicate_expr(target)?;
                let matched = self.resolve_order_by_term_to_expr_list(compile, scope, &mut copy)?;
                if matched.is_some() && rename(compile) {
                    self.resolve_order_by_term_to_expr_list(compile, scope, target)?;
                }
                matched
            };
            if let Some(column) = column {
                if !rename(compile) {
                    let reference = result_index(column)?;
                    *target = expr_int32(i32::from(reference))?;
                    set_result_reference(item, reference);
                }
                item.done = true;
            }
        }
        Ok(())
    }

    fn resolve_compound_order_by(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        select: &mut Select,
    ) -> DbResult<()> {
        if select.order_by.0.is_empty() {
            return Ok(());
        }
        check_term_limit(compile, &select.order_by, OrderGroup::Order)?;
        let mut order = mem::take(&mut select.order_by);
        let result = (|| {
            for item in &mut order.0 {
                item.done = false;
            }
            let mut arms = Vec::new();
            let mut term = Some(&mut *select);
            while let Some(arm) = term {
                arms.try_reserve(1)?;
                arms.push((&mut arm.source, &mut arm.result));
                term = arm.prior.as_deref_mut();
            }
            for (sources, results) in arms.into_iter().rev() {
                self.local.try_reserve(1)?;
                let Scope::Local(frame) = self.push(LocalScope {
                    source: mem::take(sources),
                    aliases: Some(mem::take(results)),
                    flags: NameFlags::ALLOW_AGG
                        .union(NameFlags::U_ELIST)
                        .union(NameFlags::NO_SELECT),
                    ..LocalScope::default()
                })?
                else {
                    unreachable!()
                };
                let result = self.resolve_compound_arm_order(
                    compile,
                    Scope::Local(frame),
                    frame,
                    &mut order,
                );
                let local = self.local.pop().expect("compound SELECT scope");
                *sources = local.source;
                *results = local.aliases.expect("compound result set");
                result?;
                if order.0.iter().all(|item| item.done) {
                    break;
                }
            }
            if let Some(index) = order.0.iter().position(|item| !item.done) {
                return self.error(
                    compile,
                    sql_error(format!(
                        "{} ORDER BY term does not match any column in the result set",
                        ordinal(index + 1)
                    )),
                    None,
                );
            }
            Ok(())
        })();
        select.order_by = order;
        result
    }

    fn resolve_from_subqueries(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        source: &mut SrcList,
        outer: Option<Scope>,
    ) -> DbResult<()> {
        if let Some(outer) = outer {
            *self.nested(outer) += 1;
        }
        let result = (|| {
            for item in &mut source.0 {
                let SourceBinding::Subquery(subquery) = &mut item.binding else {
                    continue;
                };
                if subquery.select.flags.contains(SelectFlags::RESOLVED) {
                    continue;
                }
                let refs = outer.map(|scope| *self.references(scope));
                let saved = item
                    .name
                    .as_deref()
                    .map(|name| auth_context_push(compile.tail(), Some(Arc::from(name))));
                let result = self.resolve_select_step(compile, &mut subquery.select, outer);
                if let Some(saved) = saved {
                    auth_context_pop(compile.tail(), saved);
                }
                result?;
                item.correlated = outer
                    .zip(refs)
                    .is_some_and(|(scope, refs)| *self.references(scope) > refs);
            }
            Ok(())
        })();
        if let Some(outer) = outer {
            *self.nested(outer) -= 1;
        }
        result
    }

    fn resolve_select_clauses(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        select: &mut Select,
        frame: usize,
        defer_order: bool,
    ) -> DbResult<()> {
        let scope = Scope::Local(frame);
        self.resolve_list(compile, scope, &mut select.result)?;
        self.flags(scope).remove(NameFlags::ALLOW_WIN);
        let seen = *self.flags(scope);
        if !select.group_by.0.is_empty() || seen.contains(NameFlags::HAS_AGG) {
            let aggregate = seen.0 & (NameFlags::MIN_MAX_AGG.0 | NameFlags::ORDER_AGG.0);
            select
                .flags
                .insert(SelectFlags::AGGREGATE.union(SelectFlags(aggregate)));
        } else {
            self.flags(scope).remove(NameFlags::ALLOW_AGG);
        }
        self.local[frame].aliases = Some(mem::take(&mut select.result));
        self.flags(scope).insert(NameFlags::U_ELIST);
        if let Some(having) = &mut select.having {
            if !select.flags.contains(SelectFlags::AGGREGATE) {
                return self.error(
                    compile,
                    sql_error("HAVING clause on a non-aggregate query"),
                    None,
                );
            }
            self.resolve_expr(compile, scope, having)?;
        }
        if let Some(predicate) = &mut select.predicate {
            self.flags(scope).insert(NameFlags::WHERE);
            let result = self.resolve_expr(compile, scope, predicate);
            self.flags(scope).remove(NameFlags::WHERE);
            result?;
        }
        for index in 0..self.local[frame].source.0.len() {
            let arguments = mem::take(&mut self.local[frame].source.0[index].arguments);
            let SourceArguments::TableFunction(mut args) = arguments else {
                self.local[frame].source.0[index].arguments = arguments;
                continue;
            };
            let result = self.resolve_list(compile, scope, &mut args);
            self.local[frame].source.0[index].arguments = SourceArguments::TableFunction(args);
            result?;
        }
        if rename(compile) {
            let mut definitions = mem::take(&mut self.local[frame].window_defs);
            let result: DbResult<()> = (|| {
                for window in &mut definitions {
                    self.resolve_list(compile, scope, &mut window.order_by)?;
                    self.resolve_list(compile, scope, &mut window.partition)?;
                }
                Ok(())
            })();
            self.local[frame].window_defs = definitions;
            result?;
        }
        self.flags(scope)
            .insert(NameFlags::ALLOW_AGG.union(NameFlags::ALLOW_WIN));
        if select.flags.contains(SelectFlags::CONVERTED) {
            let source = &mut self.local[frame].source;
            let sub = converted_select(source)?;
            select.order_by = mem::take(&mut sub.order_by);
            converted_order_by_coll(compile, sub, &mut select.order_by)?;
        }
        if !defer_order && !select.order_by.0.is_empty() {
            self.resolve_order_group_by_terms(
                compile,
                frame,
                &mut select.order_by,
                OrderGroup::Order,
            )?;
        }
        self.flags(scope).remove(NameFlags::ALLOW_WIN);
        if !select.group_by.0.is_empty() {
            self.resolve_order_group_by_terms(
                compile,
                frame,
                &mut select.group_by,
                OrderGroup::Group,
            )?;
            if select
                .group_by
                .0
                .iter()
                .any(|item| item.expr.flags.contains(ExprFlags::AGG))
            {
                return self.error(
                    compile,
                    sql_error("aggregate functions are not allowed in the GROUP BY clause"),
                    None,
                );
            }
        }
        Ok(())
    }

    fn resolve_select_step(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        select: &mut Select,
        outer: Option<Scope>,
    ) -> DbResult<()> {
        if select.flags.contains(SelectFlags::RESOLVED) {
            return Ok(());
        }
        let prepare = !select.flags.contains(SelectFlags::EXPANDED);
        if prepare {
            select_expand(compile, self.services, select)?;
        }
        let compound = select.prior.is_some();
        let mut current = Some(&mut *select);
        let mut expected = None;
        while let Some(term) = current {
            term.flags.insert(SelectFlags::RESOLVED);
            if let Some(limit) = &mut term.limit {
                let empty = self.push(LocalScope::default())?;
                let result = self.resolve_expr(compile, empty, limit);
                self.local.pop();
                result?;
            }
            if term.flags.contains(SelectFlags::CONVERTED) {
                let sub = converted_select(&mut term.source)?;
                sub.order_by = mem::take(&mut term.order_by);
            }
            self.resolve_from_subqueries(compile, &mut term.source, outer)?;
            self.local.try_reserve(1)?;
            let Scope::Local(frame) = self.push(LocalScope {
                source: mem::take(&mut term.source),
                parent: outer,
                flags: NameFlags::ALLOW_AGG.union(NameFlags::ALLOW_WIN),
                window_defs: mem::take(&mut term.window_defs),
                ..LocalScope::default()
            })?
            else {
                unreachable!()
            };
            let result =
                self.resolve_select_clauses(compile, term, frame, compound && expected.is_none());
            let frame = self.local.pop().expect("SELECT resolution frame");
            term.source = frame.source;
            if let Some(result) = frame.aliases {
                term.result = result;
            }
            term.window_defs = frame.window_defs;
            result?;
            link_select_windows(self.services, &frame.pending_windows.window_exprs, term)?;
            if let Some((width, flags, op)) = expected {
                if term.result.0.len() != width {
                    let right = Select {
                        flags,
                        compound_op: op,
                        ..Select::default()
                    };
                    return self.error(compile, sqlite3_select_wrong_num_terms_error(&right), None);
                }
            }
            if term.flags.contains(SelectFlags::ON_TO_WHERE) {
                let mode = compile.tail().mode;
                select_check_on_clauses(mode, term, |origin| compile.rename_column_join(origin))?;
            }
            expected = Some((term.result.0.len(), term.flags, term.compound_op));
            current = term.prior.as_deref_mut();
        }
        if compound {
            self.resolve_compound_order_by(compile, select)?;
        }
        if prepare {
            select_add_type_info(compile, self.services, select)?;
        }
        Ok(())
    }

    pub(crate) fn resolve_select_names(
        &mut self,
        compile: &mut Compile<'_, '_, '_>,
        select: &mut Select,
        outer: Option<NameContextId>,
    ) -> DbResult<()> {
        self.resolve_select_step(compile, select, outer.map(Scope::External))
    }
}

fn result_index(index: usize) -> DbResult<u16> {
    u16::try_from(index + 1).map_err(|_| internal("result column out of range"))
}

fn converted_select(source: &mut SrcList) -> DbResult<&mut Select> {
    if let [item] = source.0.as_mut_slice() {
        if let SourceBinding::Subquery(sub) = &mut item.binding {
            return Ok(&mut sub.select);
        }
    }
    Err(internal("converted compound SELECT has no subquery"))
}

fn storage_column(table: &Table, column: i16) -> DbResult<i64> {
    if column == XN_ROWID {
        return Ok(-1);
    }

    let index = usize::try_from(column).map_err(|_| internal("negative column number"))?;
    let col = table
        .columns
        .get(index)
        .ok_or_else(|| internal("column out of range"))?;
    let virtual_before = table.columns[..index]
        .iter()
        .filter(|col| col.flags.contains(ColumnFlags::VIRTUAL))
        .count();
    let storage = if col.flags.contains(ColumnFlags::VIRTUAL) {
        usize::from(table.non_virtual_columns) + virtual_before
    } else {
        index - virtual_before
    };
    i64::try_from(storage).map_err(|_| internal("storage column out of range"))
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::auth::SQLITE_READ;
    use crate::expr::ast_affinity::AstCopy;
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::select::resolve_aggregate::SelectExpansion;
    use crate::spine::CompileState;
    use crate::window::{window_attach, WindowCompare};
    use core::sqliteint::{
        AuthorizerRequest, CollationHost, Column, ColumnType, CompoundOp, ConnectionId,
        ConnectionView, CursorId, Db, DiagnosticHost, Encoding, ExprId, FrameBound, FrameExclude,
        FunctionId, FunctionResolution, IdList, IdListItem, Index, IndexId, IndexSample,
        NameContext, OpenState, Schema, SchemaInitInfo, SqlHost, StatementId, Subquery, TableKind,
        Token, Trigger, TriggerId, VirtualTableId, WindowCallbacks, WindowFrame,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use core::util::str_i_hash;
    use core::vdbemem::Mem;
    use std::{cell::Cell, num::NonZeroU32};
    use syntax::parse::{TK_PLUS, TK_VECTOR};

    fn unsupported<T>() -> DbResult<T> {
        Err(internal("unexpected operation in resolver test"))
    }

    #[derive(Default)]
    struct Host {
        flags: ConnectionFlags,
        init: SchemaInitInfo,
        db: Vec<Db>,
        schema: Schema,
        tables: Vec<Table>,
        functions: Vec<Arc<FuncDef>>,
        function_on_connect: Option<Arc<FuncDef>>,
        snapshot_function_id: bool,
        function_lookups: Cell<usize>,
        function_id_requests: Cell<usize>,
        fail_function_id: bool,
        offsets: Vec<ExprOrigin>,
        authorize_function: Option<AuthorizerDecision>,
        deny_function: Option<&'static [u8]>,
        function_requests: Vec<Vec<u8>>,
        read_replies: Vec<AuthorizerDecision>,
        read_requests: Vec<[Vec<u8>; 3]>,
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(1),
                databases: &self.db,
                encoding: Encoding::Utf8,
                flags: self.flags,
                db_flags: DbFlags::default(),
                limits: &HARD_LIMITS,
                schema_load: &self.init,
                disabled_optimizations: 0,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }

        fn find_function(
            &self,
            name: &[u8],
            arity: i16,
            _: Encoding,
            _: bool,
        ) -> FunctionResolution<'_> {
            self.function_lookups.set(self.function_lookups.get() + 1);
            self.functions
                .iter()
                .filter(|f| {
                    f.name.eq_ignore_ascii_case(name)
                        && (f.arity == -1 || arity == -2 || f.arity == arity)
                })
                .max_by_key(|f| f.arity == arity)
                .map(Arc::as_ref)
                .map_or(FunctionResolution::Missing, FunctionResolution::Callable)
        }

        fn retain_function(&self, function: &FuncDef) -> Option<Arc<FuncDef>> {
            if self.snapshot_function_id {
                return None;
            }
            self.functions
                .iter()
                .find(|def| std::ptr::eq(def.as_ref(), function))
                .cloned()
        }

        fn function_id(&self, f: &FuncDef) -> DbResult<FunctionId> {
            self.function_id_requests
                .set(self.function_id_requests.get() + 1);
            if self.fail_function_id {
                return Err(internal("function ID unavailable"));
            }
            self.functions
                .iter()
                .position(|def| std::ptr::eq(def.as_ref(), f))
                .map(|i| FunctionId(i as u32))
                .ok_or_else(|| internal("test function identity unknown"))
        }

        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self
        }
        fn has_authorizer(&self) -> bool {
            self.authorize_function.is_some()
                || self.deny_function.is_some()
                || !self.read_replies.is_empty()
        }
        fn authorize(&mut self, req: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            match req.action {
                SQLITE_FUNCTION => {
                    let function = req.detail2.unwrap();
                    self.function_requests.push(function.to_vec());
                    Ok(if self.deny_function == Some(function) {
                        AuthorizerDecision::Deny
                    } else {
                        self.authorize_function.unwrap_or(AuthorizerDecision::Allow)
                    })
                }
                SQLITE_READ => {
                    let reply = self.read_replies[self.read_requests.len()];
                    self.read_requests.push(
                        [req.detail1, req.detail2, req.database]
                            .map(|detail| detail.unwrap().to_vec()),
                    );
                    Ok(reply)
                }
                _ => panic!("unexpected authorization request: {}", req.action),
            }
        }

        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            Ok(CatalogSchema {
                id: self.db[db.index()].schema,
                schema: &self.schema,
                shared_cache: false,
            })
        }
        fn table(&self, id: TableId) -> DbResult<&Table> {
            self.tables
                .get(id.0 as usize)
                .ok_or_else(|| internal("missing catalog test table"))
        }
        fn index(&self, _: IndexId) -> DbResult<&Index> {
            unsupported()
        }
        fn trigger(&self, _: TriggerId) -> DbResult<&Trigger> {
            unsupported()
        }
        fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]> {
            unsupported()
        }
        fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()> {
            unsupported()
        }
        fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>> {
            unsupported()
        }
        fn connect_vtab(&mut self, _: &mut Parse<'_>, table: TableId) -> DbResult<VirtualTableId> {
            assert!(self.table(table)?.is_virtual());
            self.functions.push(self.function_on_connect.take().ok_or_else(|| {
                internal("unexpected virtual table connection in resolver test")
            })?);
            Ok(VirtualTableId(1))
        }
        fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan> {
            unsupported()
        }
        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            unsupported()
        }
        fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            unsupported()
        }
        fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()> {
            unsupported()
        }
        fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()> {
            unsupported()
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            panic!("unexpected collation lookup")
        }
        fn sql_host(&mut self) -> &mut dyn SqlHost {
            panic!("unexpected SQL execution")
        }
    }

    impl DiagnosticHost for Host {
        fn error_msg(&mut self, parse: &mut Parse<'_>, error: DbError) {
            parse.errors += 1;
            parse.error = Some(error);
        }
        fn record_error_offset_of_expr(&mut self, expr: &Expr) {
            self.offsets.push(expr.origin);
        }
        fn report_error(&mut self, _: ResultCode, _: u32, _: &str) -> ResultCode {
            panic!("unexpected report")
        }
        fn corrupt_error(&mut self, _: u32) -> ResultCode {
            panic!("unexpected corruption")
        }
        fn misuse_error(&mut self, _: u32) -> ResultCode {
            panic!("unexpected misuse")
        }
        fn cantopen_error(&mut self, _: u32) -> ResultCode {
            panic!("unexpected open error")
        }
        fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            unsupported()
        }
        fn error_to_parser(&mut self, _: &mut Parse<'_>, _: ResultCode) -> ResultCode {
            panic!("unexpected parser status")
        }
        fn err_str(&self, _: ResultCode) -> &'static str {
            panic!("unexpected error lookup")
        }
        fn error(&mut self, _: ResultCode) {
            panic!("unexpected connection error")
        }
        fn error_clear(&mut self) {
            panic!("unexpected error clear")
        }
        fn error_with_msg(&mut self, _: DbError) {
            panic!("unexpected connection error")
        }
        fn system_error(&mut self, _: ResultCode) {
            panic!("unexpected system error")
        }
        fn record_error_byte_offset(&mut self, _: Option<usize>) {
            panic!("unexpected offset")
        }
        fn api_exit(&mut self, _: ResultCode) -> ResultCode {
            panic!("unexpected API exit")
        }
    }

    fn with_compile<T>(host: &mut Host, run: impl FnOnce(&mut Compile<'_, '_, '_>) -> T) -> T {
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 0);
        run(&mut CompileContext::new(
            &mut state,
            Default::default(),
            Default::default(),
            0,
        ))
    }

    #[derive(Default)]
    struct Services {
        tables: Vec<(Table, Option<DbId>)>,
        next_owner: u32,
        external_select: Option<Select>,
        remembered_window: Option<(FunctionId, i16)>,
    }

    impl ResolverServices for Services {
        fn result_columns(&self, _: SelectId) -> DbResult<&ExprList> {
            unsupported()
        }
        fn copy_external_alias(&mut self, _: SelectId, _: usize) -> DbResult<Expr> {
            unsupported()
        }
        fn remember_window_function(&mut self, id: FunctionId, function: &FuncDef) -> DbResult<()> {
            self.remembered_window = Some((id, function.arity));
            Ok(())
        }
        fn with_window_definitions<T>(
            &mut self,
            select: SelectId,
            update: impl FnOnce(&mut Self, &[Window]) -> DbResult<T>,
        ) -> DbResult<T> {
            let owner = self.external_select.take().expect("external SELECT");
            assert_eq!(owner.id, Some(select));
            let result = update(self, &owner.window_defs);
            self.external_select = Some(owner);
            result
        }
        fn link_external_window(&mut self, select: SelectId, window: &Window) -> DbResult<()> {
            let mut owner = self.external_select.take().expect("external SELECT");
            assert_eq!(owner.id, Some(select));
            assert!(owner.window_exprs.is_empty());
            let result = window_link(self, &mut owner, window, None);
            self.external_select = Some(owner);
            result
        }
        fn remap_column_tokens(
            &mut self,
            _: &mut Compile<'_, '_, '_>,
            _: &Expr,
            _: &mut Expr,
            _: bool,
        ) -> DbResult<()> {
            unsupported()
        }
    }

    impl Services {
        fn copy(
            &mut self,
            item: impl FnOnce(&mut AstCopy<'_>) -> DbResult<Expr>,
        ) -> DbResult<Expr> {
            item(&mut AstCopy::new(&mut |_| unsupported(), &mut || {
                self.next_owner += 1;
                Ok(ExprId(self.next_owner))
            }))
        }
    }

    impl WindowAst for Services {
        fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
            self.copy(|ast| ast.expr_dup(expr, false))
        }
        fn duplicate_list(&mut self, list: &ExprList) -> DbResult<ExprList> {
            AstCopy::new(&mut |_| unsupported(), &mut || {
                self.next_owner += 1;
                Ok(ExprId(self.next_owner))
            })
            .expr_list_dup(list, false)
        }
        fn constant(&mut self, _: &mut Expr) -> bool {
            panic!("unexpected constant expression check")
        }
        fn rename_expr_unmap(&mut self, _: &mut Parse<'_>, _: &Expr) {
            panic!("unexpected rename")
        }
        fn compare_expr(&mut self, lhs: &Expr, rhs: &Expr) -> WindowCompare {
            match expr_compare(None, Some(lhs), Some(rhs), None).unwrap() {
                ExprComparison::Equal => WindowCompare::Equal,
                ExprComparison::CollationDiffers => WindowCompare::Indeterminate,
                ExprComparison::Different => WindowCompare::Different,
            }
        }
        fn is_integer(&mut self, expr: &Expr) -> DbResult<bool> {
            expr_is_integer(expr, None, false).map(|value| value.is_some())
        }
    }

    impl SelectPrepServices for Services {
        fn source_table<'a>(
            &'a self,
            _: &'a mut Compile<'_, '_, '_>,
            source: &SrcItem,
        ) -> DbResult<(&'a Table, Option<DbId>)> {
            let id = source.table.ok_or_else(|| internal("missing test table"))?;
            self.tables
                .get(id.0 as usize)
                .map(|(table, db)| (table, *db))
                .ok_or_else(|| internal("unknown test table"))
        }
        fn convert_compound(
            &mut self,
            _: &mut Compile<'_, '_, '_>,
            _: &mut Select,
        ) -> DbResult<()> {
            unsupported()
        }
        fn resolve_cte(
            &mut self,
            _: &mut Compile<'_, '_, '_>,
            _: &mut SelectExpansion,
            _: &mut SrcItem,
        ) -> DbResult<bool> {
            unsupported()
        }
        fn lookup_table(
            &mut self,
            compile: &mut Compile<'_, '_, '_>,
            source: &SrcItem,
        ) -> DbResult<(DbId, TableId)> {
            crate::build::catalog::find_table(compile, source.name.as_deref().unwrap(), None)?
                .ok_or_else(|| internal("unknown resolver test table"))
        }
        fn copy_view(
            &mut self,
            _: &mut Compile<'_, '_, '_>,
            _: DbId,
            _: TableId,
        ) -> DbResult<Box<Select>> {
            unsupported()
        }
        fn expand_subquery(
            &mut self,
            _: &mut Compile<'_, '_, '_>,
            _: &mut SrcItem,
        ) -> DbResult<()> {
            unsupported()
        }
        fn lookup_index(&mut self, _: &mut Compile<'_, '_, '_>, _: &mut SrcItem) -> DbResult<()> {
            unsupported()
        }
        fn process_join(
            &mut self,
            _: &mut Compile<'_, '_, '_>,
            select: &mut Select,
        ) -> DbResult<()> {
            assert!(select.source.0.len() <= 1);
            Ok(())
        }
        fn rowid_alias<'a>(&self, table: &'a Table) -> Option<&'a [u8]> {
            crate::expr::analysis_subqueries::rowid_alias(table)
        }
        fn match_nested_name(&self, item: &ExprListItem, table: &[u8]) -> bool {
            match_e_name(item, None, Some(table), None, false).is_some()
        }
        fn unmap_star_token(
            &mut self,
            _: &mut Compile<'_, '_, '_>,
            _: &Expr,
        ) -> DbResult<()> {
            unsupported()
        }
        fn resolve_select_names(
            &mut self,
            compile: &mut Compile<'_, '_, '_>,
            select: &mut Select,
            scopes: &mut ResolverScopes<'_>,
            outer: Option<NameContextId>,
        ) -> DbResult<()> {
            Resolver::new(self, scopes).resolve_select_names(compile, select, outer)
        }
        fn subquery_column_types(
            &mut self,
            _: &mut Compile<'_, '_, '_>,
            _: TableId,
            _: &Select,
            _: Affinity,
        ) -> DbResult<()> {
            unsupported()
        }
    }

    fn table(name: &[u8], count: usize) -> Table {
        let columns = (0..count)
            .map(|i| {
                let name = if i == 0 {
                    b"x".to_vec()
                } else {
                    format!("c{i}").into_bytes()
                };
                Column {
                    name_hash: str_i_hash(Some(&name)),
                    name: name.into_boxed_slice(),
                    declared_type: None,
                    standard_type: ColumnType::Integer,
                    collation: None,
                    affinity: Affinity::Integer,
                    not_null: ConflictAction::Abort,
                    size_estimate: 1,
                    default_index: None,
                    flags: ColumnFlags::default(),
                }
            })
            .collect();
        Table {
            name: name.into(),
            columns,
            indexes: Vec::new(),
            affinities: Vec::new(),
            checks_or_view_column_names: ExprList::default(),
            root: SchemaRoot::Page(2),
            flags: TableFlags::default(),
            integer_primary_key_column: None,
            non_virtual_columns: count as u16,
            row_estimate: 0,
            row_size_estimate: 0,
            key_conflict: ConflictAction::None,
            kind: TableKind::Ordinary {
                add_column_offset: 0,
                foreign_keys: Vec::new(),
                defaults: ExprList::default(),
            },
            triggers: Vec::new(),
            schema: SchemaId(0),
            column_hashes: [0; 16],
        }
    }

    fn source(id: u32, cursor: u32) -> SrcItem {
        SrcItem {
            table: Some(TableId(id)),
            cursor: Some(CursorId(cursor)),
            ..SrcItem::default()
        }
    }

    fn database(name: &[u8], schema: u32) -> Db {
        Db {
            schema_name: name.into(),
            btree: None,
            safety_level: 0,
            explicit_synchronous: false,
            schema: SchemaId(schema),
        }
    }

    fn atom(op: u8, name: &[u8]) -> Expr {
        expr_alloc(
            ExprOp::Token(op),
            Some(Token {
                bytes: name,
                offset: 13,
            }),
            false,
        )
        .unwrap()
    }

    fn id(name: &[u8]) -> Expr {
        atom(TK_ID, name)
    }

    fn binary(op: u8, left: Expr, right: Expr) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(op), ExprOrigin::Offset(13));
        expr.height = 1 + left.height.max(right.height);
        expr.left = Some(Box::new(left));
        expr.right = Some(Box::new(right));
        expr
    }

    fn list(items: impl IntoIterator<Item = Expr>) -> ExprList {
        let mut list = ExprList::default();
        for expr in items {
            expr_list_append(&mut list, expr).unwrap();
        }
        list
    }

    fn query(result: ExprList) -> Select {
        Select {
            result,
            flags: SelectFlags::EXPANDED,
            ..Select::default()
        }
    }

    fn subquery(select: Select) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(TK_SELECT), ExprOrigin::Offset(13));
        expr.arguments = ExprArguments::Select(Box::new(select));
        expr.flags
            .insert(ExprFlags::SUBQUERY.union(ExprFlags::X_IS_SELECT));
        expr
    }

    fn function(name: &[u8], args: ExprList) -> Expr {
        let mut expr = atom(TK_FUNCTION, name);
        expr.flags.remove(ExprFlags::LEAF);
        expr.arguments = ExprArguments::List(args);
        expr
    }

    fn function_def(
        name: &[u8],
        arity: i16,
        flags: u32,
        implementation: FunctionImplementation,
    ) -> Arc<FuncDef> {
        Arc::new(FuncDef {
            name: Arc::from(name),
            arity,
            encoding: Encoding::Utf8,
            flags,
            implementation,
            destructor: None,
        })
    }

    fn aggregate(window: bool) -> FunctionImplementation {
        FunctionImplementation::Aggregate {
            step: Arc::new(|_, _| {}),
            finalize: Arc::new(|_| {}),
            window: window.then(|| WindowCallbacks {
                value: Arc::new(|_| {}),
                inverse: Arc::new(|_, _| {}),
            }),
        }
    }

    fn rows_window() -> Window {
        Window {
            name: None,
            base: None,
            partition: ExprList::default(),
            order_by: ExprList::default(),
            frame: WindowFrame::Rows,
            start: FrameBound::Unbounded,
            end: FrameBound::Current,
            implicit_frame: false,
            exclude: FrameExclude::Unspecified,
            filter: None,
            function: None,
            owner: None,
            cursor: None,
            accumulator: None,
            result: None,
            app_cursor: None,
            app_register: None,
            partition_registers: None,
            buffer_columns: 0,
            argument_column: 0,
            one_register: None,
            start_rowid: None,
            end_rowid: None,
            defer_argument_evaluation: false,
        }
    }

    fn sum_window(owner: u32, window: Window) -> Expr {
        let mut expr = function(b"sum", list([expr_int32(1).unwrap()]));
        window_attach(&mut expr, ExprId(owner), window).unwrap();
        expr
    }

    fn run_select(services: &mut Services, host: &mut Host, select: &mut Select) -> DbResult<()> {
        with_compile(host, |compile| {
            Resolver::new(services, &mut ResolverScopes::default())
                .resolve_select_names(compile, select, None)
        })
    }

    #[test]
    fn using_resolves_join_direction_without_hiding_ordinary_ambiguity() {
        let mut services = Services {
            tables: vec![(table(b"a", 1), None), (table(b"b", 1), None)],
            ..Services::default()
        };
        let build = |join, using| {
            let mut select = query(list([id(b"x")]));
            let mut right = source(1, 2);
            right.join = join;
            if using {
                right.on_or_using = OnOrUsing::Using(IdList(vec![IdListItem {
                    name: b"x".as_slice().into(),
                }]));
            }
            select.source = SrcList(vec![source(0, 1), right]);
            select
        };

        let mut left = build(JoinType::LEFT, true);
        run_select(&mut services, &mut Host::default(), &mut left).unwrap();
        assert_eq!(left.result.0[0].expr.table_or_register, 1);
        assert_eq!(left.source.0[0].col_used, 1);
        let mut right = build(JoinType::RIGHT, true);
        run_select(&mut services, &mut Host::default(), &mut right).unwrap();
        assert_eq!(right.result.0[0].expr.table_or_register, 2);

        let mut full = build(JoinType::RIGHT.union(JoinType::LEFT), true);
        run_select(&mut services, &mut Host::default(), &mut full).unwrap();
        let expr = &full.result.0[0].expr;
        assert_eq!(token(expr).unwrap(), b"coalesce");
        assert_eq!(expr.affinity, Affinity::Defer);
        let ExprArguments::List(args) = &expr.arguments else {
            panic!("missing coalesce arguments")
        };
        assert_eq!(
            args.0
                .iter()
                .map(|item| item.expr.table_or_register)
                .collect::<Vec<_>>(),
            [1, 2]
        );
        assert!(args
            .0
            .iter()
            .all(|item| item.expr.flags.contains(ExprFlags::CAN_BE_NULL)));

        let error = run_select(
            &mut services,
            &mut Host::default(),
            &mut build(JoinType::INNER, false),
        )
        .unwrap_err();
        assert_eq!(error.message_bytes(), b"ambiguous column name: x");
    }

    #[test]
    fn full_join_read_uses_each_table_but_the_final_lookup_database() {
        let mut right_table = table(b"b", 1);
        right_table.schema = SchemaId(2);
        let mut services = Services {
            tables: vec![
                (table(b"a", 1), Some(DbId::MAIN)),
                (right_table, DbId::new(2)),
            ],
            ..Services::default()
        };
        let mut host = Host {
            db: vec![
                database(b"main", 0),
                database(b"temp", 1),
                database(b"aux", 2),
            ],
            read_replies: vec![AuthorizerDecision::Ignore, AuthorizerDecision::Allow],
            ..Host::default()
        };
        let mut select = query(list([id(b"x")]));
        let mut right = source(1, 2);
        right.join = JoinType::RIGHT.union(JoinType::LEFT);
        right.on_or_using = OnOrUsing::Using(IdList(vec![IdListItem {
            name: b"x".as_slice().into(),
        }]));
        select.source = SrcList(vec![source(0, 1), right]);
        run_select(&mut services, &mut host, &mut select).unwrap();

        assert_eq!(
            host.read_requests,
            [
                [b"a".to_vec(), b"x".to_vec(), b"aux".to_vec()],
                [b"b".to_vec(), b"x".to_vec(), b"aux".to_vec()]
            ]
        );
        let ExprArguments::List(args) = &select.result.0[0].expr.arguments else {
            panic!("missing coalesce arguments")
        };
        assert_eq!(args.0[0].expr.op, ExprOp::Token(TK_NULL));
        assert_eq!(args.0[1].expr.op, ExprOp::Column);
        assert_eq!(args.0[1].expr.table_or_register, 2);
    }

    #[test]
    fn where_alias_authorizes_its_copied_column_again() {
        let mut services = Services {
            tables: vec![(table(b"t", 1), Some(DbId::MAIN))],
            ..Services::default()
        };
        let mut host = Host {
            db: vec![database(b"main", 0)],
            tables: vec![table(b"t", 1)],
            read_replies: vec![AuthorizerDecision::Allow, AuthorizerDecision::Ignore],
            ..Host::default()
        };
        let mut select = query(list([id(b"x")]));
        select.result.0[0].name_kind = ExprNameKind::Name;
        select.result.0[0].name = Some(b"y".as_slice().into());
        select.source = SrcList(vec![source(0, 1)]);
        select.predicate = Some(id(b"y"));
        run_select(&mut services, &mut host, &mut select).unwrap();

        let read = [b"t".to_vec(), b"x".to_vec(), b"main".to_vec()];
        assert_eq!(host.read_requests, [read.clone(), read]);
        assert_eq!(select.result.0[0].expr.op, ExprOp::Column);
        assert_eq!(select.predicate.unwrap().op, ExprOp::Token(TK_NULL));
    }

    #[test]
    fn qualified_and_implicit_rowid_bind_with_distinct_usage_tracking() {
        let mut descriptor = table(b"t", 65);
        descriptor.integer_primary_key_column = Some(0);
        descriptor.flags.insert(TableFlags::HAS_VIRTUAL);
        descriptor.columns[64].flags.insert(ColumnFlags::VIRTUAL);
        let mut services = Services {
            tables: vec![(descriptor, Some(DbId::MAIN))],
            ..Services::default()
        };
        let mut host = Host {
            db: vec![Db {
                schema_name: b"renamed".as_slice().into(),
                btree: None,
                safety_level: 0,
                explicit_synchronous: false,
                schema: SchemaId(0),
            }],
            ..Host::default()
        };
        let mut select = query(list([
            binary(TK_DOT, id(b"main"), binary(TK_DOT, id(b"alias"), id(b"X"))),
            id(b"_rowid_"),
            id(b"c64"),
        ]));
        select.source = SrcList(vec![SrcItem {
            alias: Some(b"alias".as_slice().into()),
            ..source(0, 3)
        }]);
        run_select(&mut services, &mut host, &mut select).unwrap();
        assert_eq!(select.result.0[0].expr.column_or_variable, XN_ROWID);
        assert_eq!(select.result.0[1].expr.affinity, Affinity::Integer);
        assert_eq!(select.result.0[2].expr.column_or_variable, 64);
        assert_eq!(select.source.0[0].col_used, Bitmask::MAX);
        assert!(select.source.0[0].rowid_used);

        let mut nested = list([expr_int32(0).unwrap()]);
        let item = &mut nested.0[0];
        item.name = Some(b"main.tbl._rowid_".as_slice().into());
        item.name_kind = ExprNameKind::Rowid;
        assert_eq!(
            match_e_name(item, Some(b"MAIN"), Some(b"TBL"), Some(b"oid"), true),
            Some(ExprNameMatch::ImplicitRowid)
        );
        assert_eq!(match_e_name(item, None, None, Some(b"oid"), false), None);
        assert_eq!(match_e_name(item, None, None, Some(b"id"), true), None);

        with_compile(&mut host, |compile| {
            let mut sources = SrcList(vec![source(0, 3)]);
            let column = create_column_expr(compile, &services, &mut sources, 0, 0).unwrap();
            assert_eq!(column.column_or_variable, XN_ROWID);
            assert_eq!(sources.0[0].col_used, 0);
            create_column_expr(compile, &services, &mut sources, 0, 64).unwrap();
            assert_eq!(sources.0[0].col_used, Bitmask::MAX);
        });
    }

    #[test]
    fn nested_from_resolves_original_names_and_retains_used_result_slots() {
        let mut descriptor = table(b"nested", 2);
        descriptor
            .flags
            .insert(TableFlags::EPHEMERAL.union(TableFlags::NO_VISIBLE_ROWID));
        let mut services = Services {
            tables: vec![(descriptor, None)],
            ..Services::default()
        };
        let mut inner = query(list([expr_int32(0).unwrap(), expr_int32(1).unwrap()]));
        inner.flags.insert(SelectFlags::NESTED_FROM);
        inner.result.0[0].name = Some(b"main.t.x".as_slice().into());
        inner.result.0[0].name_kind = ExprNameKind::Table;
        inner.result.0[1].name = Some(b"main.t._rowid_".as_slice().into());
        inner.result.0[1].name_kind = ExprNameKind::Rowid;
        let mut outer = query(list([
            binary(TK_DOT, id(b"t"), id(b"X")),
            binary(TK_DOT, id(b"t"), id(b"oid")),
        ]));
        outer.source = SrcList(vec![SrcItem {
            binding: SourceBinding::Subquery(Subquery {
                select: Box::new(inner),
                materialize_entry: None,
                return_register: None,
                result_register: None,
            }),
            ..source(0, 2)
        }]);
        run_select(&mut services, &mut Host::default(), &mut outer).unwrap();
        assert_eq!(outer.result.0[0].expr.column_or_variable, 0);
        assert_eq!(outer.result.0[1].expr.column_or_variable, 1);
        assert_eq!(outer.result.0[1].expr.affinity, Affinity::Integer);
        assert_eq!(outer.source.0[0].col_used, 3);
        let SourceBinding::Subquery(sub) = &outer.source.0[0].binding else {
            panic!("missing nested FROM")
        };
        assert!(sub.select.result.0.iter().all(|item| item.used));
    }

    #[test]
    fn compound_order_probes_each_arm_and_preserves_explicit_collation() {
        let mut host = Host::default();
        let mut services = Services {
            tables: vec![(table(b"a", 1), None), (table(b"b", 2), None)],
            ..Services::default()
        };
        let mut left = query(list([id(b"x"), expr_int32(8).unwrap()]));
        left.source = SrcList(vec![source(0, 1)]);
        let mut right = query(list([id(b"c1"), id(b"x")]));
        right.source = SrcList(vec![source(1, 2)]);
        right.compound_op = Some(CompoundOp::UnionAll);
        right.prior = Some(Box::new(left));
        let mut collated = atom(TK_COLLATE, b"nocase");
        collated.flags = ExprFlags::SKIP.union(ExprFlags::COLLATE);
        collated.left = Some(Box::new(id(b"c1")));
        right.order_by = list([collated, expr_int32(2).unwrap()]);
        run_select(&mut services, &mut host, &mut right).unwrap();
        assert_eq!(result_reference(&right.order_by.0[0]), 1);
        assert_eq!(result_reference(&right.order_by.0[1]), 2);
        let sort = &right.order_by.0[0].expr;
        assert_eq!(token(sort).unwrap(), b"nocase");
        assert!(matches!(
            sort.left.as_ref().unwrap().literal,
            ExprLiteral::Integer(1)
        ));
        assert!(
            host.offsets.is_empty(),
            "a failed probe must not publish a diagnostic"
        );

        let mut bad = query(list([expr_int32(0).unwrap()]));
        bad.order_by = list([expr_int32(2).unwrap()]);
        let error = run_select(&mut services, &mut host, &mut bad).unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"1st ORDER BY term out of range - should be between 1 and 1"
        );
    }

    #[test]
    fn select_alias_precedence_differs_between_order_and_group() {
        let mut services = Services {
            tables: vec![(table(b"a", 2), None)],
            ..Services::default()
        };
        let mut select = query(list([id(b"c1")]));
        select.result.0[0].name = Some(b"x".as_slice().into());
        select.source = SrcList(vec![source(0, 4)]);
        select.order_by = list([id(b"x")]);
        select.group_by = list([id(b"x")]);
        run_select(&mut services, &mut Host::default(), &mut select).unwrap();
        assert_eq!(select.order_by.0[0].expr.column_or_variable, 1);
        assert_eq!(select.group_by.0[0].expr.column_or_variable, 0);
        assert_eq!(result_reference(&select.order_by.0[0]), 1);
        assert_eq!(result_reference(&select.group_by.0[0]), 0);
    }

    #[test]
    fn outer_aggregate_and_null_reduction_track_correlation() {
        let mut services = Services {
            tables: vec![(table(b"t", 1), None)],
            ..Services::default()
        };
        let mut host = Host {
            functions: vec![function_def(b"sum", 1, 0, aggregate(false))],
            ..Host::default()
        };
        let mut outer = query(list([subquery(query(list([function(
            b"sum",
            list([id(b"x")]),
        )])))]));
        outer.source = SrcList(vec![source(0, 4)]);
        run_select(&mut services, &mut host, &mut outer).unwrap();
        assert!(outer.flags.contains(SelectFlags::AGGREGATE));
        let ExprArguments::Select(inner) = &outer.result.0[0].expr.arguments else {
            panic!("missing subquery")
        };
        assert!(!inner.flags.contains(SelectFlags::AGGREGATE));
        assert!(inner.flags.contains(SelectFlags::CORRELATED));
        assert_eq!(inner.result.0[0].expr.op, ExprOp::Token(TK_AGG_FUNCTION));
        assert_eq!(inner.result.0[0].expr.op2, 1);

        let mut test = Expr::new(ExprOp::Token(TK_ISNULL), ExprOrigin::Offset(0));
        test.left = Some(Box::new(id(b"x")));
        let mut inner = query(list([expr_int32(0).unwrap()]));
        inner.predicate = Some(test);
        let mut outer = query(list([expr_int32(1).unwrap()]));
        outer.source = SrcList(vec![source(0, 4)]);
        outer.predicate = Some(subquery(inner));
        run_select(&mut services, &mut host, &mut outer).unwrap();
        let ExprArguments::Select(inner) = &outer.predicate.as_ref().unwrap().arguments else {
            panic!("missing subquery")
        };
        assert!(!inner.flags.contains(SelectFlags::CORRELATED));
        assert!(matches!(
            inner.predicate.as_ref().unwrap().literal,
            ExprLiteral::Integer(0)
        ));
    }

    #[test]
    fn self_references_and_quoted_fallback_follow_prepare_context() {
        let mut services = Services {
            tables: vec![(table(b"t", 1), None)],
            ..Services::default()
        };
        let mut host = Host {
            flags: ConnectionFlags::DQS_DML,
            ..Host::default()
        };
        with_compile(&mut host, |compile| {
            let mut scopes = ResolverScopes::default();
            let context = scopes.push(NameContext::new(None, None)).unwrap();
            let mut resolver = Resolver::new(&mut services, &mut scopes);
            let mut dqs = id(b"\xff");
            dqs.flags
                .insert(ExprFlags::QUOTED.union(ExprFlags::DBL_QUOTED));
            resolver
                .resolve_expr_names(compile, context, &mut dqs)
                .unwrap();
            assert_eq!(dqs.op, ExprOp::Token(TK_STRING));
            assert_eq!(token(&dqs).unwrap(), b"\xff");
            let mut check = binary(TK_DOT, id(b"ignored"), binary(TK_DOT, id(b"t"), id(b"x")));
            resolver
                .resolve_self_reference(
                    compile,
                    Some(TableId(0)),
                    NameFlags::IS_CHECK,
                    Some(&mut check),
                    None,
                )
                .unwrap();
            assert_eq!(check.op, ExprOp::Column);
            assert_eq!(check.table_or_register, -1);
            let mut var = atom(TK_VARIABLE, b"?");
            let error = resolver
                .resolve_self_reference(
                    compile,
                    Some(TableId(0)),
                    NameFlags::GEN_COL,
                    Some(&mut var),
                    None,
                )
                .unwrap_err();
            assert_eq!(
                error.message_bytes(),
                b"parameters prohibited in generated columns"
            );
            assert_eq!(var.op, ExprOp::Token(TK_NULL));
        });
        assert_eq!(host.offsets.len(), 1);
    }

    #[test]
    fn index_expression_restrictions_do_not_mask_later_diagnostics() {
        let mut services = Services {
            tables: vec![(table(b"t", 1), Some(DbId::MAIN))],
            ..Services::default()
        };
        let mut host = Host {
            functions: vec![function_def(b"sum", 1, 0, aggregate(true))],
            ..Host::default()
        };
        let sum = |arg| {
            let mut expr = function(b"sum", list([arg]));
            expr.origin = ExprOrigin::Offset(13);
            expr
        };
        let mut missing_arg = id(b"missing");
        missing_arg.origin = ExprOrigin::Offset(17);
        for (mut expr, message, offset) in [
            (
                sum(id(b"x")),
                b"misuse of aggregate function sum()".as_slice(),
                13,
            ),
            (
                binary(TK_DOT, id(b"t"), id(b"missing")),
                b"no such column: t.missing".as_slice(),
                13,
            ),
            (sum(missing_arg), b"no such column: missing".as_slice(), 17),
        ] {
            host.offsets.clear();
            let error = with_compile(&mut host, |compile| {
                Resolver::new(&mut services, &mut ResolverScopes::default()).resolve_self_reference(
                    compile,
                    Some(TableId(0)),
                    NameFlags::IDX_EXPR,
                    Some(&mut expr),
                    None,
                )
            })
            .unwrap_err();
            assert_eq!(error.message_bytes(), message);
            assert_eq!(host.offsets.first(), Some(&ExprOrigin::Offset(13)));
            assert_eq!(host.offsets.last(), Some(&ExprOrigin::Offset(offset)));
            assert!(host.offsets.len() >= 2);
        }
    }

    #[test]
    fn only_single_expression_resolution_honors_no_select() {
        let select = || subquery(query(list([id(b"true")])));
        with_compile(&mut Host::default(), |compile| {
            let mut services = Services::default();
            let mut scopes = ResolverScopes::default();
            let mut context = NameContext::new(None, None);
            context.flags.insert(NameFlags::NO_SELECT);
            let context = scopes.push(context).unwrap();
            let mut resolver = Resolver::new(&mut services, &mut scopes);

            let mut single = select();
            resolver
                .resolve_expr_names(compile, context, &mut single)
                .unwrap();
            let ExprArguments::Select(single) = &single.arguments else {
                panic!("missing subquery")
            };
            assert!(!single.flags.contains(SelectFlags::RESOLVED));
            assert_eq!(single.result.0[0].expr.op, ExprOp::Token(TK_ID));

            let mut items = list([select()]);
            resolver
                .resolve_expr_list_names(compile, context, &mut items)
                .unwrap();
            let ExprArguments::Select(inner) = &items.0[0].expr.arguments else {
                panic!("missing list subquery")
            };
            assert!(inner.flags.contains(SelectFlags::RESOLVED));
            assert_eq!(inner.result.0[0].expr.op, ExprOp::Token(TK_TRUEFALSE));
        });
    }

    #[test]
    fn function_flags_validate_probability_arity_subtypes_and_authorization() {
        let mut services = Services::default();
        let scalar = || FunctionImplementation::Scalar(Arc::new(|_, _| {}));
        let mut host = Host {
            functions: vec![
                function_def(
                    b"likelihood",
                    2,
                    SQLITE_FUNC_UNLIKELY | SQLITE_FUNC_CONSTANT,
                    scalar(),
                ),
                function_def(b"subtype_reader", 1, SQLITE_SUBTYPE, scalar()),
            ],
            ..Host::default()
        };
        let mut inner = query(list([expr_int32(1).unwrap()]));
        inner.flags = SelectFlags::default();
        let mut select = query(list([
            function(
                b"likelihood",
                list([expr_int32(1).unwrap(), atom(TK_FLOAT, b"0.99999999")]),
            ),
            function(b"subtype_reader", list([subquery(inner)])),
        ]));
        run_select(&mut services, &mut host, &mut select).unwrap();
        assert_eq!(select.result.0[0].expr.table_or_register, 134_217_726);
        let ExprArguments::List(args) = &select.result.0[1].expr.arguments else {
            panic!("missing arguments")
        };
        let ExprArguments::Select(inner) = &args.0[0].expr.arguments else {
            panic!("missing subquery")
        };
        assert!(inner.flags.contains(SelectFlags::HAS_TYPE_INFO));
        assert!(inner.result.0[0]
            .expr
            .flags
            .contains(ExprFlags::SUBTYPE_ARG));

        let mut wrong = query(list([function(
            b"likelihood",
            list([expr_int32(1).unwrap()]),
        )]));
        assert_eq!(
            run_select(&mut services, &mut host, &mut wrong)
                .unwrap_err()
                .message_bytes(),
            b"wrong number of arguments to function likelihood()"
        );
        let mut integer = query(list([function(
            b"likelihood",
            list([expr_int32(0).unwrap(), expr_int32(1).unwrap()]),
        )]));
        assert_eq!(
            run_select(&mut services, &mut host, &mut integer)
                .unwrap_err()
                .message_bytes(),
            b"second argument to likelihood() must be a constant between 0.0 and 1.0"
        );
        host.authorize_function = Some(AuthorizerDecision::Ignore);
        let mut ignored = query(list([function(b"subtype_reader", list([id(b"unknown")]))]));
        run_select(&mut services, &mut host, &mut ignored).unwrap();
        assert_eq!(ignored.result.0[0].expr.op, ExprOp::Token(TK_NULL));
    }

    fn scalar_function(name: &[u8], arity: i16) -> Arc<FuncDef> {
        function_def(
            name,
            arity,
            0,
            FunctionImplementation::Scalar(Arc::new(|_, _| {})),
        )
    }

    #[test]
    fn latched_error_stops_at_an_ordinary_expression_callback() {
        let mut host = Host {
            functions: vec![scalar_function(b"coalesce", -1)],
            ..Host::default()
        };
        let mut services = Services::default();
        let mut select = query(list([function(
            b"coalesce",
            list([
                function(b"absent_fn", ExprList::default()),
                binary(
                    TK_PLUS,
                    expr_int32(1).unwrap(),
                    function(b"another_absent_fn", ExprList::default()),
                ),
            ]),
        )]));
        let error = run_select(&mut services, &mut host, &mut select).unwrap_err();
        assert_eq!(error.message_bytes(), b"no such function: absent_fn");

        let mut expr = subquery(query(list([expr_int32(1).unwrap()])));
        expr.op = ExprOp::Token(TK_IN);
        expr.left = Some(Box::new(id(b"missing")));
        host.offsets.clear();
        let error = with_compile(&mut host, |compile| {
            Resolver::new(&mut services, &mut ResolverScopes::default()).resolve_self_reference(
                compile,
                None,
                NameFlags::IDX_EXPR,
                Some(&mut expr),
                None,
            )
        })
        .unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"subqueries prohibited in index expressions"
        );
        assert_eq!(host.offsets, [ExprOrigin::Offset(13)]);
    }

    #[test]
    fn authorizer_denial_prunes_only_the_denied_call() {
        let mut host = Host {
            functions: vec![
                scalar_function(b"coalesce", -1),
                scalar_function(b"abs", 1),
                scalar_function(b"length", 1),
            ],
            deny_function: Some(b"abs"),
            ..Host::default()
        };
        let mut select = query(list([function(
            b"coalesce",
            list([
                function(b"abs", list([expr_int32(1).unwrap()])),
                function(b"length", list([atom(TK_STRING, b"'x'")])),
            ]),
        )]));
        let error = run_select(&mut Services::default(), &mut host, &mut select).unwrap_err();
        assert_eq!(
            error,
            DbError::new(ResultCode::ERROR, "not authorized to use function: abs")
        );
        assert_eq!(
            host.function_requests,
            [b"coalesce".as_slice(), b"abs", b"length"]
        );
        let ExprArguments::List(args) = &select.result.0[0].expr.arguments else {
            panic!("expected coalesce arguments");
        };
        assert_eq!(args.0[0].expr.op, ExprOp::Token(TK_NULL));
    }

    #[test]
    fn null_test_keeps_operand_diagnostics_without_aborting_sibling_arguments() {
        for op in [TK_ISNULL, TK_NOTNULL] {
            let mut host = Host {
                functions: vec![scalar_function(b"coalesce", -1), scalar_function(b"abs", 1)],
                authorize_function: Some(AuthorizerDecision::Allow),
                ..Host::default()
            };
            let mut test = Expr::new(ExprOp::Token(op), ExprOrigin::Offset(13));
            test.left = Some(Box::new(id(b"missing")));
            let mut select = query(list([function(
                b"coalesce",
                list([test, function(b"abs", list([expr_int32(1).unwrap()]))]),
            )]));
            let error = run_select(&mut Services::default(), &mut host, &mut select).unwrap_err();
            assert_eq!(error.message_bytes(), b"no such column: missing");
            assert_eq!(host.function_requests, [b"coalesce".as_slice(), b"abs"]);

            let mut descriptor = table(b"t", 1);
            descriptor.columns[0].not_null = ConflictAction::Abort;
            let mut services = Services {
                tables: vec![(descriptor, Some(DbId::MAIN))],
                ..Services::default()
            };
            let mut host = Host {
                db: vec![database(b"main", 0)],
                tables: vec![table(b"t", 1)],
                read_replies: vec![AuthorizerDecision::Deny],
                ..Host::default()
            };
            let mut select = query(list([expr_int32(1).unwrap()]));
            select.source = SrcList(vec![source(0, 1)]);
            let mut test = Expr::new(ExprOp::Token(op), ExprOrigin::Offset(13));
            test.left = Some(Box::new(id(b"x")));
            select.predicate = Some(test);
            let error = run_select(&mut services, &mut host, &mut select).unwrap_err();
            assert_eq!(error.message_bytes(), b"access to t.x is prohibited");
            assert_eq!(select.predicate.unwrap().op, ExprOp::Token(op));
        }
    }

    #[test]
    fn invalid_window_filter_still_resolves_its_expression() {
        let mut host = Host {
            functions: vec![function_def(
                b"row_number",
                0,
                SQLITE_FUNC_WINDOW,
                aggregate(true),
            )],
            ..Host::default()
        };
        let mut window = rows_window();
        window.filter = Some(Box::new(id(b"missing")));
        let mut expr = function(b"row_number", ExprList::default());
        window_attach(&mut expr, ExprId(1), window).unwrap();
        let mut select = query(list([expr]));
        with_compile(&mut host, |compile| {
            let error = Resolver::new(&mut Services::default(), &mut ResolverScopes::default())
                .resolve_select_names(compile, &mut select, None)
                .unwrap_err();
            assert_eq!(compile.parse_error_count().unwrap(), 2);
            assert_eq!(error.message_bytes(), b"no such column: missing");
        });
    }

    #[test]
    fn aggregate_and_window_children_start_independent_walks() {
        let mut host = Host {
            functions: vec![
                function_def(b"sum", 1, 0, aggregate(true)),
                scalar_function(b"abs", 1),
                scalar_function(b"sign", 1),
            ],
            authorize_function: Some(AuthorizerDecision::Allow),
            ..Host::default()
        };
        let mut sum = function(b"sum", list([id(b"missing")]));
        let mut order = Expr::new(ExprOp::Token(TK_ORDER), ExprOrigin::Offset(13));
        order.arguments =
            ExprArguments::List(list([function(b"abs", list([expr_int32(1).unwrap()]))]));
        sum.left = Some(Box::new(order));
        let error =
            run_select(&mut Services::default(), &mut host, &mut query(list([sum]))).unwrap_err();
        assert_eq!(error.message_bytes(), b"no such column: missing");
        assert_eq!(host.function_requests, [b"sum".as_slice(), b"abs"]);

        host.function_requests.clear();
        let mut window = rows_window();
        window.partition = list([id(b"missing")]);
        window.order_by = list([function(b"abs", list([expr_int32(1).unwrap()]))]);
        window.filter = Some(Box::new(function(b"sign", list([expr_int32(1).unwrap()]))));
        let mut select = query(list([sum_window(1, window)]));
        let error = run_select(&mut Services::default(), &mut host, &mut select).unwrap_err();
        assert_eq!(error.message_bytes(), b"no such column: missing");
        assert_eq!(host.function_requests, [b"sum".as_slice(), b"abs", b"sign"]);
    }

    #[test]
    fn window_keeps_its_overload_when_argument_xconnect_registers_a_better_match() {
        for snapshot_function_id in [false, true] {
            let vtab = || {
                let mut descriptor = table(b"overload_registrar", 1);
                descriptor.kind = TableKind::Virtual {
                    arguments: vec![b"overload_registrar".as_slice().into()],
                };
                descriptor
            };
            let mut host = Host {
                db: vec![database(b"main", 0)],
                tables: vec![vtab()],
                functions: vec![function_def(b"sum", -1, 0, aggregate(true))],
                function_on_connect: Some(scalar_function(b"sum", 1)),
                snapshot_function_id,
                ..Host::default()
            };
            host.schema
                .tables
                .insert(b"overload_registrar".as_slice().into(), Some(TableId(0)))
                .unwrap();
            let mut services = Services {
                tables: vec![(vtab(), Some(DbId::MAIN))],
                ..Services::default()
            };
            let sub = Select {
                source: SrcList(vec![SrcItem {
                    name: Some(b"overload_registrar".as_slice().into()),
                    ..SrcItem::default()
                }]),
                result: list([expr_int32(1).unwrap()]),
                ..Select::default()
            };
            let mut expr = sum_window(1, rows_window());
            expr.arguments = ExprArguments::List(list([subquery(sub)]));
            let mut select = query(list([expr]));
            run_select(&mut services, &mut host, &mut select).unwrap();
            assert!(host.function_on_connect.is_none());
            assert_eq!(host.function_lookups.get(), 1);
            assert_eq!(host.function_id_requests.get(), 1);
            let ExprDetail::Window(window) = &select.result.0[0].expr.detail else {
                panic!("missing resolved window");
            };
            assert_eq!(window.function, Some(FunctionId(0)));
            assert_eq!(services.remembered_window, Some((FunctionId(0), -1)));
        }
    }

    #[test]
    fn external_windows_inherit_definitions_and_link_to_the_owner() {
        for named in [false, true] {
            let select_id = SelectId(7);
            let mut window = rows_window();
            let mut definition = rows_window();
            if named {
                window.frame = WindowFrame::None;
                window.name = Some(b"w".as_slice().into());
                definition.name = Some(b"W".as_slice().into());
                definition.partition = list([id(b"true")]);
            }
            let mut services = Services {
                external_select: Some(Select {
                    id: Some(select_id),
                    window_defs: vec![definition],
                    ..Select::default()
                }),
                ..Services::default()
            };
            let zero_arg = function_def(b"sum", 0, 0, aggregate(true));
            let mut one_arg = function_def(b"sum", 1, 0, aggregate(true));
            Arc::get_mut(&mut one_arg).unwrap().name = Arc::clone(&zero_arg.name);
            let mut host = Host {
                functions: vec![zero_arg, one_arg],
                ..Host::default()
            };
            let mut expr = sum_window(4, window);
            let mut scopes = ResolverScopes::default();
            let mut context = NameContext::new(None, None);
            context.flags = NameFlags::ALLOW_AGG.union(NameFlags::ALLOW_WIN);
            context.window_select = Some(select_id);
            let context = scopes.push(context).unwrap();
            with_compile(&mut host, |compile| {
                Resolver::new(&mut services, &mut scopes)
                    .resolve_expr_names(compile, context, &mut expr)
                    .unwrap();
            });

            assert!(expr.flags.contains(ExprFlags::WIN));
            assert!(scopes.context(context).flags.contains(NameFlags::HAS_WIN));
            let ExprDetail::Window(window) = &expr.detail else {
                panic!("missing resolved window")
            };
            assert_eq!(window.function, Some(FunctionId(1)));
            assert_eq!(window.frame, WindowFrame::Rows);
            if named {
                assert_eq!(window.partition.0[0].expr.op, ExprOp::Token(TK_TRUEFALSE));
            }
            assert_eq!(services.external_select.unwrap().window_exprs, [ExprId(4)]);
            assert_eq!(host.function_id_requests.get(), 1);
        }
    }

    #[test]
    fn unauthorized_and_misplaced_windows_never_request_function_identity() {
        for (decision, allow_window) in [
            (AuthorizerDecision::Ignore, true),
            (AuthorizerDecision::Deny, true),
            (AuthorizerDecision::Allow, false),
        ] {
            let mut host = Host {
                functions: vec![function_def(b"sum", 1, 0, aggregate(true))],
                authorize_function: Some(decision),
                fail_function_id: true,
                ..Host::default()
            };
            let mut expr = sum_window(1, rows_window());
            let result = with_compile(&mut host, |compile| {
                let mut services = Services::default();
                let mut scopes = ResolverScopes::default();
                let mut context = NameContext::new(None, None);
                context.flags = NameFlags::ALLOW_AGG;
                if allow_window {
                    context.flags.insert(NameFlags::ALLOW_WIN);
                }
                let context = scopes.push(context).unwrap();
                Resolver::new(&mut services, &mut scopes)
                    .resolve_expr_names(compile, context, &mut expr)
            });
            match decision {
                AuthorizerDecision::Ignore => {
                    result.unwrap();
                    assert_eq!(expr.op, ExprOp::Token(TK_NULL));
                }
                AuthorizerDecision::Deny => assert_eq!(
                    result.unwrap_err().message_bytes(),
                    b"not authorized to use function: sum"
                ),
                AuthorizerDecision::Allow => assert_eq!(
                    result.unwrap_err().message_bytes(),
                    b"misuse of window function sum()"
                ),
            }
            assert_eq!(host.function_requests, [b"sum".to_vec()]);
            assert_eq!(host.function_lookups.get(), 1);
            assert_eq!(host.function_id_requests.get(), 0);
        }
    }

    #[test]
    fn order_deduplicates_a_window_owner_and_vector_misuse_has_an_offset() {
        let mut services = Services {
            next_owner: 20,
            ..Services::default()
        };
        let mut host = Host {
            functions: vec![function_def(b"sum", 1, 0, aggregate(true))],
            ..Host::default()
        };
        let mut select = query(list([sum_window(1, rows_window())]));
        select.order_by = list([sum_window(2, rows_window())]);
        run_select(&mut services, &mut host, &mut select).unwrap();
        assert_eq!(select.window_exprs, [ExprId(1)]);
        assert_eq!(result_reference(&select.order_by.0[0]), 1);

        let mut vector = Expr::new(ExprOp::Token(TK_VECTOR), ExprOrigin::Offset(0));
        vector.arguments =
            ExprArguments::List(list([expr_int32(0).unwrap(), expr_int32(1).unwrap()]));
        let mut invalid = query(list([binary(TK_EQ, vector, expr_int32(1).unwrap())]));
        let error = run_select(&mut services, &mut host, &mut invalid).unwrap_err();
        assert_eq!(error.message_bytes(), b"row value misused");
        assert_eq!(host.offsets, [ExprOrigin::Offset(13)]);
    }

    #[test]
    fn trigger_old_and_new_columns_keep_affinity_and_mark_separate_masks() {
        let mut descriptor = table(b"t", 33);
        descriptor.integer_primary_key_column = Some(0);
        let mut services = Services {
            tables: vec![(descriptor, None)],
            ..Services::default()
        };
        with_compile(&mut Host::default(), |compile| {
            compile
                .with_parse(|parse| {
                    parse.trigger_op = Some(TriggerOp::Update);
                    Ok(())
                })
                .unwrap();
            let mut scopes = ResolverScopes::default();
            let context = scopes.push(NameContext::new(None, None)).unwrap();
            let mut list = list([
                binary(TK_DOT, id(b"old"), id(b"x")),
                binary(TK_DOT, id(b"old"), id(b"c1")),
                binary(TK_DOT, id(b"new"), id(b"c32")),
                binary(TK_DOT, id(b"new"), id(b"c1")),
            ]);
            list.0[0].expr.affinity = Affinity::Text;
            list.0[1].expr.affinity = Affinity::Text;
            list.0[2].expr.affinity = Affinity::Real;
            let mut resolver = Resolver::new(&mut services, &mut scopes);
            compile
                .with_trigger_table(TableId(0), |compile| {
                    resolver.resolve_expr_list_names(compile, context, &mut list)
                })
                .unwrap();
            for (item, affinity) in list.0.iter().zip([
                Affinity::Integer,
                Affinity::Text,
                Affinity::Real,
                Affinity::None,
            ]) {
                assert_eq!(item.expr.op, ExprOp::Token(TK_TRIGGER));
                assert_eq!(item.expr.affinity, affinity);
                assert_eq!(item.expr.height, 1);
            }
            compile
                .with_parse(|parse| {
                    assert_eq!(parse.old_column_mask, 2);
                    assert_eq!(parse.new_column_mask, u32::MAX);
                    Ok(())
                })
                .unwrap();
        });
    }
}
