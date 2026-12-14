//! SELECT preparation and the aggregate lowering passes shared by SELECT plans.

use std::{collections::HashMap, mem, num::NonZeroU32, sync::Arc};

use core::sqliteint::{
    Affinity, AggInfo, AggInfoId, AggregateAnalysisMode, Bitmask, ColumnFlags, CompoundOp,
    ConnectionFlags, CteUse, CursorId, DbError, DbId, DbResult, DistinctMode, Encoding, Expr,
    ExprArguments, ExprCodeListFlags, ExprDetail, ExprFlags, ExprList, ExprListItem, ExprListRef,
    ExprLiteral, ExprNameKind, ExprOp, ExprOrigin, FuncDef, JoinType, KeyCollation,
    KeyField, KeyInfo, Materialization, NameContextId, OnOrUsing, Optimization, Parse, ParseMode, Pc,
    PrepareFlags, Register, ResolverScopes, ResultCode, Select, SelectFlags, SelectId,
    SourceArguments, SourceBinding, SrcItem, SrcList, Subquery, Table, TableFlags, TableId,
    VtabRisk, WalkControl, Walker, With, BMS, OPFLAG_USESEEKRESULT, SQLITE_FUNC_NEEDCOLL,
    SQLITE_NULLEQ,
};
use syntax::parse::{
    TK_AGG_COLUMN, TK_AGG_FUNCTION, TK_AND, TK_ASTERISK, TK_COLUMN, TK_DOT, TK_EXISTS, TK_FUNCTION,
    TK_ID, TK_IF_NULL_ROW, TK_INTEGER, TK_ORDER, TK_PLUS, TK_SELECT,
};
use vm::{
    Instruction, Label, Opcode, Operand,
    Operand::{Address, Cursor, Int, Register as Reg},
    P4,
};

use crate::{
    auth::record_error,
    build::sources_txn::subquery_detach,
    expr::{
        ast_affinity::key_collation,
        emit::{ExprCodeState, ExprEmitServices, ExprEmitter},
        matching_aggregates::{
            expr_analyze_agg_list, expr_analyze_aggregates, get_temp_range, get_temp_reg,
            release_temp_range, release_temp_reg, AggregateAst, AggregateScope,
        },
    },
    spine::CompileContext,
    walker::{
        select_walk_noop, set_window_defn_exit, walk_expr, walk_expr_list, walk_expr_nn,
        walk_select, walk_select_expr, walk_select_from,
    },
};

const ONE: NonZeroU32 = NonZeroU32::MIN;
const COLUMN_LIMIT: usize = 2;
const EXPR_DEPTH_LIMIT: usize = 3;
const ON: ExprFlags = ExprFlags::INNER_ON.union(ExprFlags::OUTER_ON);

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn error(message: impl Into<std::borrow::Cow<'static, str>>) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn named_error(prefix: &[u8], name: &[u8], suffix: &[u8]) -> DbError {
    let mut message = Vec::new();
    if let Err(error) = message.try_reserve_exact(prefix.len() + name.len() + suffix.len()) {
        return error.into();
    }
    message.extend_from_slice(prefix);
    message.extend_from_slice(name);
    message.extend_from_slice(suffix);
    DbError::from_bytes(ResultCode::ERROR, message)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy.into_boxed_slice())
}

fn dotted(parts: &[&[u8]]) -> DbResult<Box<[u8]>> {
    let len = parts
        .iter()
        .try_fold(parts.len().saturating_sub(1), |sum, part| {
            sum.checked_add(part.len())
                .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "result column name is too long"))
        })?;
    let mut name = Vec::new();
    name.try_reserve_exact(len)?;
    for (i, part) in parts.iter().enumerate() {
        if i != 0 {
            name.push(b'.');
        }
        name.extend_from_slice(part);
    }
    Ok(name.into_boxed_slice())
}

fn opcode(expr: &Expr) -> u8 {
    match expr.op {
        ExprOp::Token(op) => op,
        ExprOp::Column => TK_COLUMN,
        _ => 0,
    }
}

fn token(expr: &Expr) -> Option<&[u8]> {
    match &expr.literal {
        ExprLiteral::Token(bytes) => Some(bytes),
        _ => None,
    }
}

fn term(op: u8) -> Expr {
    Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0))
}

fn integer(value: u32) -> Expr {
    let mut expr = term(TK_INTEGER);
    expr.literal = ExprLiteral::Integer(value);
    expr.aggregate_index = -1;
    expr.flags = ExprFlags::INT_VALUE
        .union(ExprFlags::LEAF)
        .union(if value == 0 {
            ExprFlags::IS_FALSE
        } else {
            ExprFlags::IS_TRUE
        });
    expr
}

fn binary(op: u8, left: Expr, right: Expr) -> Expr {
    let mut expr = term(op);
    expr.height = left.height.max(right.height).saturating_add(1);
    expr.flags = ExprFlags(left.flags.union(right.flags).0 & ExprFlags::PROPAGATE.0);
    expr.left = Some(Box::new(left));
    expr.right = Some(Box::new(right));
    expr
}

fn check_height(expr: Expr, limit: i32) -> DbResult<Expr> {
    if expr.height > limit {
        Err(error(format!(
            "Expression tree is too large (maximum depth {limit})"
        )))
    } else {
        Ok(expr)
    }
}

fn select_expression_height(select: &Select) -> i32 {
    std::iter::successors(Some(select), |term| term.prior.as_deref())
        .flat_map(|term| {
            [&term.predicate, &term.having, &term.limit]
                .into_iter()
                .flatten()
                .chain(
                    [&term.result, &term.group_by, &term.order_by]
                        .into_iter()
                        .flat_map(|list| list.0.iter().map(|item| &item.expr)),
                )
        })
        .map(|expr| expr.height)
        .max()
        .unwrap_or(0)
}

fn result_item(expr: Expr, name: Option<Box<[u8]>>, name_kind: ExprNameKind) -> ExprListItem {
    ExprListItem {
        expr,
        name,
        name_kind,
        sort_flags: Default::default(),
        done: false,
        reusable: false,
        sorter_ref: false,
        explicit_nulls_order: false,
        used: false,
        using_term: false,
        star_name: false,
        no_expand: false,
        reference: ExprListRef::OrderBy {
            result_column: 0,
            alias: 0,
        },
    }
}

fn subquery(select: Box<Select>) -> SourceBinding {
    SourceBinding::Subquery(Subquery {
        select,
        materialize_entry: None,
        return_register: None,
        result_register: None,
    })
}

fn walker<'a, T>(parse: &'a mut Parse<'static>, context: T) -> Walker<'a, 'static, T> {
    Walker {
        parse,
        expr_callback: None,
        select_callback: None,
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
        context,
    }
}

pub(super) fn parse_ok(compile: &mut CompileContext<'_, '_, '_>) -> DbResult<()> {
    compile.with_parse(|p| {
        if let Some(error) = &p.error {
            Err(error.clone())
        } else if p.errors != 0 {
            Err(error("SELECT compilation failed"))
        } else {
            Ok(())
        }
    })
}

/// Neighboring SELECT and resolver passes own these operations. Transient
/// table IDs must resolve in the same statement-local catalog in both passes.
pub(crate) trait SelectPrepServices: Sized {
    fn convert_compound(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        select: &mut Select,
    ) -> DbResult<()>;
    fn resolve_cte(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        expansion: &mut SelectExpansion,
        source: &mut SrcItem,
    ) -> DbResult<bool>;
    fn lookup_table(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        source: &SrcItem,
    ) -> DbResult<(DbId, TableId)>;
    /// Ensure the catalog column names are ready and return a full copy of the view body.
    fn copy_view(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        db: DbId,
        table: TableId,
    ) -> DbResult<Box<Select>>;
    fn expand_subquery(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        source: &mut SrcItem,
    ) -> DbResult<()>;
    fn lookup_index(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        source: &mut SrcItem,
    ) -> DbResult<()>;
    fn process_join(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        select: &mut Select,
    ) -> DbResult<()>;
    fn source_table<'a>(
        &'a self,
        compile: &'a mut CompileContext<'_, '_, '_>,
        source: &SrcItem,
    ) -> DbResult<(&'a Table, Option<DbId>)>;
    fn rowid_alias<'a>(&self, table: &'a Table) -> Option<&'a [u8]>;
    fn match_nested_name(&self, item: &ExprListItem, table: &[u8]) -> bool;
    fn unmap_star_token(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        star: &Expr,
    ) -> DbResult<()>;
    fn resolve_select_names(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        select: &mut Select,
        scopes: &mut ResolverScopes<'_>,
        outer: Option<NameContextId>,
    ) -> DbResult<()>;
    fn subquery_column_types(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        table: TableId,
        select: &Select,
        affinity: Affinity,
    ) -> DbResult<()>;
}

#[derive(Default)]
pub(crate) struct SelectExpansion {
    pub(crate) with: Vec<With>,
    views: Vec<TableId>,
    references: HashMap<TableId, u16>,
}

impl SelectExpansion {
    fn walk<S: SelectPrepServices>(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        services: &mut S,
        select: &mut Select,
    ) -> DbResult<()> {
        if select.flags.contains(SelectFlags::EXPANDED) {
            return Ok(());
        }
        if !self.with.is_empty() && select.flags.contains(SelectFlags::VIEW) {
            select.with.get_or_insert_with(With::default).outermost_view = true;
        }
        let pushed = compile.with_parse(|parse| {
            super::rewrite::sqlite3_with_push(parse, &mut self.with, &mut select.with)
        })?;
        let result = self.expand_terms(compile, services, select);
        let restored =
            super::rewrite::sqlite3_select_pop_with(&mut self.with, &mut select.with, pushed);
        result.and(restored)
    }

    fn expand_terms<S: SelectPrepServices>(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        services: &mut S,
        mut select: &mut Select,
    ) -> DbResult<()> {
        loop {
            if select.flags.contains(SelectFlags::EXPANDED) {
                return Ok(());
            }
            select_expander(self, compile, services, select)?;
            let mut parse = Parse::default();
            parse.tail.mode = compile.tail().mode;
            let mut visit = walker(
                &mut parse,
                (&mut *self, &mut *compile, &mut *services, Ok(())),
            );
            visit.select_callback = Some(|w, child| {
                let (expansion, compile, services, result) = &mut w.context;
                *result = expansion.walk(compile, *services, child);
                if result.is_ok() {
                    WalkControl::Prune
                } else {
                    WalkControl::Abort
                }
            });
            set_window_defn_exit(&mut visit, None);
            if walk_select_expr(&mut visit, select) != WalkControl::Abort {
                walk_select_from(&mut visit, select);
            }
            visit.context.3?;
            match select.prior.as_deref_mut() {
                Some(prior) => select = prior,
                None => return Ok(()),
            }
        }
    }

    fn catalog_source<S: SelectPrepServices>(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        services: &mut S,
        source: &mut SrcItem,
    ) -> DbResult<()> {
        let (db, id) = services.lookup_table(compile, source)?;
        let table = compile.catalog_table(db, id)?;
        let is_virtual = table.is_virtual();
        let is_view = table.is_view();
        let name = copy_bytes(&table.name)?;
        if !self.references.contains_key(&id) {
            self.references.try_reserve(1)?;
        }
        let count = self.references.entry(id).or_insert(1);
        *count = count
            .checked_add(1)
            .ok_or_else(|| named_error(b"too many references to \"", &name, b"\": max 65535"))?;
        source.table = Some(id);
        if !is_virtual && matches!(source.arguments, SourceArguments::TableFunction(_)) {
            return Err(named_error(
                b"'",
                source.name.as_deref().unwrap_or(&name),
                b"' is not a function",
            ));
        }
        if is_virtual {
            let instance = compile.connect_vtab(db, id)?;
            let from_ddl = source.from_ddl
                || compile.with_parse(|parse| {
                    Ok(u32::from(parse.prep_flags) & PrepareFlags::FROM_DDL.0 != 0)
                })?;
            if from_ddl {
                let trusted = compile
                    .connection()
                    .flags
                    .contains(ConnectionFlags::TRUSTED_SCHEMA);
                if let Err(denial) =
                    check_vtab_risk(compile.vtab_risk(db, instance)?, trusted, &name)
                {
                    record_expansion_error(compile, denial)?;
                }
            }
        } else if is_view {
            if self.views.contains(&id) {
                return Err(named_error(b"view ", &name, b" is circularly defined"));
            }
            let mut query = services.copy_view(compile, db, id)?;
            if db != DbId::TEMP
                && !compile
                    .connection()
                    .flags
                    .contains(ConnectionFlags::ENABLE_VIEW)
            {
                record_expansion_error(
                    compile,
                    named_error(b"access to view \"", &name, b"\" prohibited"),
                )?;
            }
            query.flags.insert(SelectFlags::VIEW);
            self.views.try_reserve(1)?;
            self.views.push(id);
            let original = compile.with_parse(|p| Ok(mem::replace(&mut p.has_compound, true)))?;
            let result = select_expander_walk(self, compile, services, &mut query);
            compile.with_parse(|p| {
                p.has_compound = original;
                Ok(())
            })?;
            self.views.pop();
            if let Err(error) = result {
                // Unlike an explicit FROM subquery, a view body does not stop
                // the enclosing source pass for a recorded SQL diagnostic.
                if !compile.is_latched_sql_error(&error) {
                    return Err(error);
                }
            }
            source.binding = subquery(query);
        }
        Ok(())
    }
}

fn check_vtab_risk(risk: VtabRisk, trusted: bool, name: &[u8]) -> DbResult<()> {
    if risk as u8 > u8::from(trusted) {
        Err(named_error(b"unsafe use of virtual table \"", name, b"\""))
    } else {
        Ok(())
    }
}

fn record_expansion_error(
    compile: &mut CompileContext<'_, '_, '_>,
    error: DbError,
) -> DbResult<()> {
    if error.code == ResultCode::ERROR {
        record_error(compile, error)
    } else {
        Err(error)
    }
}

fn assign_source_cursors(
    compile: &mut CompileContext<'_, '_, '_>,
    items: &mut [SrcItem],
) -> DbResult<()> {
    for item in items {
        if item.cursor.is_none() {
            item.cursor = Some(compile.alloc_cursors(ONE)?);
            if let SourceBinding::Subquery(sub) = &mut item.binding {
                assign_source_cursors(compile, &mut sub.select.source.0)?;
            }
        }
    }
    Ok(())
}

fn select_expander<S: SelectPrepServices>(
    expansion: &mut SelectExpansion,
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
) -> DbResult<()> {
    select.flags.insert(SelectFlags::EXPANDED);
    if !expansion.views.is_empty() {
        select.id = Some(compile.with_parse(|p| {
            p.next_select_id = p
                .next_select_id
                .checked_add(1)
                .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many SELECT statements"))?;
            Ok(SelectId(p.next_select_id))
        })?);
    }
    assign_source_cursors(compile, &mut select.source.0)?;
    for source in &mut select.source.0 {
        if source.table.is_some() {
            continue;
        }
        if source.name.is_none() {
            let SourceBinding::Subquery(sub) = &mut source.binding else {
                return Err(internal("unnamed FROM source is not a subquery"));
            };
            expansion.walk(compile, services, &mut sub.select)?;
            services.expand_subquery(compile, source)?;
        } else if expansion.with.is_empty()
            || compile.parse_error_count()? != 0
            || !services.resolve_cte(compile, expansion, source)?
        {
            expansion.catalog_source(compile, services, source)?;
        }
        if source.table.is_none() {
            return Err(internal("SELECT source has no table after expansion"));
        }
        if matches!(source.arguments, SourceArguments::IndexedBy { .. }) {
            services.lookup_index(compile, source)?;
        }
    }
    parse_ok(compile)?;
    services.process_join(compile, select)?;
    expand_wildcards(compile, services, select)
}

fn using_contains(item: &SrcItem, name: &[u8]) -> bool {
    matches!(&item.on_or_using, OnOrUsing::Using(list)
        if crate::build::indexes::id_list_index(list, name).is_some())
}

fn in_any_using_clause(name: &[u8], right: &[SrcItem]) -> bool {
    right.iter().any(|item| using_contains(item, name))
}

fn identifier(name: &[u8], origin: ExprOrigin) -> DbResult<Expr> {
    let mut expr = Expr::new(ExprOp::Token(TK_ID), origin);
    expr.literal = ExprLiteral::Token(copy_bytes(name)?);
    Ok(expr)
}

fn wildcard(expr: &Expr) -> bool {
    opcode(expr) == TK_ASTERISK
        || (opcode(expr) == TK_DOT
            && expr
                .right
                .as_deref()
                .is_some_and(|right| opcode(right) == TK_ASTERISK))
}

fn push_result(out: &mut Vec<ExprListItem>, item: ExprListItem) -> DbResult<()> {
    out.try_reserve(1)?;
    out.push(item);
    Ok(())
}

fn expand_wildcards<S: SelectPrepServices>(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
) -> DbResult<()> {
    if select.result.0.iter().any(|item| {
        item.expr
            .flags
            .intersects(ExprFlags::HAS_FUNC.union(ExprFlags::SUBQUERY))
    }) {
        select.flags.insert(SelectFlags::COMPLEX_RESULT);
    }
    if select.result.0.iter().any(|item| wildcard(&item.expr)) {
        let connection = compile.connection();
        let depth_limit = connection.limits[EXPR_DEPTH_LIMIT];
        let long_names = connection
            .flags
            .contains(ConnectionFlags::FULL_COLUMN_NAMES)
            && !connection
                .flags
                .contains(ConnectionFlags::SHORT_COLUMN_NAMES);
        let mut names = Vec::new();
        names.try_reserve_exact(connection.databases.len())?;
        for db in connection.databases {
            names.push(copy_bytes(&db.schema_name)?);
        }
        let rename = compile.tail().mode.in_rename_object();
        let nested_from = select.flags.contains(SelectFlags::NESTED_FROM);
        let include_hidden = select.flags.contains(SelectFlags::INCLUDE_HIDDEN);
        let mut result = Vec::new();
        for item in mem::take(&mut select.result.0) {
            let star = &item.expr;
            if !wildcard(star) {
                push_result(&mut result, item)?;
                continue;
            }
            let qualifier = star.left.as_deref();
            let name = qualifier.and_then(token);
            let asterisk = star.right.as_deref().unwrap_or(star);
            let origin = asterisk.origin;
            if rename {
                services.unmap_star_token(compile, asterisk)?;
            }
            let mut seen = false;
            for (i, source) in select.source.0.iter().enumerate() {
                let (table, db) = services.source_table(compile, source)?;
                let alias = source.alias.as_deref().unwrap_or(&table.name);
                let nested = match &source.binding {
                    SourceBinding::Subquery(sub) if source.is_nested_from() => {
                        Some(&sub.select.result.0)
                    }
                    _ => None,
                };
                if nested.is_none() && name.is_some_and(|name| !name.eq_ignore_ascii_case(alias)) {
                    continue;
                }
                let schema = db
                    .and_then(|db| names.get(db.index()))
                    .map_or(&b"*"[..], Box::as_ref);
                let next = select.source.0.get(i + 1);
                if nested_from {
                    if let Some(OnOrUsing::Using(using)) = next.map(|src| &src.on_or_using) {
                        for id in &using.0 {
                            let mut item = result_item(
                                identifier(&id.name, origin)?,
                                Some(dotted(&[b"", b"", &id.name])?),
                                ExprNameKind::Table,
                            );
                            item.using_term = true;
                            push_result(&mut result, item)?;
                        }
                    }
                }
                let rowid = if nested_from && table.visible_rowid() {
                    services.rowid_alias(table)
                } else {
                    None
                };
                let mut qualified_height = 0;
                for (j, (col, rowid)) in table
                    .columns
                    .iter()
                    .map(|col| (Some(col), None))
                    .chain(rowid.map(|name| (None, Some(name))))
                    .enumerate()
                {
                    let nested_item = nested.and_then(|items| items.get(j));
                    let col_name = if let Some(col) = col {
                        if nested_item.is_some_and(|item| item.name_kind == ExprNameKind::Rowid)
                            || name.is_some_and(|name| {
                                nested_item
                                    .is_some_and(|item| !services.match_nested_name(item, name))
                            })
                            || (!include_hidden && col.is_hidden())
                            || (col.flags.contains(ColumnFlags::NO_EXPAND)
                                && name.is_none()
                                && !nested_from)
                        {
                            continue;
                        }
                        &col.name
                    } else {
                        rowid.ok_or_else(|| internal("missing implicit rowid name"))?
                    };
                    seen = true;
                    if i != 0 && name.is_none() && !nested_from && using_contains(source, col_name)
                    {
                        continue;
                    }
                    let mut expr = identifier(col_name, origin)?;
                    if rename
                        || (select.source.0.len() > 1
                            && (!source.join.contains(JoinType::LEFT_OF_RIGHT_JOIN)
                                || name.is_some()
                                || nested_from
                                || !in_any_using_clause(col_name, &select.source.0[i + 1..])))
                    {
                        // The written qualifier keeps its own token key. The
                        // generated columns use the now-unmapped star offset.
                        let qualifier_origin = if rename {
                            qualifier.map_or(origin, |expr| expr.origin)
                        } else {
                            origin
                        };
                        expr = binary(TK_DOT, identifier(alias, qualifier_origin)?, expr);
                        if nested.is_none() {
                            expr = binary(TK_DOT, identifier(schema, origin)?, expr);
                        }
                        expr.origin = origin;
                        qualified_height = qualified_height.max(expr.height);
                    }
                    let mut expanded = if nested_from && !rename {
                        let label = if let Some(item) = nested_item {
                            item.name.as_deref().map(copy_bytes).transpose()?
                        } else {
                            Some(dotted(&[schema, alias, col_name])?)
                        };
                        let mut item = result_item(
                            expr,
                            label,
                            if rowid.is_some() {
                                ExprNameKind::Rowid
                            } else {
                                ExprNameKind::Table
                            },
                        );
                        item.no_expand = using_contains(source, col_name)
                            || next.is_some_and(|rhs| using_contains(rhs, col_name))
                            || col.is_some_and(|col| col.flags.contains(ColumnFlags::NO_EXPAND));
                        item
                    } else {
                        let label = if long_names {
                            dotted(&[alias, col_name])?
                        } else {
                            copy_bytes(col_name)?
                        };
                        result_item(expr, Some(label), ExprNameKind::Name)
                    };
                    expanded.star_name = rename && !long_names;
                    push_result(&mut result, expanded)?;
                }
                super::output::record_expr_depth_error(compile, qualified_height, depth_limit)?;
            }
            if !seen {
                let diagnostic = match name {
                    Some(name) => named_error(b"no such table: ", name, b""),
                    None => error("no tables specified"),
                };
                record_expansion_error(compile, diagnostic)?;
            }
        }
        select.result.0 = result;
    }
    if select.result.0.len() > compile.connection().limits[COLUMN_LIMIT] as usize {
        let diagnostic = error("too many columns in result set");
        record_expansion_error(compile, diagnostic.clone())?;
        return Err(diagnostic);
    }
    Ok(())
}

pub(crate) fn select_expander_walk<S: SelectPrepServices>(
    expansion: &mut SelectExpansion,
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
) -> DbResult<()> {
    if compile.with_parse(|parse| Ok(parse.has_compound))? {
        let mut parse = Parse::default();
        let mut visit = walker(&mut parse, (&mut *compile, &mut *services, Ok(())));
        visit.select_callback = Some(|w, query| {
            let (compile, services, result) = &mut w.context;
            *result = services.convert_compound(compile, query);
            if result.is_ok() {
                WalkControl::Continue
            } else {
                WalkControl::Abort
            }
        });
        walk_select(&mut visit, Some(select));
        visit.context.2?;
    }
    expansion.walk(compile, services, select)
}

pub(crate) fn select_expand<S: SelectPrepServices>(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
) -> DbResult<()> {
    let mut expansion = SelectExpansion::default();
    let tail_scope = compile.tail().with.is_some();
    if tail_scope {
        compile.rename_cte_scopes.try_reserve(1)?;
    }
    expansion.with = std::mem::take(&mut compile.rename_cte_scopes);
    if let Some(with) = compile.tail().with.take() {
        expansion.with.insert(0, with);
    }
    let result = select_expander_walk(&mut expansion, compile, services, select);
    if tail_scope {
        compile.tail().with = Some(expansion.with.remove(0));
    }
    compile.rename_cte_scopes = expansion.with;
    result.and_then(|()| parse_ok(compile))
}

fn select_add_subquery_type_info<S: SelectPrepServices>(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
) -> DbResult<()> {
    if select.flags.contains(SelectFlags::HAS_TYPE_INFO) {
        return Ok(());
    }
    if !select.flags.contains(SelectFlags::RESOLVED) {
        return Err(internal(
            "SELECT type information requested before name resolution",
        ));
    }
    select.flags.insert(SelectFlags::HAS_TYPE_INFO);
    for item in &select.source.0 {
        if let SourceBinding::Subquery(sub) = &item.binding {
            let (table, _) = services.source_table(compile, item)?;
            if table.flags.contains(TableFlags::EPHEMERAL) {
                services.subquery_column_types(
                    compile,
                    item.table
                        .ok_or_else(|| internal("missing subquery table"))?,
                    &sub.select,
                    Affinity::None,
                )?;
            }
        }
    }
    Ok(())
}

pub(crate) fn select_add_type_info<S: SelectPrepServices>(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
) -> DbResult<()> {
    let mut parse = Parse::default();
    parse.tail.mode = compile.tail().mode;
    let mut visit = walker(&mut parse, (compile, services, Ok(())));
    visit.select_callback = Some(|w, _| {
        if w.context.2.is_ok() {
            WalkControl::Continue
        } else {
            WalkControl::Abort
        }
    });
    visit.select_exit = Some(|w, query| {
        let (compile, services, result) = &mut w.context;
        if result.is_ok() {
            *result = select_add_subquery_type_info(compile, *services, query);
        }
    });
    walk_select(&mut visit, Some(select));
    visit.context.2
}

pub(crate) fn select_prep<S: SelectPrepServices>(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
    scopes: &mut ResolverScopes<'_>,
    outer: Option<NameContextId>,
) -> DbResult<()> {
    if select.flags.contains(SelectFlags::HAS_TYPE_INFO) {
        return parse_ok(compile);
    }
    select_expand(compile, services, select)?;
    services.resolve_select_names(compile, select, scopes, outer)?;
    parse_ok(compile)?;
    select_add_type_info(compile, services, select)
}

pub(crate) fn having_to_where(
    select: &mut Select,
    rename: bool,
    depth_limit: i32,
    mut constant_or_group_by: impl FnMut(&mut Expr, &ExprList) -> DbResult<bool>,
) -> DbResult<()> {
    if let Some(having) = &mut select.having {
        having_to_where_expr(
            having,
            &mut select.predicate,
            &select.group_by,
            rename,
            depth_limit,
            &mut constant_or_group_by,
        )?;
    }
    Ok(())
}

fn having_to_where_expr(
    expr: &mut Expr,
    predicate: &mut Option<Expr>,
    group_by: &ExprList,
    rename: bool,
    depth_limit: i32,
    eligible: &mut impl FnMut(&mut Expr, &ExprList) -> DbResult<bool>,
) -> DbResult<()> {
    if opcode(expr) == TK_AND {
        for child in [&mut expr.left, &mut expr.right].into_iter().flatten() {
            having_to_where_expr(child, predicate, group_by, rename, depth_limit, eligible)?;
        }
    } else if eligible(expr, group_by)? && !expr.always_false() && expr.aggregate.is_none() {
        let moved = mem::replace(expr, integer(1));
        *predicate = Some(match predicate.take() {
            Some(left)
                if !rename
                    && left.flags.union(moved.flags).0
                        & ON.union(ExprFlags::IS_FALSE).union(ExprFlags::HAS_FUNC).0
                        == ExprFlags::IS_FALSE.0 =>
            {
                let mut zero = integer(0);
                zero.op2 = 1;
                zero
            }
            Some(left) => check_height(binary(TK_AND, left, moved), depth_limit)?,
            None => moved,
        });
    }
    Ok(())
}

fn same_name(left: Option<&[u8]>, right: Option<&[u8]>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => left.eq_ignore_ascii_case(right),
        (None, None) => true,
        _ => false,
    }
}

pub(crate) fn same_src_alias(source: &SrcItem, candidates: &SrcList) -> bool {
    candidates.0.iter().any(|candidate| {
        if std::ptr::eq(source, candidate) {
            return false;
        }
        if source.table == candidate.table
            && same_name(source.alias.as_deref(), candidate.alias.as_deref())
        {
            return true;
        }
        matches!(&candidate.binding, SourceBinding::Subquery(sub)
            if candidate.is_nested_from() && same_src_alias(source, &sub.select.source))
    })
}

pub(crate) fn is_self_join_view<'a>(
    source: &SrcItem,
    candidates: &'a [SrcItem],
    mut database: impl FnMut(TableId) -> DbResult<Option<DbId>>,
) -> DbResult<Option<&'a SrcItem>> {
    let SourceBinding::Subquery(sub) = &source.binding else {
        return Ok(None);
    };
    if sub.select.flags.contains(SelectFlags::PUSH_DOWN) {
        return Ok(None);
    }
    let mut source_db = None;
    for candidate in candidates {
        if candidate.via_coroutine
            || candidate.name.is_none()
            || !same_name(candidate.name.as_deref(), source.name.as_deref())
        {
            continue;
        }
        if let SourceBinding::Subquery(other) = &candidate.binding {
            let db = match source_db {
                Some(db) => db,
                None => {
                    let id = source.table.ok_or_else(|| internal("missing view table"))?;
                    let db = database(id)?;
                    source_db = Some(db);
                    db
                }
            };
            let other_db = database(
                candidate
                    .table
                    .ok_or_else(|| internal("missing self-joined view table"))?,
            )?;
            if other_db == db
                && (db.is_some() || sub.select.id == other.select.id)
                && !other.select.flags.contains(SelectFlags::PUSH_DOWN)
            {
                return Ok(Some(candidate));
            }
        }
    }
    Ok(None)
}

fn has_right_join(source: &SrcList) -> bool {
    source
        .0
        .first()
        .is_some_and(|first| first.join.contains(JoinType::LEFT_OF_RIGHT_JOIN))
}

pub(crate) fn from_clause_term_can_be_coroutine<'a>(
    source: &SrcList,
    index: usize,
    flags: SelectFlags,
    disabled: u64,
    cte_use: impl FnOnce(core::sqliteint::CteUseId) -> DbResult<&'a CteUse>,
    database: impl FnMut(TableId) -> DbResult<Option<DbId>>,
) -> DbResult<bool> {
    let item = source
        .0
        .get(index)
        .ok_or_else(|| internal("missing coroutine FROM term"))?;
    if let Some(id) = item.cte_use {
        let cte = cte_use(id)?;
        if cte.materialization == Materialization::Yes
            || (cte.uses >= 2 && cte.materialization != Materialization::No)
        {
            return Ok(false);
        }
    }
    if has_right_join(source)
        || Optimization::Coroutines.disabled(disabled)
        || is_self_join_view(item, &source.0[index + 1..], database)?.is_some()
    {
        return Ok(false);
    }
    if index == 0 {
        return Ok(source
            .0
            .get(1)
            .is_none_or(|next| next.join.contains(JoinType::CROSS))
            || !flags.contains(SelectFlags::UPDATE_FROM));
    }
    Ok(!flags.contains(SelectFlags::UPDATE_FROM)
        && !item.join.intersects(JoinType::OUTER.union(JoinType::CROSS))
        && source.0[..index].iter().all(|earlier| {
            !earlier
                .join
                .intersects(JoinType::OUTER.union(JoinType::CROSS))
                && !matches!(earlier.binding, SourceBinding::Subquery(_))
        }))
}

pub(crate) fn count_of_view_optimization(
    select: &mut Select,
    depth_limit: i32,
    mut duplicate: impl FnMut(&Expr) -> DbResult<Expr>,
) -> DbResult<bool> {
    let [result] = select.result.0.as_mut_slice() else {
        return Ok(false);
    };
    let [source] = select.source.0.as_mut_slice() else {
        return Ok(false);
    };
    let SourceBinding::Subquery(sub) = &mut source.binding else {
        return Ok(false);
    };
    let count = &result.expr;
    if !select.flags.contains(SelectFlags::AGGREGATE)
        || select.flags.contains(SelectFlags::CORRELATED)
        || select.predicate.is_some()
        || select.having.is_some()
        || !select.group_by.0.is_empty()
        || !select.order_by.0.is_empty()
        || opcode(count) != TK_AGG_FUNCTION
        || !matches!(count.arguments, ExprArguments::None)
        || !token(count).is_some_and(|name| name.eq_ignore_ascii_case(b"count"))
        || count.flags.contains(ExprFlags::WIN_FUNC)
        || sub.select.prior.is_none()
        || sub.select.flags.contains(SelectFlags::COPY_CTE)
    {
        return Ok(false);
    }
    let mut copies = Vec::new();
    let mut current = Some(sub.select.as_ref());
    while let Some(branch) = current {
        if (branch.prior.is_some() && branch.compound_op != Some(CompoundOp::UnionAll))
            || branch.predicate.is_some()
            || branch.limit.is_some()
            || !branch.group_by.0.is_empty()
            || branch.having.is_some()
            || !branch.window_exprs.is_empty()
            || branch
                .flags
                .intersects(SelectFlags::AGGREGATE.union(SelectFlags::DISTINCT))
        {
            return Ok(false);
        }
        // Keep all validation ahead of duplication, which may allocate or fail.
        current = branch.prior.as_deref();
    }
    let mut remaining = sub.select.prior.as_deref();
    while let Some(branch) = remaining {
        copies.try_reserve(1)?;
        let mut items = Vec::new();
        push_result(
            &mut items,
            result_item(duplicate(count)?, None, ExprNameKind::Name),
        )?;
        copies.push(items);
        remaining = branch.prior.as_deref();
    }
    let mut last = Vec::new();
    last.try_reserve_exact(1)?;
    last.push(result_item(
        mem::replace(&mut result.expr, term(TK_SELECT)),
        None,
        ExprNameKind::Name,
    ));
    let mut sum = None;
    let mut branch = Some(
        subquery_detach(source)
            .ok_or_else(|| internal("count-of-view source no longer has a SELECT"))?,
    );
    for items in copies.into_iter().chain(std::iter::once(last)) {
        let mut part = branch
            .take()
            .ok_or_else(|| internal("missing UNION ALL branch"))?;
        branch = part.prior.take();
        part.flags.insert(SelectFlags::AGGREGATE);
        part.flags.remove(SelectFlags::COMPOUND);
        part.compound_op = None;
        part.row_estimate = 0;
        part.result = ExprList(items);
        let mut scalar = term(TK_SELECT);
        scalar.height = select_expression_height(&part).saturating_add(1);
        scalar.arguments = ExprArguments::Select(part);
        scalar.flags = ExprFlags::X_IS_SELECT.union(ExprFlags::SUBQUERY);
        let scalar = check_height(scalar, depth_limit)?;
        sum = Some(match sum {
            Some(rhs) => check_height(binary(TK_PLUS, scalar, rhs), depth_limit)?,
            None => scalar,
        });
    }
    result.expr = sum.ok_or_else(|| internal("missing count-of-view expression"))?;
    select.source.0.clear();
    select.flags.remove(SelectFlags::AGGREGATE);
    Ok(true)
}

pub(crate) fn exists_to_join(
    compile: &mut CompileContext<'_, '_, '_>,
    select: &mut Select,
    mut column_use: impl FnMut(&Expr) -> DbResult<Bitmask>,
) -> DbResult<()> {
    parse_ok(compile)?;
    if select
        .limit
        .as_ref()
        .is_some_and(|limit| limit.right.is_some())
    {
        return Ok(());
    }
    if let Some(predicate) = &mut select.predicate {
        let depth_limit = compile.connection().limits[EXPR_DEPTH_LIMIT];
        let mut lifted = Vec::new();
        lift_exists(compile, &mut select.source, predicate, &mut lifted)?;
        for (_, filter) in &mut lifted {
            if let Some(filter) = filter.take() {
                if let Some(left) = select.predicate.take() {
                    select.predicate =
                        Some(check_height(binary(TK_AND, left, filter), depth_limit)?);
                }
            }
        }
        for (index, _) in lifted {
            let cursor = select.source.0[index]
                .cursor
                .ok_or_else(|| internal("missing EXISTS cursor"))?;
            let mut used = 0;
            let mut parse = Parse::default();
            // AND the clauses first so correlated references anywhere in the SELECT
            // are included in the replacement source's column-use mask.
            let mut gather = walker(&mut parse, (cursor, &mut column_use, &mut used, Ok(())));
            gather.select_callback = Some(select_walk_noop);
            gather.expr_callback = Some(|w, expr| {
                if opcode(expr) == TK_COLUMN
                    && u32::try_from(expr.table_or_register).ok() == Some(w.context.0 .0)
                    && expr.column_or_variable >= 0
                {
                    match w.context.1(expr) {
                        Ok(mask) => *w.context.2 |= mask,
                        Err(error) => {
                            w.context.3 = Err(error);
                            return WalkControl::Abort;
                        }
                    }
                }
                WalkControl::Continue
            });
            walk_select(&mut gather, Some(select));
            gather.context.3?;
            select.source.0[index].col_used = used;
        }
    }
    Ok(())
}

fn lift_exists(
    compile: &mut CompileContext<'_, '_, '_>,
    sources: &mut SrcList,
    expr: &mut Expr,
    lifted: &mut Vec<(usize, Option<Expr>)>,
) -> DbResult<()> {
    if expr.flags.intersects(ON) || sources.0.len() >= BMS as usize {
        return Ok(());
    }
    if opcode(expr) == TK_AND {
        for child in [&mut expr.left, &mut expr.right].into_iter().flatten() {
            lift_exists(compile, sources, child, lifted)?;
        }
        return Ok(());
    }
    if opcode(expr) != TK_EXISTS {
        return Ok(());
    }
    let ExprArguments::Select(sub) = &mut expr.arguments else {
        return Err(internal("EXISTS is missing a SELECT"));
    };
    let [item] = sub.source.0.as_mut_slice() else {
        return Ok(());
    };
    if sub.flags.contains(SelectFlags::AGGREGATE)
        || sub.limit.is_some()
        || sub.prior.is_some()
        || matches!(item.binding, SourceBinding::Subquery(_))
    {
        return Ok(());
    }
    sources.0.try_reserve(1)?;
    lifted.try_reserve(1)?;
    let old = item
        .cursor
        .ok_or_else(|| internal("missing original EXISTS cursor"))?;
    let new = compile.alloc_cursors(ONE)?;
    item.cursor = Some(new);
    item.from_exists = true;
    let mut parse = Parse::default();
    let mut remap = walker(&mut parse, (old, new));
    remap.select_callback = Some(select_walk_noop);
    remap.expr_callback = Some(|w, expr| {
        let (old, new) = w.context;
        if matches!(opcode(expr), TK_COLUMN | TK_IF_NULL_ROW)
            && u32::try_from(expr.table_or_register).ok() == Some(old.0)
        {
            expr.table_or_register = new.0 as i32;
        }
        if expr.flags.intersects(ON) && expr.origin == ExprOrigin::Join(old) {
            expr.origin = ExprOrigin::Join(new);
        }
        WalkControl::Continue
    });
    walk_select(&mut remap, Some(sub));
    let index = sources.0.len();
    sources.0.append(&mut sub.source.0);
    lifted.push((index, sub.predicate.take()));
    *expr = term(TK_INTEGER);
    expr.literal = ExprLiteral::Integer(1);
    expr.flags.insert(ExprFlags::INT_VALUE);
    Ok(())
}

struct CheckOnCtx {
    cursors: Vec<Option<CursorId>>,
    i_join: Option<CursorId>,
    func_arg: bool,
    right_join: bool,
}

impl CheckOnCtx {
    fn new(source: &SrcList) -> DbResult<Self> {
        let mut cursors = Vec::new();
        cursors.try_reserve_exact(source.0.len())?;
        cursors.extend(source.0.iter().map(|item| item.cursor));
        Ok(Self {
            cursors,
            i_join: None,
            func_arg: false,
            right_join: has_right_join(source),
        })
    }
}

struct CheckOn<'a> {
    // Outer scopes remain active when a subquery refers to one of their cursors.
    scopes: Vec<CheckOnCtx>,
    error: Option<DbError>,
    rename_join: &'a dyn Fn(ExprOrigin) -> Option<CursorId>,
}

impl CheckOn<'_> {
    fn finish_walk(&mut self, control: WalkControl, last: &mut Option<DbError>) -> DbResult<()> {
        match self.error.take() {
            Some(error) if error.code == ResultCode::ERROR => {
                *last = Some(error);
                Ok(())
            }
            Some(error) => Err(error),
            None if control == WalkControl::Abort => Err(internal("ON clause walk aborted")),
            None => Ok(()),
        }
    }
}

fn select_check_on_clauses_expr(
    walker: &mut Walker<'_, '_, CheckOn<'_>>,
    expr: &mut Expr,
) -> WalkControl {
    if let Some(scope) = walker.context.scopes.last_mut() {
        if scope.i_join.is_none()
            && (expr.flags.contains(ExprFlags::OUTER_ON)
                || (scope.right_join && expr.flags.contains(ExprFlags::INNER_ON)))
        {
            let join = match expr.origin {
                ExprOrigin::Join(cursor) => Some(cursor),
                origin => (walker.context.rename_join)(origin),
            };
            let Some(join) = join else {
                walker.context.error = Some(internal("ON expression has no join cursor"));
                return WalkControl::Abort;
            };
            let depth = walker.context.scopes.len() - 1;
            walker.context.scopes[depth].i_join = Some(join);
            let result = walk_expr_nn(walker, expr);
            walker.context.scopes[depth].i_join = None;
            if result == WalkControl::Abort
                && !walker
                    .context
                    .error
                    .as_ref()
                    .is_some_and(|e| e.code == ResultCode::ERROR)
            {
                return WalkControl::Abort;
            }
            return WalkControl::Prune;
        }
    }
    if opcode(expr) == TK_COLUMN {
        if let Ok(cursor) = u32::try_from(expr.table_or_register) {
            let cursor = Some(CursorId(cursor));
            for scope in walker.context.scopes.iter().rev() {
                if let Some(index) = scope.cursors.iter().position(|&id| id == cursor) {
                    if scope.i_join.is_some() && scope.cursors[..index].contains(&scope.i_join) {
                        walker.context.error = Some(error(if scope.func_arg {
                            "table-function argument references tables to its right"
                        } else {
                            "ON clause references tables to its right"
                        }));
                        return WalkControl::Abort;
                    }
                    break;
                }
            }
        }
    }
    WalkControl::Continue
}

fn select_check_on_clauses_select(
    walker: &mut Walker<'_, '_, CheckOn<'_>>,
    mut select: &mut Select,
) -> WalkControl {
    // Walk the compound one term at a time: an arm's FROM list is not the
    // lexical parent of the preceding arm.
    loop {
        let has_sources = !select.source.0.is_empty();
        if has_sources {
            let push = (|| -> DbResult<()> {
                walker.context.scopes.try_reserve(1)?;
                walker.context.scopes.push(CheckOnCtx::new(&select.source)?);
                Ok(())
            })();
            if let Err(error) = push {
                walker.context.error = Some(error);
                return WalkControl::Abort;
            }
        }
        let aborted = walk_select_expr(walker, select) == WalkControl::Abort
            || walk_select_from(walker, select) == WalkControl::Abort;
        if has_sources {
            walker.context.scopes.pop();
            select.flags.remove(SelectFlags::ON_TO_WHERE);
        }
        if aborted {
            return WalkControl::Abort;
        }
        match select.prior.as_deref_mut() {
            Some(prior) => select = prior,
            None => return WalkControl::Prune,
        }
    }
}

pub(crate) fn select_check_on_clauses(
    mode: ParseMode,
    select: &mut Select,
    rename_join: impl Fn(ExprOrigin) -> Option<CursorId>,
) -> DbResult<()> {
    let mut scratch = Parse::default();
    scratch.tail.mode = mode;
    let mut visit = walker(
        &mut scratch,
        CheckOn {
            scopes: Vec::new(),
            error: None,
            rename_join: &rename_join,
        },
    );
    visit.context.scopes.try_reserve(1)?;
    visit.context.scopes.push(CheckOnCtx::new(&select.source)?);
    visit.expr_callback = Some(select_check_on_clauses_expr);
    visit.select_callback = Some(select_check_on_clauses_select);
    let mut last = None;
    let walked = walk_expr(&mut visit, select.predicate.as_mut());
    select.flags.remove(SelectFlags::ON_TO_WHERE);
    visit.context.finish_walk(walked, &mut last)?;
    let sources = &mut select.source.0;
    for index in 0..sources.len() {
        if !matches!(sources[index].arguments, SourceArguments::TableFunction(_)) {
            continue;
        }
        let join = if sources[index]
            .join
            .intersects(JoinType::LEFT_OF_RIGHT_JOIN.union(JoinType::RIGHT))
        {
            sources[index].cursor
        } else {
            sources[index + 1..]
                .iter()
                .position(|item| item.join.contains(JoinType::OUTER))
                .and_then(|offset| sources[index + offset].cursor)
        };
        if let (Some(join), SourceArguments::TableFunction(args)) =
            (join, &mut sources[index].arguments)
        {
            visit.context.scopes[0].func_arg = true;
            visit.context.scopes[0].i_join = Some(join);
            let walked = walk_expr_list(&mut visit, args);
            visit.context.finish_walk(walked, &mut last)?;
        }
    }
    last.map_or(Ok(()), Err)
}

pub(crate) fn analyze_agg_func_args(
    compile: &mut CompileContext<'_, '_, '_>,
    ast: &mut dyn AggregateAst,
    scope: &mut AggregateScope<'_>,
) -> DbResult<()> {
    if scope.info.first_register.is_some() {
        return Err(internal(
            "aggregate arguments analyzed after register assignment",
        ));
    }
    let mode = mem::replace(&mut scope.mode, AggregateAnalysisMode::Arguments);
    let analyzed = (|| {
        for index in 0..scope.info.functions.len() {
            let id = scope.info.functions[index].expr;
            let slot = compile.expr_mut(id)?;
            let vacant = Expr::new(slot.op, slot.origin);
            let mut call = mem::replace(slot, vacant);
            let result = (|| {
                if !matches!(opcode(&call), TK_FUNCTION | TK_AGG_FUNCTION)
                    || call.is_window_function()
                {
                    return Err(internal("invalid function in aggregate arguments"));
                }
                if let ExprArguments::List(args) = &mut call.arguments {
                    expr_analyze_agg_list(compile, ast, scope, args)?;
                }
                if let Some(order) = &mut call.left {
                    if opcode(order) != TK_ORDER {
                        return Err(internal("invalid aggregate ORDER BY expression"));
                    }
                    if let ExprArguments::List(keys) = &mut order.arguments {
                        expr_analyze_agg_list(compile, ast, scope, keys)?;
                    } else {
                        return Err(internal(
                            "aggregate ORDER BY is missing its expression list",
                        ));
                    }
                }
                if let ExprDetail::Window(window) = &mut call.detail {
                    if let Some(filter) = window.filter.as_deref_mut() {
                        expr_analyze_aggregates(compile, ast, scope, filter)?;
                    }
                }
                Ok(())
            })();
            *compile.expr_mut(id)? = call;
            result?;
        }
        Ok(())
    })();
    scope.mode = mode;
    analyzed
}

pub(crate) fn optimize_aggregate_use_of_indexed_expr(
    compile: &mut CompileContext<'_, '_, '_>,
    ast: &mut dyn AggregateAst,
    scope: &mut AggregateScope<'_>,
) -> DbResult<()> {
    if scope.info.first_register.is_some()
        || scope.info.accumulator_columns > scope.info.columns.len()
    {
        return Err(internal(
            "invalid aggregate state for expression-index optimization",
        ));
    }
    let group_by = scope
        .group_by
        .filter(|list| !list.0.is_empty())
        .ok_or_else(|| internal("aggregate expression-index optimization requires GROUP BY"))?;
    scope.info.columns.truncate(scope.info.accumulator_columns);
    if scope.info.sorting_columns != 0 {
        scope.info.sorting_columns = scope
            .info
            .columns
            .iter()
            .filter_map(|column| u32::try_from(column.sorter_column).ok())
            .map(|column| column + 1)
            .fold(width(group_by.0.len())?, u32::max);
    }
    analyze_agg_func_args(compile, ast, scope)
}

fn aggregate_idx_expr_ref_to_column(
    expr: &mut Expr,
    lookup: impl FnOnce(AggInfoId) -> DbResult<Option<(CursorId, i32)>>,
) -> DbResult<WalkControl> {
    if let Some(id) = expr.aggregate {
        if !matches!(
            opcode(expr),
            TK_AGG_COLUMN | TK_AGG_FUNCTION | TK_IF_NULL_ROW
        ) {
            if let Some((cursor, column)) = lookup(id)? {
                expr.op = ExprOp::Token(TK_AGG_COLUMN);
                expr.table_or_register = i32::try_from(cursor.0)
                    .map_err(|_| internal("aggregate cursor is outside the SQL cursor range"))?;
                expr.column_or_variable = i16::try_from(column)
                    .map_err(|_| internal("aggregate column is outside the SQL column range"))?;
                expr.flags.remove(
                    ExprFlags::SKIP
                        .union(ExprFlags::COLLATE)
                        .union(ExprFlags::UNLIKELY),
                );
                return Ok(WalkControl::Prune);
            }
        }
    }
    Ok(WalkControl::Continue)
}

pub(crate) fn aggregate_convert_indexed_expr_ref_to_column(
    compile: &mut CompileContext<'_, '_, '_>,
    id: AggInfoId,
    aggregate: &AggInfo,
    services: &dyn ExprEmitServices,
) -> DbResult<()> {
    for function in &aggregate.functions {
        let mut parse = Parse::default();
        let mut visit = walker(&mut parse, (id, aggregate, services, Ok(())));
        visit.expr_callback = Some(|w, expr| {
            let index = usize::try_from(expr.aggregate_index).ok();
            match aggregate_idx_expr_ref_to_column(expr, |id| {
                let info = if id == w.context.0 {
                    w.context.1
                } else {
                    w.context.2.aggregate(id)?
                };
                Ok(index
                    .and_then(|i| info.columns.get(i))
                    .map(|col| (col.cursor, col.column)))
            }) {
                Ok(control) => control,
                Err(error) => {
                    w.context.3 = Err(error);
                    WalkControl::Abort
                }
            }
        });
        walk_expr_nn(&mut visit, compile.expr_mut(function.expr)?);
        visit.context.3?;
    }
    Ok(())
}

fn width(n: usize) -> DbResult<u32> {
    u32::try_from(n)
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "aggregate register range is too large"))
}

fn reg_offset(reg: Register, offset: u32) -> DbResult<Register> {
    reg.0
        .checked_add(offset)
        .map(Register)
        .ok_or_else(|| internal("aggregate register offset overflow"))
}

fn aggregate_width(info: &AggInfo) -> DbResult<u32> {
    let n = info
        .columns
        .len()
        .checked_add(info.functions.len())
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many aggregate registers"))?;
    width(n)
}

pub(crate) fn assign_aggregate_registers(
    compile: &mut CompileContext<'_, '_, '_>,
    info: &mut AggInfo,
) -> DbResult<()> {
    if info.first_register.is_some() {
        return Err(internal("aggregate registers already assigned"));
    }
    info.first_register = Some(match NonZeroU32::new(aggregate_width(info)?) {
        Some(count) => compile.alloc_registers(count)?,
        None => compile.with_parse(|p| reg_offset(Register(p.registers), 1))?,
    });
    Ok(())
}

fn emit(
    compile: &mut CompileContext<'_, '_, '_>,
    opcode: Opcode,
    p1: Operand,
    p2: Operand,
    p3: Operand,
    p4: P4,
    p5: u16,
) -> DbResult<Pc> {
    compile.with_vdbe(|vdbe| {
        vdbe.code().emit(Instruction {
            opcode,
            p1,
            p2,
            p3,
            p4,
            p5,
        })
    })
}

fn op(
    compile: &mut CompileContext<'_, '_, '_>,
    opcode: Opcode,
    p1: Operand,
    p2: Operand,
    p3: Operand,
) -> DbResult<Pc> {
    emit(compile, opcode, p1, p2, p3, P4::None, 0)
}

fn int_operand(value: u32) -> DbResult<Operand> {
    i32::try_from(value)
        .map(Int)
        .map_err(|_| internal("aggregate operand out of range"))
}

fn temp_range(compile: &mut CompileContext<'_, '_, '_>, count: u32) -> DbResult<Register> {
    compile.with_parse(|parse| get_temp_range(parse, count))
}

fn release_range(
    compile: &mut CompileContext<'_, '_, '_>,
    reg: Register,
    count: u32,
) -> DbResult<()> {
    compile.with_parse(|parse| {
        release_temp_range(parse, reg, count);
        Ok(())
    })
}

fn release_one(compile: &mut CompileContext<'_, '_, '_>, reg: Register) -> DbResult<()> {
    compile.with_parse(|parse| {
        release_temp_reg(parse, reg);
        Ok(())
    })
}

fn arguments(expr: &Expr) -> DbResult<Option<&ExprList>> {
    match &expr.arguments {
        ExprArguments::List(list) => Ok(Some(list)),
        ExprArguments::None => Ok(None),
        ExprArguments::Select(_) => {
            Err(internal("aggregate's arguments are not an expression list"))
        }
    }
}

fn order_keys(expr: &Expr) -> DbResult<&ExprList> {
    let order = expr
        .left
        .as_deref()
        .filter(|expr| opcode(expr) == TK_ORDER)
        .ok_or_else(|| internal("ordered aggregate has no ORDER BY"))?;
    arguments(order)?
        .filter(|list| !list.0.is_empty())
        .ok_or_else(|| internal("ordered aggregate has no sort keys"))
}

#[derive(Clone, Copy)]
struct OrderLayout {
    keys: u32,
    args: u32,
    sequence: bool,
    payload: bool,
    subtype: bool,
}

impl OrderLayout {
    fn new(info: &core::sqliteint::AggInfoFunc, call: &Expr) -> DbResult<Self> {
        let args = arguments(call)?
            .filter(|args| !args.0.is_empty())
            .ok_or_else(|| internal("ordered aggregate has no arguments"))?;
        let keys = width(order_keys(call)?.0.len())?;
        let args = width(args.0.len())?;
        if !info.order_by_payload && args != keys {
            return Err(internal(
                "ordered aggregate arguments are absent from its keys",
            ));
        }
        Ok(Self {
            keys,
            args,
            sequence: !info.order_by_unique,
            payload: info.order_by_payload,
            subtype: info.use_subtype,
        })
    }

    fn key_fields(self) -> u32 {
        self.keys + u32::from(self.sequence)
    }

    fn arg_start(self) -> u32 {
        if self.payload {
            self.key_fields()
        } else {
            0
        }
    }

    fn subtype_start(self) -> u32 {
        self.key_fields() + if self.payload { self.args } else { 0 }
    }

    fn fields(self) -> u32 {
        self.subtype_start() + if self.subtype { self.args } else { 0 }
    }
}

fn key_info(
    compile: &mut CompileContext<'_, '_, '_>,
    list: &ExprList,
    key_fields: u32,
    total_fields: u32,
) -> DbResult<P4> {
    let encoding = compile.connection().encoding;
    let key_fields = u16::try_from(key_fields).map_err(|_| internal("too many key fields"))?;
    let mut fields = Vec::new();
    fields.try_reserve_exact(total_fields as usize + 1)?;
    for item in &list.0 {
        fields.push(KeyField {
            collation: key_collation(compile, &item.expr)?,
            sort: item.sort_flags,
        });
    }
    fields.resize_with(total_fields as usize + 1, || KeyField {
        collation: KeyCollation::IntrinsicBinary,
        sort: Default::default(),
    });
    Ok(P4::KeyInfo(Arc::new(KeyInfo::Index {
        encoding,
        key_fields,
        fields,
    })))
}

fn explain(
    compile: &mut CompileContext<'_, '_, '_>,
    prefix: &[u8],
    name: &[u8],
    suffix: &[u8],
) -> DbResult<()> {
    if compile.tail().explain == 2 {
        let mut detail = Vec::new();
        detail.try_reserve_exact(prefix.len() + name.len() + suffix.len())?;
        detail.extend_from_slice(prefix);
        detail.extend_from_slice(name);
        detail.extend_from_slice(suffix);
        compile.with_vdbe(|vdbe| vdbe.explain(false, false, Arc::from(detail)).map(|_| ()))?;
    }
    Ok(())
}

fn with_retained_aggregate_expr<T>(
    compile: &mut CompileContext<'_, '_, '_>,
    id: core::sqliteint::ExprId,
    emit: impl FnOnce(&mut CompileContext<'_, '_, '_>, &Expr) -> DbResult<T>,
) -> DbResult<T> {
    // Code the same occurrence without adding CTE references or new subquery IDs.
    let slot = compile.expr_mut(id)?;
    let placeholder = Expr::new(slot.op, slot.origin);
    let expr = mem::replace(slot, placeholder);
    let result = emit(compile, &expr);
    *compile.expr_mut(id)? = expr;
    result
}

pub(crate) fn reset_accumulator(
    compile: &mut CompileContext<'_, '_, '_>,
    info: &mut AggInfo,
) -> DbResult<()> {
    parse_ok(compile)?;
    let count = aggregate_width(info)?;
    if count == 0 {
        return Ok(());
    }
    let first = info
        .first_register
        .ok_or_else(|| internal("missing aggregate register block"))?;
    if !info.functions.is_empty() {
        compile.with_parse(|parse| {
            parse.may_abort = true;
            Ok(())
        })?;
    }
    op(
        compile,
        Opcode::Null,
        Int(0),
        Reg(first),
        Reg(reg_offset(first, count - 1)?),
    )?;
    for function in &mut info.functions {
        if function.distinct_cursor.is_none() && function.order_by_cursor.is_none() {
            continue;
        }
        with_retained_aggregate_expr(compile, function.expr, |compile, call| {
            reset_aggregate_function(compile, function, call)
        })?;
    }
    Ok(())
}

fn reset_aggregate_function(
    compile: &mut CompileContext<'_, '_, '_>,
    function: &mut core::sqliteint::AggInfoFunc,
    call: &Expr,
) -> DbResult<()> {
    if let Some(cursor) = function.distinct_cursor {
        let Some(args) = arguments(call)?.filter(|list| list.0.len() == 1) else {
            function.distinct_cursor = None;
            return Err(error("DISTINCT aggregates must have exactly one argument"));
        };
        let key = key_info(compile, args, 1, 1)?;
        function.distinct_open = Some(emit(
            compile,
            Opcode::OpenEphemeral,
            Cursor(cursor),
            Int(0),
            Int(0),
            key,
            0,
        )?);
        if compile.tail().explain == 2 {
            let definition = Arc::clone(compile.aggregate_definition(function.expr)?);
            explain(
                compile,
                b"USE TEMP B-TREE FOR ",
                &definition.name,
                b"(DISTINCT)",
            )?;
        }
    }
    if let Some(cursor) = function.order_by_cursor {
        let layout = OrderLayout::new(function, call)?;
        let key = key_info(
            compile,
            order_keys(call)?,
            layout.key_fields(),
            layout.fields(),
        )?;
        emit(
            compile,
            Opcode::OpenEphemeral,
            Cursor(cursor),
            int_operand(layout.fields())?,
            Int(0),
            key,
            0,
        )?;
        if compile.tail().explain == 2 {
            let definition = Arc::clone(compile.aggregate_definition(function.expr)?);
            explain(
                compile,
                b"USE TEMP B-TREE FOR ",
                &definition.name,
                b"(ORDER BY)",
            )?;
        }
    }
    Ok(())
}

fn agg_step(
    compile: &mut CompileContext<'_, '_, '_>,
    definition: Arc<FuncDef>,
    first: Register,
    argc: u32,
    target: Register,
) -> DbResult<()> {
    let p5 = u16::try_from(argc).map_err(|_| internal("too many aggregate arguments"))?;
    emit(
        compile,
        Opcode::AggStep,
        Int(0),
        Reg(first),
        Reg(target),
        P4::Function(definition),
        p5,
    )?;
    Ok(())
}

pub(crate) fn finalize_agg_functions(
    compile: &mut CompileContext<'_, '_, '_>,
    info: &AggInfo,
) -> DbResult<()> {
    for (index, function) in info.functions.iter().enumerate() {
        parse_ok(compile)?;
        let call = compile.expr(function.expr)?;
        let definition = Arc::clone(compile.aggregate_definition(function.expr)?);
        let argc = width(arguments(call)?.map_or(0, |args| args.0.len()))?;
        let target = info
            .function_register(index)
            .ok_or_else(|| internal("missing aggregate function register"))?;
        if let Some(cursor) = function.order_by_cursor {
            let layout = OrderLayout::new(function, call)?;
            let first = temp_range(compile, argc)?;
            let rewind = op(compile, Opcode::Rewind, Cursor(cursor), Int(0), Int(0))?;
            let top = compile.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?;
            for arg in (0..argc).rev() {
                op(
                    compile,
                    Opcode::Column,
                    Cursor(cursor),
                    int_operand(layout.arg_start() + arg)?,
                    Reg(reg_offset(first, arg)?),
                )?;
            }
            if layout.subtype {
                let subtype = compile.with_parse(get_temp_reg)?;
                for arg in (0..argc).rev() {
                    op(
                        compile,
                        Opcode::Column,
                        Cursor(cursor),
                        int_operand(layout.subtype_start() + arg)?,
                        Reg(subtype),
                    )?;
                    op(
                        compile,
                        Opcode::SetSubtype,
                        Reg(subtype),
                        Reg(reg_offset(first, arg)?),
                        Int(0),
                    )?;
                }
                release_one(compile, subtype)?;
            }
            agg_step(compile, Arc::clone(&definition), first, argc, target)?;
            op(compile, Opcode::Next, Cursor(cursor), Address(top), Int(0))?;
            compile.with_vdbe(|vdbe| vdbe.code().jump_here(rewind))?;
            release_range(compile, first, argc)?;
        }
        emit(
            compile,
            Opcode::AggFinal,
            Reg(target),
            int_operand(argc)?,
            Int(0),
            P4::Function(definition),
            0,
        )?;
    }
    Ok(())
}

struct DirectAggregate<'a> {
    id: AggInfoId,
    info: &'a AggInfo,
    services: &'a mut dyn ExprEmitServices,
    in_trigger: bool,
}

impl DirectAggregate<'_> {
    fn emitter<'a, 'scope, 'sql, 'draft>(
        &'a mut self,
        compile: &'a mut CompileContext<'scope, 'sql, 'draft>,
    ) -> ExprEmitter<'a, 'scope, 'sql, 'draft> {
        let in_trigger = self.in_trigger;
        let mut emitter = ExprEmitter::new(compile, self);
        emitter.set_trigger_context(in_trigger);
        emitter
    }
}

impl ExprEmitServices for DirectAggregate<'_> {
    fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
        self.services.duplicate_expr(expr)
    }

    fn database_for_table(&self, compile: &CompileContext<'_, '_, '_>, table: TableId) -> DbResult<DbId> {
        self.services.database_for_table(compile, table)
    }

    fn aggregate(&self, id: AggInfoId) -> DbResult<&AggInfo> {
        if id == self.id {
            Ok(self.info)
        } else {
            self.services.aggregate(id)
        }
    }

    fn code_subselect(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        expr: &Expr,
    ) -> DbResult<Register> {
        self.services.code_subselect(compile, expr)
    }

    fn code_in(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        expr: &Expr,
        if_false: Operand,
        if_null: Operand,
        state: &mut ExprCodeState,
    ) -> DbResult<()> {
        self.services.code_in(compile, expr, if_false, if_null, state)
    }
}

/// The caller uses this result to patch the DISTINCT initialization, whose
/// instruction may be emitted either before or after the accumulator update.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DistinctBacking {
    Ephemeral(CursorId),
    Previous(Register),
    Unique,
}

fn expr_collation(compile: &mut CompileContext<'_, '_, '_>, expr: &Expr) -> DbResult<Option<P4>> {
    compile.with_collations(|parse, host| {
        Ok(host.expr_coll_seq(parse, expr)?.map(|seq| P4::Collation {
            name: Arc::from(seq.name),
            encoding: seq.encoding,
        }))
    })
}

fn filter_distinct(
    compile: &mut CompileContext<'_, '_, '_>,
    mode: DistinctMode,
    cursor: CursorId,
    skip: Label,
    arg: &Expr,
    value: Register,
) -> DbResult<DistinctBacking> {
    match mode {
        DistinctMode::Unique => Ok(DistinctBacking::Unique),
        DistinctMode::Ordered => {
            let previous = compile.alloc_registers(ONE)?;
            let coll = expr_collation(compile, arg)?.unwrap_or(P4::None);
            emit(
                compile,
                Opcode::Eq,
                Reg(value),
                Operand::Label(skip),
                Reg(previous),
                coll,
                u16::from(SQLITE_NULLEQ),
            )?;
            op(compile, Opcode::Copy, Reg(value), Reg(previous), Int(0))?;
            Ok(DistinctBacking::Previous(previous))
        }
        DistinctMode::Noop | DistinctMode::Unordered => {
            let record = compile.with_parse(get_temp_reg)?;
            emit(
                compile,
                Opcode::Found,
                Cursor(cursor),
                Operand::Label(skip),
                Reg(value),
                P4::Int32(1),
                0,
            )?;
            op(compile, Opcode::MakeRecord, Reg(value), Int(1), Reg(record))?;
            emit(
                compile,
                Opcode::IdxInsert,
                Cursor(cursor),
                Reg(record),
                Reg(value),
                P4::Int32(1),
                u16::from(OPFLAG_USESEEKRESULT),
            )?;
            release_one(compile, record)?;
            Ok(DistinctBacking::Ephemeral(cursor))
        }
    }
}

pub(crate) fn update_accumulator(
    compile: &mut CompileContext<'_, '_, '_>,
    id: AggInfoId,
    info: &mut AggInfo,
    services: &mut dyn ExprEmitServices,
    first_row: Option<Register>,
    distinct: DistinctMode,
) -> DbResult<Vec<Option<DistinctBacking>>> {
    parse_ok(compile)?;
    if info.first_register.is_none() || info.accumulator_columns > info.columns.len() {
        return Err(internal("aggregate accumulator registers are not assigned"));
    }
    let in_trigger = compile.with_parse(|parse| Ok(parse.trigger_op.is_some()))?;
    info.direct_mode = true;
    let result = emit_accumulator_update(
        compile,
        DirectAggregate {
            id,
            info,
            services,
            in_trigger,
        },
        first_row,
        distinct,
    );
    info.direct_mode = false;
    result
}

fn emit_accumulator_update(
    compile: &mut CompileContext<'_, '_, '_>,
    mut direct: DirectAggregate<'_>,
    first_row: Option<Register>,
    distinct: DistinctMode,
) -> DbResult<Vec<Option<DistinctBacking>>> {
    let info = direct.info;
    let mut storage = Vec::new();
    storage.try_reserve_exact(info.functions.len())?;
    let mut hit = None;
    for (index, function) in info.functions.iter().enumerate() {
        let backing = with_retained_aggregate_expr(compile, function.expr, |compile, call| {
            emit_aggregate_step(
                compile,
                &mut direct,
                index,
                call,
                first_row,
                distinct,
                &mut hit,
            )
        })?;
        storage.push(backing);
        parse_ok(compile)?;
    }
    let skip = if info.accumulator_columns != 0 {
        hit.or(first_row)
            .map(|reg| op(compile, Opcode::If, Reg(reg), Int(0), Int(0)))
            .transpose()?
    } else {
        None
    };
    for (index, column) in info.columns[..info.accumulator_columns].iter().enumerate() {
        let target = info
            .column_register(index)
            .ok_or_else(|| internal("missing aggregate column register"))?;
        with_retained_aggregate_expr(compile, column.expr, |compile, expr| {
            direct.emitter(compile).expr_code(Some(expr), target)
        })?;
        parse_ok(compile)?;
    }
    if let Some(skip) = skip {
        compile.with_vdbe(|vdbe| vdbe.code().jump_here_or_pop(skip))?;
    }
    Ok(storage)
}

fn emit_aggregate_step(
    compile: &mut CompileContext<'_, '_, '_>,
    direct: &mut DirectAggregate<'_>,
    index: usize,
    call: &Expr,
    first_row: Option<Register>,
    distinct: DistinctMode,
    hit: &mut Option<Register>,
) -> DbResult<Option<DistinctBacking>> {
    let info = direct.info;
    let function = &info.functions[index];
    let definition = Arc::clone(compile.aggregate_definition(function.expr)?);
    let needs_coll = definition.flags & SQLITE_FUNC_NEEDCOLL != 0;
    let mut skip = None;
    if let ExprDetail::Window(window) = &call.detail {
        if let Some(filter) = window.filter.as_deref() {
            if let Some(first_row) =
                first_row.filter(|_| needs_coll && info.accumulator_columns != 0)
            {
                let magnet = magnet_register(compile, hit)?;
                op(compile, Opcode::Copy, Reg(first_row), Reg(magnet), Int(0))?;
            }
            let label = compile.with_vdbe(|vdbe| vdbe.new_label())?;
            direct
                .emitter(compile)
                .expr_if_false(filter, Operand::Label(label), true)?;
            skip = Some(label);
        }
    }
    let args = arguments(call)?;
    let argc = width(args.map_or(0, |args| args.0.len()))?;
    let ordered = function
        .order_by_cursor
        .map(|cursor| Ok::<_, DbError>((cursor, OrderLayout::new(function, call)?)))
        .transpose()?;
    let size = ordered.map_or(argc, |(_, layout)| layout.fields() + 1);
    let first = temp_range(compile, size)?;
    let operands = if let Some((cursor, layout)) = ordered {
        direct.emitter(compile).expr_code_expr_list(
            order_keys(call)?,
            first,
            None,
            ExprCodeListFlags::DUP,
        )?;
        if layout.sequence {
            op(
                compile,
                Opcode::Sequence,
                Cursor(cursor),
                Reg(reg_offset(first, layout.keys)?),
                Int(0),
            )?;
        }
        let operands = reg_offset(first, layout.arg_start())?;
        if layout.payload {
            let args =
                args.ok_or_else(|| internal("aggregate ORDER BY payload has no arguments"))?;
            direct.emitter(compile).expr_code_expr_list(
                args,
                operands,
                None,
                ExprCodeListFlags::DUP,
            )?;
        }
        if layout.subtype {
            for arg in 0..argc {
                op(
                    compile,
                    Opcode::GetSubtype,
                    Reg(reg_offset(operands, arg)?),
                    Reg(reg_offset(first, layout.subtype_start() + arg)?),
                    Int(0),
                )?;
            }
        }
        operands
    } else {
        if let Some(args) = args {
            direct.emitter(compile).expr_code_expr_list(
                args,
                first,
                None,
                ExprCodeListFlags::DUP,
            )?;
        }
        first
    };
    let backing = if let Some(cursor) = function.distinct_cursor {
        let [arg] = args.map_or(&[][..], |args| args.0.as_slice()) else {
            return Err(error("DISTINCT aggregates must have exactly one argument"));
        };
        let label = match skip {
            Some(label) => label,
            None => {
                let label = compile.with_vdbe(|vdbe| vdbe.new_label())?;
                skip = Some(label);
                label
            }
        };
        Some(filter_distinct(
            compile, distinct, cursor, label, &arg.expr, operands,
        )?)
    } else {
        None
    };
    if let Some((cursor, layout)) = ordered {
        let record = reg_offset(first, layout.fields())?;
        let fields = int_operand(layout.fields())?;
        op(compile, Opcode::MakeRecord, Reg(first), fields, Reg(record))?;
        emit(
            compile,
            Opcode::IdxInsert,
            Cursor(cursor),
            Reg(record),
            Reg(first),
            P4::Int32(fields.as_i32()?),
            0,
        )?;
    } else {
        if needs_coll {
            let mut collation = None;
            if let Some(args) = args {
                for arg in &args.0 {
                    collation = expr_collation(compile, &arg.expr)?;
                    if collation.is_some() {
                        break;
                    }
                }
            }
            let collation = match collation {
                Some(collation) => collation,
                None => default_collation(compile)?,
            };
            let magnet = if info.accumulator_columns != 0 {
                Reg(magnet_register(compile, hit)?)
            } else {
                Int(0)
            };
            emit(
                compile,
                Opcode::CollSeq,
                magnet,
                Int(0),
                Int(0),
                collation,
                0,
            )?;
        }
        let target = info
            .function_register(index)
            .ok_or_else(|| internal("missing aggregate function register"))?;
        agg_step(compile, definition, first, argc, target)?;
    }
    release_range(compile, first, size)?;
    if let Some(skip) = skip {
        compile.resolve_label(skip)?;
    }
    Ok(backing)
}

fn magnet_register(
    compile: &mut CompileContext<'_, '_, '_>,
    hit: &mut Option<Register>,
) -> DbResult<Register> {
    match *hit {
        Some(reg) => Ok(reg),
        None => {
            let reg = compile.alloc_registers(ONE)?;
            *hit = Some(reg);
            Ok(reg)
        }
    }
}

fn default_collation(compile: &mut CompileContext<'_, '_, '_>) -> DbResult<P4> {
    use core::sqliteint::{CollationLookup, CollationLookupMode};
    let encoding: Encoding = compile.connection().encoding;
    compile.with_collations(|_, host| {
        match host.find_coll_seq(encoding, None, CollationLookupMode::Existing)? {
            CollationLookup::Callable(seq) => Ok(P4::Collation {
                name: Arc::from(seq.name),
                encoding: seq.encoding,
            }),
            _ => Err(internal("default collation is unavailable")),
        }
    })
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use std::{cmp::Ordering, sync::Mutex};

    use core::sqliteint::Index;

    use crate::{
        host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest},
        spine::CompileState,
    };
    use core::sqliteint::{
        AggInfoFunc, AuthorizerDecision, AuthorizerRequest, CollationHost, CollationLookup,
        CollationLookupMode, ConnectionId, ConnectionView, DiagnosticHost, FunctionId,
        FunctionImplementation, FunctionResolution, IndexId, IndexSample, InterruptFlag, OpenState,
        ParseTail, RaiseAction, ResolvedCollation, SchemaInitInfo, SchemaLoadState, SqlHost,
        StatementId, Token, Trigger, TriggerId, TriggerOp, UnpackedRecord, Value, VirtualTableId,
        SQLITE_SUBTYPE,
    };
    use core::vdbemem::{Mem, ValueRef};
    use storage::{
        btmutex::{BtreeGuard, BtreeId, BtreeLocks},
        btree::{
            cursor::close_cursor,
            transaction::{begin_transaction, open, BeginOptions},
            BtCursor, Btree, TransactionRequest, BTREE_MEMORY, BTREE_OMIT_JOURNAL, BTREE_SINGLE,
            BTREE_UNORDERED,
        },
    };
    use syntax::parse::{TK_COLLATE, TK_STRING};
    use vfs::{os::OpenFlags, os_unix::part_02::UnixVfs};
    use vm::{
        exec::sorter_index_schema::{
            DdlActivity, DeferredForeignKeys, IndexAccess, IndexFallback, IndexRecords,
            IndexSourceRun, IntegrityAccess, SorterIndexSchemaHost, SqlExecOptions,
        },
        vdbe::{BtreeSource, HaltContext, HaltOutcome, LockedRun, TriggerCounters},
        vdbeaux::part_02::{record_compare, record_unpack},
        vdbeint::{IndexSorterCursor, SorterHost},
        Program, ProgramBuilder, ProgramLayout, Step, SubProgram, VmHost, VmState,
    };

    fn column(cursor: u32) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.table_or_register = cursor as i32;
        expr
    }

    fn source(cursor: u32, join: JoinType) -> SrcItem {
        SrcItem {
            cursor: Some(CursorId(cursor)),
            join,
            ..SrcItem::default()
        }
    }

    fn list(exprs: impl IntoIterator<Item = Expr>) -> ExprList {
        ExprList(
            exprs
                .into_iter()
                .map(|expr| result_item(expr, None, ExprNameKind::Name))
                .collect(),
        )
    }

    #[test]
    fn on_checks_use_source_order_and_follow_correlated_subqueries() {
        use core::sqliteint::OnClauseKind;

        fn query(first: JoinType, kind: OnClauseKind, referenced: u32) -> Select {
            let mut on = term(TK_EXISTS);
            on.mark_on_origin(CursorId(41), kind);
            on.arguments = ExprArguments::Select(Box::new(Select {
                source: SrcList(vec![source(64, JoinType::INNER)]),
                result: list([column(64)]),
                predicate: Some(column(referenced)),
                ..Select::default()
            }));
            Select {
                source: SrcList(vec![
                    source(19, first),
                    source(41, JoinType::INNER),
                    source(2, JoinType::OUTER),
                ]),
                predicate: Some(on),
                flags: SelectFlags::ON_TO_WHERE,
                ..Select::default()
            }
        }

        let mut invalid = query(JoinType::LEFT_OF_RIGHT_JOIN, OnClauseKind::Inner, 2);
        assert_eq!(
            select_check_on_clauses(ParseMode::Normal, &mut invalid, |_| None)
                .unwrap_err()
                .message_bytes(),
            b"ON clause references tables to its right",
        );
        assert!(!invalid.flags.contains(SelectFlags::ON_TO_WHERE));
        select_check_on_clauses(
            ParseMode::Normal,
            &mut query(JoinType::INNER, OnClauseKind::Inner, 2),
            |_| None,
        )
        .unwrap();
        select_check_on_clauses(
            ParseMode::Normal,
            &mut query(JoinType::INNER, OnClauseKind::Outer, 41),
            |_| None,
        )
        .unwrap();
    }

    #[test]
    fn table_function_arguments_may_cross_inner_but_not_outer_join() {
        let mut first = source(4, JoinType::INNER);
        first.arguments = SourceArguments::TableFunction(list([column(2)]));
        let mut select = Select {
            source: SrcList(vec![
                first,
                source(2, JoinType::INNER),
                source(1, JoinType::OUTER),
            ]),
            ..Select::default()
        };
        select_check_on_clauses(ParseMode::Normal, &mut select, |_| None).unwrap();
        select.source.0[0].arguments = SourceArguments::TableFunction(list([column(1)]));
        assert_eq!(
            select_check_on_clauses(ParseMode::Normal, &mut select, |_| None)
                .unwrap_err()
                .message_bytes(),
            b"table-function argument references tables to its right",
        );
    }

    #[test]
    fn on_diagnostic_does_not_skip_later_table_function_walks() {
        use core::sqliteint::OnClauseKind;

        let mut on = column(3);
        on.mark_on_origin(CursorId(1), OnClauseKind::Outer);
        let mut first = source(0, JoinType::LEFT_OF_RIGHT_JOIN);
        first.arguments = SourceArguments::TableFunction(list([column(3)]));
        let mut later = source(2, JoinType::LEFT_OF_RIGHT_JOIN);
        let mut nested = term(TK_EXISTS);
        nested.arguments = ExprArguments::Select(Box::new(Select {
            source: SrcList(vec![source(4, JoinType::INNER)]),
            flags: SelectFlags::ON_TO_WHERE,
            ..Select::default()
        }));
        later.arguments = SourceArguments::TableFunction(list([nested, column(3)]));
        let mut select = Select {
            source: SrcList(vec![
                first,
                source(1, JoinType::OUTER),
                later,
                source(3, JoinType::RIGHT.union(JoinType::OUTER)),
            ]),
            predicate: Some(on),
            flags: SelectFlags::ON_TO_WHERE,
            ..Select::default()
        };
        assert_eq!(
            select_check_on_clauses(ParseMode::Normal, &mut select, |_| None)
                .unwrap_err()
                .message_bytes(),
            b"table-function argument references tables to its right",
        );
        let SourceArguments::TableFunction(args) = &select.source.0[2].arguments else {
            panic!("expected table-function arguments")
        };
        let ExprArguments::Select(nested) = &args.0[0].expr.arguments else {
            panic!("expected an argument subquery")
        };
        assert!(!nested.flags.contains(SelectFlags::ON_TO_WHERE));
    }

    #[test]
    fn having_split_retains_false_and_correlated_aggregate_terms() {
        let mut correlated = column(0);
        correlated.aggregate = Some(AggInfoId(2));
        let mut query = Select {
            predicate: Some(column(7)),
            having: Some(binary(
                TK_AND,
                integer(0),
                binary(TK_AND, column(3), correlated),
            )),
            group_by: list([column(3)]),
            ..Select::default()
        };
        having_to_where(&mut query, false, 1_000, |_, _| Ok(true)).unwrap();
        let having = query.having.unwrap();
        assert!(having.left.unwrap().always_false());
        let rest = having.right.unwrap();
        assert!(rest.left.unwrap().always_true());
        assert_eq!(rest.right.unwrap().aggregate, Some(AggInfoId(2)));
        assert_eq!(query.predicate.unwrap().right.unwrap().table_or_register, 3);
    }

    fn call(name: &[u8]) -> Expr {
        let mut call = term(TK_AGG_FUNCTION);
        call.literal = ExprLiteral::Token(name.into());
        call
    }

    #[test]
    fn count_of_union_all_preserves_limit_and_rejects_distinct_terms() {
        let mut query = Select {
            flags: SelectFlags::AGGREGATE,
            result: list([call(b"CoUnT")]),
            limit: Some(integer(1)),
            source: SrcList(vec![SrcItem {
                binding: subquery(Box::new(Select {
                    flags: SelectFlags::COMPOUND,
                    compound_op: Some(CompoundOp::UnionAll),
                    prior: Some(Box::new(Select {
                        flags: SelectFlags::DISTINCT,
                        ..Select::default()
                    })),
                    ..Select::default()
                })),
                ..SrcItem::default()
            }]),
            ..Select::default()
        };
        assert!(!count_of_view_optimization(&mut query, 1_000, |_| panic!(
            "ineligible query was copied"
        ))
        .unwrap());
        let SourceBinding::Subquery(sub) = &mut query.source.0[0].binding else {
            panic!("expected subquery")
        };
        sub.select
            .prior
            .as_mut()
            .unwrap()
            .flags
            .remove(SelectFlags::DISTINCT);
        assert!(count_of_view_optimization(&mut query, 1_000, |_| Ok(call(b"CoUnT"))).unwrap());
        assert!(query.source.0.is_empty());
        assert!(query.limit.unwrap().always_true());
        let addition = &query.result.0[0].expr;
        assert_eq!(opcode(addition), TK_PLUS);
        for scalar in [
            addition.left.as_ref().unwrap(),
            addition.right.as_ref().unwrap(),
        ] {
            let ExprArguments::Select(select) = &scalar.arguments else {
                panic!("expected scalar subquery")
            };
            assert!(select.prior.is_none());
            assert_eq!(token(&select.result.0[0].expr), Some(&b"CoUnT"[..]));
        }
    }

    #[test]
    fn cte_materialization_precedes_even_the_single_source_coroutine_case() {
        let sources = SrcList(vec![SrcItem {
            name: Some(b"data".as_slice().into()),
            table: Some(TableId(3)),
            binding: subquery(Box::default()),
            cte_use: Some(core::sqliteint::CteUseId(0)),
            ..SrcItem::default()
        }]);
        let mut cte = CteUse {
            uses: 2,
            ..CteUse::default()
        };
        let can_run = |cte: &CteUse, flags| {
            from_clause_term_can_be_coroutine(
                &sources,
                0,
                SelectFlags::default(),
                flags,
                |_| Ok(cte),
                |_| Ok(None),
            )
            .unwrap()
        };
        assert!(!can_run(&cte, 0));
        cte.materialization = Materialization::No;
        assert!(can_run(&cte, 0));
        assert!(!can_run(&cte, Optimization::Coroutines.mask()));
    }

    #[test]
    fn ddl_virtual_table_risk_distinguishes_all_three_levels() {
        assert!(check_vtab_risk(VtabRisk::Low, false, b"tab").is_ok());
        assert!(check_vtab_risk(VtabRisk::Normal, true, b"tab").is_ok());
        for (risk, trusted) in [(VtabRisk::Normal, false), (VtabRisk::High, true)] {
            let error = check_vtab_risk(risk, trusted, b"\xff").unwrap_err();
            assert_eq!(
                error.message_bytes(),
                b"unsafe use of virtual table \"\xff\""
            );
        }
    }

    struct PrepFixture {
        tables: [Table; 2],
        typed: Vec<TableId>,
    }

    impl SelectPrepServices for PrepFixture {
        fn convert_compound(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &mut Select,
        ) -> DbResult<()> {
            panic!("unexpected compound SELECT")
        }
        fn resolve_cte(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &mut SelectExpansion,
            _: &mut SrcItem,
        ) -> DbResult<bool> {
            panic!("unexpected CTE")
        }
        fn lookup_table(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &SrcItem,
        ) -> DbResult<(DbId, TableId)> {
            panic!("unexpected catalog lookup")
        }
        fn copy_view(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: DbId,
            _: TableId,
        ) -> DbResult<Box<Select>> {
            panic!("unexpected view")
        }
        fn expand_subquery(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &mut SrcItem,
        ) -> DbResult<()> {
            panic!("fixture subqueries already have transient descriptors")
        }
        fn lookup_index(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &mut SrcItem,
        ) -> DbResult<()> {
            panic!("unexpected index lookup")
        }
        fn process_join(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &mut Select,
        ) -> DbResult<()> {
            Ok(())
        }
        fn source_table<'a>(
            &'a self,
            _: &'a mut CompileContext<'_, '_, '_>,
            source: &SrcItem,
        ) -> DbResult<(&'a Table, Option<DbId>)> {
            Ok((&self.tables[source.table.unwrap().0 as usize], None))
        }
        fn rowid_alias<'a>(&self, _: &'a Table) -> Option<&'a [u8]> {
            panic!("unexpected rowid")
        }
        fn match_nested_name(&self, _: &ExprListItem, _: &[u8]) -> bool {
            panic!("unexpected nested join")
        }
        fn unmap_star_token(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &Expr,
        ) -> DbResult<()> {
            panic!("unexpected token unmapping")
        }
        fn resolve_select_names(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            query: &mut Select,
            _: &mut ResolverScopes<'_>,
            _: Option<NameContextId>,
        ) -> DbResult<()> {
            assert!(query.result.0.iter().all(|item| !wildcard(&item.expr)));
            query.flags.insert(SelectFlags::RESOLVED);
            for item in &mut query.source.0 {
                let SourceBinding::Subquery(sub) = &mut item.binding else {
                    panic!("missing subquery")
                };
                assert!(sub.select.flags.contains(SelectFlags::EXPANDED));
                sub.select.flags.insert(SelectFlags::RESOLVED);
            }
            Ok(())
        }
        fn subquery_column_types(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            table: TableId,
            query: &Select,
            _: Affinity,
        ) -> DbResult<()> {
            assert!(query
                .flags
                .contains(SelectFlags::RESOLVED.union(SelectFlags::HAS_TYPE_INFO)));
            self.typed.push(table);
            Ok(())
        }
    }

    fn fixture_table(name: &[u8]) -> Table {
        use core::sqliteint::{Column, SchemaId, SchemaRoot, TableKind};

        let col = |name: &[u8], flags| Column {
            name: name.into(),
            declared_type: None,
            standard_type: Default::default(),
            collation: None,
            affinity: Affinity::None,
            not_null: core::sqliteint::ConflictAction::None,
            size_estimate: 0,
            name_hash: 0,
            default_index: None,
            flags,
        };
        Table {
            name: name.into(),
            columns: vec![
                col(b"id", ColumnFlags::default()),
                col(b"secret", ColumnFlags::HIDDEN),
            ],
            indexes: Vec::new(),
            affinities: Vec::new(),
            checks_or_view_column_names: ExprList::default(),
            root: SchemaRoot::Unassigned,
            flags: TableFlags::EPHEMERAL.union(TableFlags::NO_VISIBLE_ROWID),
            integer_primary_key_column: None,
            non_virtual_columns: 2,
            row_estimate: 0,
            row_size_estimate: 0,
            key_conflict: core::sqliteint::ConflictAction::None,
            kind: TableKind::View {
                select: Box::default(),
            },
            triggers: Vec::new(),
            schema: SchemaId(0),
            column_hashes: [0; 16],
        }
    }

    #[test]
    fn right_join_wildcard_exposes_merged_using_column_but_qualified_star_does_not_merge() {
        use core::sqliteint::{IdList, IdListItem};

        let mut host = AggregateHost::new();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 1000);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
        let source = |table, join, on_or_using| SrcItem {
            table: Some(TableId(table)),
            binding: subquery(Box::new(Select {
                result: list([integer(1), integer(2)]),
                ..Select::default()
            })),
            join,
            on_or_using,
            ..SrcItem::default()
        };
        let mut query = Select {
            result: list([
                term(TK_ASTERISK),
                binary(
                    TK_DOT,
                    identifier(b"R", ExprOrigin::Offset(9)).unwrap(),
                    term(TK_ASTERISK),
                ),
            ]),
            source: SrcList(vec![
                source(0, JoinType::LEFT_OF_RIGHT_JOIN, OnOrUsing::None),
                source(
                    1,
                    JoinType::OUTER.union(JoinType::RIGHT),
                    OnOrUsing::Using(IdList(vec![IdListItem {
                        name: b"ID".as_slice().into(),
                    }])),
                ),
            ]),
            ..Select::default()
        };
        let mut services = PrepFixture {
            tables: [fixture_table(b"l"), fixture_table(b"r")],
            typed: Vec::new(),
        };
        select_prep(
            &mut compile,
            &mut services,
            &mut query,
            &mut ResolverScopes::default(),
            None,
        )
        .unwrap();
        assert_eq!(services.typed, [TableId(0), TableId(1)]);
        assert_eq!(query.source.0[1].cursor, Some(CursorId(1)));
        let [merged, qualified] = query.result.0.as_slice() else {
            panic!("expected exactly two visible columns")
        };
        assert_eq!(opcode(&merged.expr), TK_ID);
        assert_eq!(token(&merged.expr), Some(&b"id"[..]));
        assert_eq!(opcode(&qualified.expr), TK_DOT);
        let table_dot = qualified.expr.right.as_deref().unwrap();
        assert_eq!(token(table_dot.left.as_deref().unwrap()), Some(&b"r"[..]));
        select_prep(
            &mut compile,
            &mut services,
            &mut query,
            &mut ResolverScopes::default(),
            None,
        )
        .unwrap();
        assert_eq!(services.typed.len(), 2);
    }

    struct AggregateHost {
        function: FuncDef,
        init: SchemaInitInfo,
    }

    impl AggregateHost {
        fn new() -> Self {
            Self {
                init: SchemaInitInfo::default(),
                function: FuncDef {
                    name: Arc::from(&b"f"[..]),
                    arity: 1,
                    encoding: Encoding::Utf8,
                    flags: 0,
                    implementation: FunctionImplementation::Aggregate {
                        step: Arc::new(|_, _| panic!("unexpected aggregate step")),
                        finalize: Arc::new(|_| panic!("unexpected aggregate finalization")),
                        window: None,
                    },
                    destructor: None,
                },
            }
        }
    }

    impl CompileHost for AggregateHost {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &[],
                encoding: Encoding::Utf8,
                flags: Default::default(),
                db_flags: Default::default(),
                disabled_optimizations: 0,
                limits: &core::sqlitelimit::HARD_LIMITS,
                schema_load: &self.init,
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
            assert_eq!((name, arity), (&b"f"[..], 1));
            FunctionResolution::Callable(&self.function)
        }
        fn function_id(&self, _: &FuncDef) -> DbResult<FunctionId> {
            Ok(FunctionId(0))
        }
        fn schema(&self, _: DbId) -> DbResult<CatalogSchema<'_>> {
            panic!("unexpected schema lookup")
        }
        fn table(&self, _: TableId) -> DbResult<&Table> {
            panic!("unexpected table lookup")
        }
        fn index(&self, _: IndexId) -> DbResult<&Index> {
            panic!("unexpected index lookup")
        }
        fn trigger(&self, _: TriggerId) -> DbResult<&Trigger> {
            panic!("unexpected trigger lookup")
        }
        fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]> {
            panic!("unexpected statistics lookup")
        }
        fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()> {
            panic!("unexpected catalog mutation")
        }
        fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>> {
            panic!("unexpected binding lookup")
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            self
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self
        }
        fn authorize(&mut self, _: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            panic!("unexpected authorization")
        }
        fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId> {
            panic!("unexpected virtual source")
        }
        fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan> {
            panic!("unexpected virtual plan")
        }
        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            panic!("unexpected schema load")
        }
        fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            panic!("unexpected temp database")
        }
        fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()> {
            panic!("unexpected encoding change")
        }
        fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()> {
            panic!("unexpected flags change")
        }
        fn sql_host(&mut self) -> &mut dyn SqlHost {
            panic!("unexpected SQL host")
        }
    }

    impl DiagnosticHost for AggregateHost {
        fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }
        fn report_error(&mut self, _: ResultCode, _: u32, _: &str) -> ResultCode {
            unreachable!()
        }
        fn corrupt_error(&mut self, _: u32) -> ResultCode {
            unreachable!()
        }
        fn misuse_error(&mut self, _: u32) -> ResultCode {
            unreachable!()
        }
        fn cantopen_error(&mut self, _: u32) -> ResultCode {
            unreachable!()
        }
        fn error_msg(&mut self, _: &mut Parse<'_>, error: DbError) {
            panic!("unexpected compilation error: {error}")
        }
        fn error_to_parser(&mut self, _: &mut Parse<'_>, _: ResultCode) -> ResultCode {
            unreachable!()
        }
        fn err_str(&self, _: ResultCode) -> &'static str {
            unreachable!()
        }
        fn error(&mut self, _: ResultCode) {
            unreachable!()
        }
        fn error_clear(&mut self) {
            unreachable!()
        }
        fn error_with_msg(&mut self, _: DbError) {
            unreachable!()
        }
        fn system_error(&mut self, _: ResultCode) {
            unreachable!()
        }
        fn record_error_byte_offset(&mut self, _: Option<usize>) {
            unreachable!()
        }
        fn record_error_offset_of_expr(&mut self, _: &Expr) {
            unreachable!()
        }
        fn api_exit(&mut self, _: ResultCode) -> ResultCode {
            unreachable!()
        }
    }

    fn test_collation(name: &[u8]) -> ResolvedCollation<'static> {
        let (name, compare): (&[u8], &core::sqliteint::CollationComparator) = match name {
            b"BINARY" => (b"BINARY", &<[u8]>::cmp),
            b"NOCASE" => (b"NOCASE", &|left, right| {
                core::util::str_i_cmp(left, right).cmp(&0)
            }),
            _ => panic!("unexpected collation name"),
        };
        ResolvedCollation {
            name,
            encoding: Encoding::Utf8,
            aligned: false,
            compare,
        }
    }

    impl CollationHost for AggregateHost {
        fn expr_nn_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            let name = if opcode(expr) == TK_COLLATE {
                token(expr).expect("COLLATE without a name")
            } else {
                b"BINARY"
            };
            Ok(test_collation(name))
        }
        fn find_coll_seq(
            &mut self,
            _: Encoding,
            _: Option<&[u8]>,
            _: CollationLookupMode,
        ) -> DbResult<CollationLookup<'_>> {
            unreachable!()
        }
        fn locate_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &[u8],
            _: SchemaLoadState,
        ) -> DbResult<CollationLookup<'_>> {
            unreachable!()
        }
        fn expr_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<Option<ResolvedCollation<'_>>> {
            Ok((opcode(expr) == TK_COLLATE)
                .then(|| test_collation(token(expr).expect("COLLATE without a name"))))
        }
        fn expr_coll_seq_match(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<bool> {
            unreachable!()
        }
        fn expr_compare_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            unreachable!()
        }
        fn binary_compare_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
            _: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            unreachable!()
        }
        fn binary_compare(&self, _: &[u8], _: &[u8]) -> Ordering {
            unreachable!()
        }
        fn is_binary(&self, _: Option<ResolvedCollation<'_>>) -> bool {
            unreachable!()
        }
        fn expr_add_collate_token(
            &mut self,
            _: &mut Parse<'_>,
            _: Expr,
            _: Token<'_>,
            _: bool,
        ) -> DbResult<Expr> {
            unreachable!()
        }
        fn expr_add_collate_string(
            &mut self,
            _: &mut Parse<'_>,
            _: Expr,
            _: &[u8],
        ) -> DbResult<Expr> {
            unreachable!()
        }
        fn expr_skip_collate<'a>(&self, _: &'a Expr) -> &'a Expr {
            unreachable!()
        }
        fn expr_skip_collate_and_likely<'a>(&self, _: &'a Expr) -> &'a Expr {
            unreachable!()
        }
    }

    struct Code;

    impl ExprEmitServices for Code {
        fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
            let mut copy = Expr::new(expr.op, expr.origin);
            copy.flags = expr.flags;
            copy.op2 = expr.op2;
            copy.affinity = expr.affinity;
            copy.table_or_register = expr.table_or_register;
            copy.column_or_variable = expr.column_or_variable;
            copy.literal = match &expr.literal {
                ExprLiteral::Token(bytes) => ExprLiteral::Token(bytes.clone()),
                ExprLiteral::Integer(value) => ExprLiteral::Integer(*value),
                ExprLiteral::None => ExprLiteral::None,
            };
            copy.left = expr
                .left
                .as_deref()
                .map(|child| self.duplicate_expr(child).map(Box::new))
                .transpose()?;
            copy.right = expr
                .right
                .as_deref()
                .map(|child| self.duplicate_expr(child).map(Box::new))
                .transpose()?;
            if let ExprArguments::List(args) = &expr.arguments {
                let mut out = ExprList::default();
                for arg in &args.0 {
                    out.0.push(result_item(
                        self.duplicate_expr(&arg.expr)?,
                        None,
                        ExprNameKind::Name,
                    ));
                }
                copy.arguments = ExprArguments::List(out);
            }
            Ok(copy)
        }
        fn database_for_table(&self, _: &CompileContext<'_, '_, '_>, _: TableId) -> DbResult<DbId> {
            panic!("unexpected table lookup")
        }
        fn aggregate(&self, _: AggInfoId) -> DbResult<&AggInfo> {
            panic!("unexpected aggregate lookup")
        }
        fn code_subselect(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &Expr,
        ) -> DbResult<Register> {
            panic!("unexpected subquery")
        }
        fn code_in(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &Expr,
            _: Operand,
            _: Operand,
            _: &mut ExprCodeState,
        ) -> DbResult<()> {
            panic!("unexpected IN expression")
        }
    }

    impl AggregateAst for Code {
        fn duplicate_full(&mut self, expr: &Expr) -> DbResult<Expr> {
            self.duplicate_expr(expr)
        }

        fn affinity(&mut self, _: &CompileContext<'_, '_, '_>, _: &Expr) -> DbResult<Affinity> {
            Ok(Affinity::None)
        }
    }

    #[test]
    fn indexed_aggregate_rebuilds_argument_columns_before_assigning_registers() {
        use core::sqliteint::{AggInfoColumn, IndexedExpr};

        let mut host = AggregateHost::new();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 1000);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
        let table = TableId(5);
        let data_cursor = compile.alloc_cursors(ONE).unwrap();
        let index_cursor = compile.alloc_cursors(ONE).unwrap();
        let make_expr = |cursor: i32| {
            let mut reference = column(0);
            reference.table_or_register = cursor;
            binary(TK_PLUS, reference, integer(2))
        };
        compile
            .with_parse(|p| {
                p.indexed_exprs.push(IndexedExpr {
                    expr: make_expr(-1),
                    table_cursor: data_cursor,
                    index_cursor,
                    index_column: 4,
                    maybe_null_row: false,
                    affinity: Affinity::Blob,
                });
                Ok(())
            })
            .unwrap();
        let mut call = call(b"f");
        call.arguments = ExprArguments::List(list([make_expr(data_cursor.0 as i32)]));
        let id = compile.store_expr(call).unwrap();
        let mut info = AggInfo {
            columns: vec![AggInfoColumn {
                table,
                expr: compile.store_expr(column(data_cursor.0)).unwrap(),
                cursor: data_cursor,
                column: 0,
                sorter_column: 3,
            }],
            sorting_columns: 4,
            functions: vec![AggInfoFunc {
                expr: id,
                function: FunctionId(0),
                distinct_cursor: None,
                distinct_open: None,
                order_by_cursor: None,
                order_by_payload: false,
                order_by_unique: false,
                use_subtype: false,
            }],
            ..AggInfo::default()
        };
        let mut data = source(data_cursor.0, JoinType::INNER);
        data.table = Some(table);
        let sources = SrcList(vec![data]);
        let group = list([column(data_cursor.0)]);
        let agg_id = AggInfoId(0);
        let mut scope = AggregateScope {
            sources: &sources,
            id: agg_id,
            info: &mut info,
            group_by: Some(&group),
            mode: AggregateAnalysisMode::Discover,
        };
        optimize_aggregate_use_of_indexed_expr(&mut compile, &mut Code, &mut scope).unwrap();
        assert_eq!(scope.mode, AggregateAnalysisMode::Discover);
        assert_eq!(info.sorting_columns, 2);
        let [column] = info.columns.as_slice() else {
            panic!("expected just the indexed expression")
        };
        assert_eq!((column.cursor, column.column), (index_cursor, 4));
        aggregate_convert_indexed_expr_ref_to_column(&mut compile, agg_id, &info, &Code).unwrap();
        let args = arguments(compile.expr(id).unwrap()).unwrap().unwrap();
        assert_eq!(opcode(&args.0[0].expr), TK_AGG_COLUMN);
        assert_eq!(args.0[0].expr.table_or_register, index_cursor.0 as i32);
    }

    #[derive(Default)]
    struct AggregateVm<'a> {
        interrupt: InterruptFlag,
        trees: Vec<(&'a mut Btree, &'a BtreeGuard<'a>)>,
        opened: usize,
        records: AggregateRecords,
        allow_unordered: bool,
    }

    impl VmHost for AggregateVm<'_> {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }
        fn sorter_index_schema_host(&mut self) -> DbResult<&mut dyn SorterIndexSchemaHost> {
            Ok(self)
        }
        fn sorter_host(&mut self) -> DbResult<&mut dyn SorterHost> {
            Ok(self)
        }
        fn open_transient_btree(&mut self, flags: u8) -> DbResult<BtreeId> {
            let flags = if self.allow_unordered { flags & !BTREE_UNORDERED } else { flags };
            assert_eq!(flags, BTREE_OMIT_JOURNAL | BTREE_SINGLE);
            let id = self.trees[self.opened].0.id();
            self.opened += 1;
            Ok(id)
        }
        fn with_btree_source(&mut self, _: BtreeSource, run: &mut LockedRun<'_>) -> DbResult<()> {
            run(self);
            Ok(())
        }
        fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
            let (tree, guard) = self.trees[..self.opened]
                .iter_mut()
                .find(|(tree, _)| source == BtreeSource::Transient(tree.id()))
                .expect("unknown transient index");
            Ok((tree, guard))
        }
        fn close_btree_cursor(&mut self, source: BtreeSource, cursor: BtCursor) -> DbResult<()> {
            let (tree, guard) = self.btree(source)?;
            close_cursor(tree, guard, cursor).map(drop)
        }
        fn resolve_collation(
            &mut self,
            name: &[u8],
            encoding: Encoding,
        ) -> DbResult<ResolvedCollation<'_>> {
            assert_eq!(encoding, Encoding::Utf8);
            Ok(self.records.collation(name))
        }
        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }
        fn publish_trigger_changes(&mut self, changes: i64) {
            assert_eq!(changes, 0);
        }
        fn restore_trigger_counters(&mut self, counters: TriggerCounters) {
            assert_eq!(counters, TriggerCounters::default());
        }
        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }
    }

    impl SorterHost for AggregateVm<'_> {
        fn open_sorter(
            &mut self,
            key: Arc<KeyInfo>,
            stable_prefix: Option<std::num::NonZeroU16>,
        ) -> DbResult<Box<dyn IndexSorterCursor>> {
            let replace_binary = self.records.replace_binary;
            crate::delete::tests::execution::memory_sorter(
                key,
                stable_prefix,
                Arc::new(move |name, encoding, left, right| {
                    assert_eq!(encoding, Encoding::Utf8);
                    let records = AggregateRecords { replace_binary };
                    Ok((records.collation(name).compare)(left.bytes, right.bytes))
                }),
            )
        }
    }

    impl SorterIndexSchemaHost for AggregateVm<'_> {
        fn with_index_source(
            &mut self,
            _: BtreeSource,
            run: &mut IndexSourceRun<'_>,
        ) -> DbResult<()> {
            run(self);
            Ok(())
        }
        fn index_access(&mut self, source: BtreeSource) -> DbResult<IndexAccess<'_>> {
            let (tree, guard) = self.trees[..self.opened]
                .iter_mut()
                .find(|(tree, _)| source == BtreeSource::Transient(tree.id()))
                .expect("unknown transient index");
            Ok(IndexAccess {
                tree,
                guard,
                records: &self.records,
            })
        }
        fn integrity_access(&mut self, _: DbId, _: i32) -> DbResult<IntegrityAccess<'_>> {
            unreachable!()
        }
        fn index_fallback(&self, _: IndexId) -> DbResult<IndexFallback> {
            unreachable!()
        }
        fn ddl_activity(&self) -> DdlActivity {
            unreachable!()
        }
        fn other_writer(&self, _: DbId, _: u32) -> DbResult<bool> {
            unreachable!()
        }
        fn root_page_moved(&mut self, _: DbId, _: u32, _: u32) -> DbResult<()> {
            unreachable!()
        }
        fn sql_exec(&mut self, _: &[u8], _: SqlExecOptions) -> DbResult<()> {
            unreachable!()
        }
        fn parse_schema(
            &mut self,
            _: DbId,
            _: Option<&[u8]>,
            _: u16,
            _: Option<u32>,
        ) -> DbResult<usize> {
            unreachable!()
        }
        fn reset_all_schemas_and_expire(&mut self) {
            unreachable!()
        }
        fn load_analysis(&mut self, _: DbId) -> DbResult<()> {
            unreachable!()
        }
        fn unlink_schema_object(
            &mut self,
            _: DbId,
            _: vm::exec::sorter_index_schema::SchemaObject,
            _: &[u8],
        ) -> DbResult<()> {
            unreachable!()
        }
        fn statement_expired(&self) -> bool {
            false
        }
        fn writable_schema(&self) -> bool {
            false
        }
        fn fk_counters(&mut self) -> &mut DeferredForeignKeys {
            unreachable!()
        }
        fn trigger_depth_limit(&self) -> usize {
            1
        }
        fn length_limit(&self) -> usize {
            core::sqlitelimit::HARD_LIMITS[0] as usize
        }
        fn result_encoding(&self) -> Encoding {
            Encoding::Utf8
        }
    }

    #[derive(Default)]
    struct AggregateRecords {
        replace_binary: bool,
    }

    impl AggregateRecords {
        fn collation(&self, name: &[u8]) -> ResolvedCollation<'static> {
            if self.replace_binary && name == b"BINARY" {
                ResolvedCollation {
                    name: b"BINARY",
                    ..test_collation(b"NOCASE")
                }
            } else {
                test_collation(name)
            }
        }
    }

    impl IndexRecords for AggregateRecords {
        fn unpack(
            &self,
            key: &KeyInfo,
            record: &[u8],
            limit: usize,
            out: &mut Vec<Value>,
        ) -> DbResult<()> {
            record_unpack(key, record, out)?;
            out.truncate(limit);
            Ok(())
        }
        fn compare(&self, record: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
            record_compare(record, key, &mut |name, encoding, left, right| {
                assert_eq!(encoding, Encoding::Utf8);
                Ok((self.collation(name).compare)(left.bytes, right.bytes))
            })
        }
        fn equal_field(&self, _: &KeyInfo, _: usize, _: &Value, _: &Value) -> DbResult<bool> {
            unreachable!()
        }
    }

    pub(crate) fn run_ephemeral_row(program: Arc<Program>, replace_binary: bool) -> Vec<Value> {
        let mut rows = run_ephemeral_rows(program, replace_binary);
        assert_eq!(rows.len(), 1);
        rows.pop().unwrap()
    }

    pub(crate) fn run_ephemeral_rows(
        program: Arc<Program>,
        replace_binary: bool,
    ) -> Vec<Vec<Value>> {
        let count = program
            .instructions()
            .iter()
            .filter(|op| op.opcode == Opcode::OpenEphemeral)
            .count();
        let mut locks = BtreeLocks::default();
        let mut trees = (0..count)
            .map(|_| {
                open(
                    &mut locks,
                    Arc::new(UnixVfs::default()),
                    None,
                    BTREE_MEMORY | BTREE_OMIT_JOURNAL | BTREE_SINGLE,
                    OpenFlags::READ_WRITE | OpenFlags::CREATE,
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        let guards = trees
            .iter()
            .map(|tree| tree.enter(&locks).unwrap())
            .collect::<Vec<_>>();
        let mut host = AggregateVm {
            trees: trees.iter_mut().zip(&guards).collect(),
            records: AggregateRecords { replace_binary },
            allow_unordered: true,
            ..AggregateVm::default()
        };
        for (tree, guard) in &mut host.trees {
            begin_transaction(
                tree,
                guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default(),
            )
            .unwrap();
        }
        let mut vm = VmState::new(program, &host).unwrap();
        let mut rows = Vec::new();
        loop {
            match vm.step(&mut host).unwrap() {
                Step::Row(row) => rows.push(
                    row.iter_mut()
                        .map(|cell| mem::take(cell).into_value().unwrap())
                        .collect(),
                ),
                Step::Done => return rows,
                _ => panic!("unexpected VM suspension"),
            }
        }
    }

    fn lower_raise_argument(trigger_op: Option<TriggerOp>) -> DbResult<Arc<Program>> {
        let mut host = AggregateHost::new();
        let mut parse = Parse {
            trigger_op,
            ..Parse::default()
        };
        let mut state = CompileState::new(&mut host, &mut parse, 1000);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
        let mut message = term(TK_STRING);
        message.literal = ExprLiteral::Token(b"blocked".as_slice().into());
        let mut raise = Expr::new(ExprOp::Raise(RaiseAction::Abort), message.origin);
        raise.left = Some(Box::new(message));
        let mut call = call(b"f");
        call.arguments = ExprArguments::List(list([raise]));
        let (function, definition) = compile.retain_aggregate_overload(b"f", 1)?;
        let expr = compile.store_expr(call)?;
        compile.store_aggregate_definition(expr, definition)?;
        let mut info = AggInfo {
            functions: vec![AggInfoFunc {
                expr,
                function,
                distinct_cursor: None,
                distinct_open: None,
                order_by_cursor: None,
                order_by_payload: false,
                order_by_unique: false,
                use_subtype: false,
            }],
            ..AggInfo::default()
        };
        assign_aggregate_registers(&mut compile, &mut info)?;
        reset_accumulator(&mut compile, &mut info)?;
        let result = update_accumulator(
            &mut compile,
            AggInfoId(0),
            &mut info,
            &mut Code,
            None,
            DistinctMode::Noop,
        );
        assert!(!info.direct_mode);
        result?;
        finalize_agg_functions(&mut compile, &info)?;
        op(&mut compile, Opcode::Halt, Int(0), Int(0), Int(0))?;
        let tail = compile.into_tail();
        Ok(state
            .finish(b"", tail, false, false, false)?
            .unwrap()
            .program)
    }

    #[test]
    fn raise_in_aggregate_argument_aborts_the_trigger_at_runtime() {
        let Err(error) = lower_raise_argument(None) else {
            panic!("RAISE compiled outside a trigger")
        };
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"RAISE() may only be used within a trigger-program"
        );

        let program = lower_raise_argument(Some(TriggerOp::Insert)).unwrap();
        let mut main = ProgramBuilder::new(ProgramLayout {
            registers: 1,
            ..ProgramLayout::default()
        });
        let id = main
            .add_subprogram(SubProgram {
                program,
                trigger: Some(TriggerId(0)),
            })
            .unwrap();
        main.emit(Instruction {
            p4: P4::SubProgram(id),
            ..Instruction::new(Opcode::Program, 0, 0, 1)
        })
        .unwrap();
        main.emit(Instruction::new(Opcode::Halt, 0, 0, 0)).unwrap();
        let mut host = AggregateVm::default();
        let mut vm = VmState::new(Arc::new(main.finish().unwrap()), &host).unwrap();
        let Err(error) = vm.step(&mut host) else {
            panic!("aggregate argument did not abort the trigger")
        };
        assert_eq!(error.code, ResultCode::CONSTRAINT_TRIGGER);
        assert_eq!(error.message_bytes(), b"blocked");
    }

    #[test]
    fn ordered_distinct_aggregate_replays_subtyped_payloads_and_resets_each_group() {
        let mut host = AggregateHost::new();
        let calls = Arc::new(Mutex::new(Vec::new()));
        let trace = Arc::clone(&calls);
        host.function.flags = SQLITE_SUBTYPE;
        host.function.implementation = FunctionImplementation::Aggregate {
            step: Arc::new(move |ctx, args| {
                let [arg] = args else {
                    panic!("expected one aggregate argument")
                };
                let cell = arg.copy_cell().unwrap();
                let ValueRef::Integer(value) = cell.value_ref().unwrap() else {
                    panic!("expected an integer aggregate argument")
                };
                trace.lock().unwrap().push((value, arg.subtype()));
                let state = ctx.aggregate_state().get_or_insert_with(|| Box::new(0_i64));
                *state.downcast_mut::<i64>().unwrap() += value;
            }),
            finalize: Arc::new(|ctx| {
                let sum = ctx
                    .aggregate_state()
                    .take()
                    .unwrap()
                    .downcast::<i64>()
                    .unwrap();
                ctx.set_result(Value::Integer(*sum));
            }),
            window: None,
        };
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 1000);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
        let inputs = compile
            .alloc_registers(NonZeroU32::new(4).unwrap())
            .unwrap();
        let value = reg_offset(inputs, 1).unwrap();
        let subtype = reg_offset(inputs, 2).unwrap();
        let return_pc = reg_offset(inputs, 3).unwrap();
        let arg = |reg: Register, original| {
            let mut expr = Expr::new(ExprOp::Register, ExprOrigin::Offset(0));
            expr.table_or_register = reg.0 as i32;
            expr.op2 = original;
            expr
        };
        let mut collation = term(TK_COLLATE);
        collation.literal = ExprLiteral::Token(b"NOCASE".as_slice().into());
        collation.left = Some(Box::new(arg(inputs, TK_STRING)));
        let mut order = term(TK_ORDER);
        order.arguments = ExprArguments::List(list([collation]));
        let mut call = call(b"f");
        call.arguments = ExprArguments::List(list([arg(value, TK_INTEGER)]));
        call.left = Some(Box::new(order));
        let distinct = compile.alloc_cursors(ONE).unwrap();
        let order = compile.alloc_cursors(ONE).unwrap();
        let (function, definition) = compile.retain_aggregate_overload(b"f", 1).unwrap();
        let expr = compile.store_expr(call).unwrap();
        compile.store_aggregate_definition(expr, definition).unwrap();
        let mut info = AggInfo {
            functions: vec![AggInfoFunc {
                expr,
                function,
                distinct_cursor: Some(distinct),
                distinct_open: None,
                order_by_cursor: Some(order),
                order_by_payload: true,
                order_by_unique: false,
                use_subtype: true,
            }],
            ..AggInfo::default()
        };
        assign_aggregate_registers(&mut compile, &mut info).unwrap();
        compile.with_vdbe(|v| v.set_num_columns(1)).unwrap();
        let update = compile.with_vdbe(|v| v.new_label()).unwrap();
        for rows in [
            &[
                (b"Z", 10, Some(1)),
                (b"a", 30, Some(2)),
                (b"A", 20, Some(3)),
                (b"0", 30, Some(4)),
                (b"b", 40, None),
            ][..],
            &[
                (b"B", 20, Some(5)),
                (b"b", 50, Some(6)),
                (b"A", 60, Some(7)),
                (b"a", 60, Some(8)),
            ],
        ] {
            reset_accumulator(&mut compile, &mut info).unwrap();
            for &(key, number, tag) in rows {
                compile
                    .with_vdbe(|v| v.code().emit_load_string(inputs, key))
                    .unwrap();
                op(
                    &mut compile,
                    Opcode::Integer,
                    Int(number),
                    Reg(value),
                    Int(0),
                )
                .unwrap();
                if let Some(tag) = tag {
                    op(
                        &mut compile,
                        Opcode::Integer,
                        Int(tag),
                        Reg(subtype),
                        Int(0),
                    )
                    .unwrap();
                    op(
                        &mut compile,
                        Opcode::SetSubtype,
                        Reg(subtype),
                        Reg(value),
                        Int(0),
                    )
                    .unwrap();
                }
                op(
                    &mut compile,
                    Opcode::Gosub,
                    Reg(return_pc),
                    Operand::Label(update),
                    Int(0),
                )
                .unwrap();
            }
            finalize_agg_functions(&mut compile, &info).unwrap();
            op(
                &mut compile,
                Opcode::ResultRow,
                Reg(info.function_register(0).unwrap()),
                Int(1),
                Int(0),
            )
            .unwrap();
        }
        op(&mut compile, Opcode::Halt, Int(0), Int(0), Int(0)).unwrap();
        compile.resolve_label(update).unwrap();
        update_accumulator(
            &mut compile,
            AggInfoId(0),
            &mut info,
            &mut Code,
            None,
            DistinctMode::Unordered,
        )
        .unwrap();
        op(&mut compile, Opcode::Return, Reg(return_pc), Int(0), Int(0)).unwrap();
        let tail = compile.into_tail();
        let code = state
            .finish(b"", tail, false, false, false)
            .unwrap()
            .unwrap();

        let mut locks = BtreeLocks::default();
        let mut open_index = || {
            open(
                &mut locks,
                Arc::new(UnixVfs::default()),
                None,
                BTREE_MEMORY | BTREE_OMIT_JOURNAL | BTREE_SINGLE,
                OpenFlags::READ_WRITE | OpenFlags::CREATE,
            )
            .unwrap()
        };
        let mut distinct_tree = open_index();
        let mut order_tree = open_index();
        let distinct_guard = distinct_tree.enter(&locks).unwrap();
        let order_guard = order_tree.enter(&locks).unwrap();
        for (tree, guard) in [
            (&mut distinct_tree, &distinct_guard),
            (&mut order_tree, &order_guard),
        ] {
            begin_transaction(
                tree,
                guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default(),
            )
            .unwrap();
        }
        let mut host = AggregateVm {
            trees: vec![
                (&mut distinct_tree, &distinct_guard),
                (&mut order_tree, &order_guard),
            ],
            ..AggregateVm::default()
        };
        let mut vm = VmState::new(code.program, &host).unwrap();
        for (sum, expected) in [
            (
                100,
                &[(30, Some(2)), (20, Some(3)), (40, None), (10, Some(1))][..],
            ),
            (130, &[(60, Some(7)), (20, Some(5)), (50, Some(6))][..]),
        ] {
            let Step::Row(row) = vm.step(&mut host).unwrap() else {
                panic!("expected an aggregate result for the group")
            };
            assert_eq!(row[0].value_ref().unwrap(), ValueRef::Integer(sum));
            assert_eq!(mem::take(&mut *calls.lock().unwrap()), expected);
        }
        assert!(matches!(vm.step(&mut host).unwrap(), Step::Done));
        assert!(calls.lock().unwrap().is_empty());
        drop(info);
    }

    #[test]
    fn distinct_aggregate_rejects_multiple_arguments_before_opening_a_cursor() {
        let mut host = AggregateHost::new();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 1000);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
        let cursor = compile.alloc_cursors(ONE).unwrap();
        let mut call = call(b"f");
        call.arguments = ExprArguments::List(list([integer(8), integer(9)]));
        let mut info = AggInfo {
            functions: vec![AggInfoFunc {
                expr: compile.store_expr(call).unwrap(),
                function: FunctionId(0),
                distinct_cursor: Some(cursor),
                distinct_open: None,
                order_by_cursor: None,
                order_by_payload: false,
                order_by_unique: false,
                use_subtype: false,
            }],
            ..AggInfo::default()
        };
        assign_aggregate_registers(&mut compile, &mut info).unwrap();
        let error = reset_accumulator(&mut compile, &mut info).unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"DISTINCT aggregates must have exactly one argument"
        );
        assert!(info.functions[0].distinct_cursor.is_none());
        assert!(info.functions[0].distinct_open.is_none());
    }

    #[test]
    fn exists_lift_marks_a_semijoin_and_renumbers_only_the_inner_cursor() {
        let mut host = AggregateHost::new();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 1000);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
        let outer = compile.alloc_cursors(ONE).unwrap();
        let inner = compile.alloc_cursors(ONE).unwrap();
        let mut expr = term(TK_EXISTS);
        expr.arguments = ExprArguments::Select(Box::new(Select {
            source: SrcList(vec![source(inner.0, JoinType::INNER)]),
            predicate: Some(binary(
                syntax::parse::TK_EQ,
                column(outer.0),
                column(inner.0),
            )),
            ..Select::default()
        }));
        let mut select = Select {
            source: SrcList(vec![source(outer.0, JoinType::INNER)]),
            predicate: Some(expr),
            ..Select::default()
        };
        exists_to_join(&mut compile, &mut select, |expr| {
            Ok(1 << expr.column_or_variable)
        })
        .unwrap();
        let moved = &select.source.0[1];
        assert!(moved.from_exists);
        assert_ne!(moved.cursor, Some(inner));
        assert_eq!(moved.col_used, 1);
        let predicate = select.predicate.unwrap();
        assert_eq!(opcode(&predicate.left.unwrap()), TK_INTEGER);
        let correlation = predicate.right.unwrap();
        assert_eq!(correlation.left.unwrap().table_or_register, outer.0 as i32);
        assert_eq!(
            correlation.right.unwrap().table_or_register,
            moved.cursor.unwrap().0 as i32
        );
    }
}
