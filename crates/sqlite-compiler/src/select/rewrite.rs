//! SELECT flattening, predicate rewrites, and FROM/CTE expansion.

use std::{mem, num::NonZeroU32, sync::Arc};

use core::printf::{
    sqlite3_str_accum_finish, sqlite3_str_accum_init, sqlite3_str_appendf, PrintfArg, PrintfContext,
};
use core::sqliteint::{
    Affinity, AggInfo, AuthorizerDecision, Bitmask, Column, ColumnFlags, CompoundOp,
    ConflictAction, CteUse, CursorId, DbError, DbId, DbResult, Expr, ExprArguments, ExprDetail,
    ExprFlags, ExprList, ExprListRef, ExprLiteral, ExprOp, ExprOrigin, JoinType, Materialization,
    OnClauseKind, OnOrUsing, Optimization, Parse, ResultCode, SchemaId, SchemaRoot, Select,
    SelectFlags, SelectId, SortFlags, SourceArguments, SourceBinding, SrcItem, SrcList, Subquery,
    Table, TableFlags, TableId, TableKind, WalkControl, Walker, WhereFlags, With, BMS,
    SQLITE_FUNC_COUNT, SQLITE_PRINTF_INTERNAL, VIEW_CAN_HAVE_ROWID,
};
use syntax::parse::{
    TK_AGG_FUNCTION, TK_AND, TK_ASTERISK, TK_COLLATE, TK_COLUMN, TK_EQ, TK_GE, TK_GT, TK_IN, TK_IS,
    TK_ISNULL, TK_LE, TK_LT, TK_NOTNULL, TK_NULL,
};

use super::compound::{
    compound_has_different_affinities, find_leftmost_exprlist, recompute_columns_used,
    renumber_cursors, sqlite3_select_wrong_num_terms_error, src_list_has_coroutine, subst_expr,
    subst_select, SubstContext,
};
use super::output::{columns_from_expr_list, set_join_expr, unset_join_expr, SelectOutputCatalog};
use super::resolve_aggregate::{select_expander_walk, SelectExpansion, SelectPrepServices};
use crate::auth::{auth_check, auth_context_pop, auth_context_push, record_error};
use crate::build::sources_txn::{reserve_sources, subquery_detach};
use crate::expr::analysis_subqueries::{
    expr_is_constant, expr_is_constant_or_group_by, expr_is_single_table_constraint,
    SubqueryServices,
};
use crate::expr::ast_affinity::{expr_and, expr_list_append, p_expr};
use crate::expr::emit::{ExprEmitServices, ExprEmitter};
use crate::spine::CompileContext;
use crate::walker::{select_walk_noop, walk_expr, walk_select};
use crate::wherecode::WhereCodeServices;
use crate::window::{WindowAst, WindowRewriteHost};

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const EXPR_DEPTH_LIMIT: usize = 3;
const LENGTH_LIMIT: usize = 0;
const CTE_LIMIT: usize = 15;
const SQLITE_SELECT: i32 = 21;
const JOIN_FLAGS: ExprFlags = ExprFlags::OUTER_ON.union(ExprFlags::INNER_ON);

/// Deep copying a SELECT shares the statement's CTE, window and expression arenas.
pub(crate) trait SelectRewriteAst {
    fn duplicate_select(
        &mut self,
        compile: &mut Context<'_, '_, '_>,
        select: &Select,
    ) -> DbResult<Select>;

    fn duplicate_pushed_predicate(
        &mut self,
        compile: &mut Context<'_, '_, '_>,
        predicate: &Expr,
    ) -> DbResult<Expr>;
}

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn sql_error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn error_parts(parts: &[&[u8]]) -> DbError {
    match copy_parts(parts) {
        Ok(bytes) => DbError::from_bytes(ResultCode::ERROR, bytes),
        Err(error) => error,
    }
}

fn copy_parts(parts: &[&[u8]]) -> DbResult<Vec<u8>> {
    let len = parts.iter().try_fold(0_usize, |len, part| {
        len.checked_add(part.len())
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "SELECT text is too long"))
    })?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(len)?;
    for part in parts {
        bytes.extend_from_slice(part);
    }
    Ok(bytes)
}

fn is_column(expr: &Expr) -> bool {
    matches!(expr.op, ExprOp::Column | ExprOp::Token(TK_COLUMN))
}

fn has_subquery(source: &SrcItem) -> DbResult<&Select> {
    match &source.binding {
        SourceBinding::Subquery(sub) => Ok(&sub.select),
        _ => Err(internal("FROM item is not a subquery")),
    }
}

fn cursor(source: &SrcItem) -> DbResult<CursorId> {
    source
        .cursor
        .ok_or_else(|| internal("FROM item has no cursor"))
}

fn table_id(source: &SrcItem) -> DbResult<TableId> {
    source
        .table
        .ok_or_else(|| internal("FROM item has no table"))
}

fn has_window(select: &Select) -> bool {
    !select.window_exprs.is_empty()
}

fn terms(select: &Select) -> impl Iterator<Item = &Select> {
    std::iter::successors(Some(select), |term| term.prior.as_deref())
}

fn result_column(item: &core::sqliteint::ExprListItem) -> Option<usize> {
    match item.reference {
        ExprListRef::OrderBy { result_column, .. } => usize::from(result_column).checked_sub(1),
        ExprListRef::CachedConstant(_) => None,
    }
}

fn flatten_allowed(
    parent: &Select,
    subquery: &Select,
    index: usize,
    aggregate: bool,
    disabled: u64,
    select_count: u32,
) -> bool {
    let join = parent.source.0[index].join;
    let outer = join.intersects(JoinType::OUTER.union(JoinType::LEFT_OF_RIGHT_JOIN));
    let distinct = parent.flags.contains(SelectFlags::DISTINCT);
    let left_of_right = |term: &Select| {
        term.source
            .0
            .first()
            .is_some_and(|source| source.join.contains(JoinType::LEFT_OF_RIGHT_JOIN))
    };
    if parent.prior.is_some()
        || Optimization::QueryFlattener.disabled(disabled)
        || has_window(parent)
        || has_window(subquery)
        || subquery.flags.intersects(
            SelectFlags::DISTINCT
                .union(SelectFlags::AGGREGATE)
                .union(SelectFlags::RECURSIVE),
        )
        || subquery.source.0.is_empty()
        || (!subquery.order_by.0.is_empty() && (aggregate || !parent.order_by.0.is_empty()))
        || subquery.limit.as_ref().is_some_and(|limit| {
            limit.right.is_some()
                || parent.limit.is_some()
                || parent.flags.contains(SelectFlags::COMPOUND)
                || parent.source.0.len() > 1
                || aggregate
                || distinct
                || parent.predicate.is_some()
        })
        || (outer && (subquery.source.0.len() > 1 || distinct || join.contains(JoinType::RIGHT)))
        || (index > 0 && left_of_right(subquery))
    {
        return false;
    }
    subquery.prior.is_none()
        || (!aggregate
            && !distinct
            && !outer
            && subquery.order_by.0.is_empty()
            && !parent.flags.contains(SelectFlags::RECURSIVE)
            && terms(subquery).all(|term| {
                !term
                    .flags
                    .intersects(SelectFlags::DISTINCT.union(SelectFlags::AGGREGATE))
                    && (term.prior.is_none() || term.compound_op == Some(CompoundOp::UnionAll))
                    && term.result.0.len() == subquery.result.0.len()
                    && !term.source.0.is_empty()
                    && !has_window(term)
                    && (index == 0 || !left_of_right(term))
            })
            && parent
                .order_by
                .0
                .iter()
                .all(|item| result_column(item).is_some())
            && (parent.source.0.len() <= 1
                || (select_count <= 500
                    && Optimization::FlattnUnionAll.enabled(disabled)
                    && (parent.order_by.0.is_empty()
                        || !src_list_has_coroutine(&parent.source, Some(index))))))
}

pub(crate) fn flatten_subquery(
    compile: &mut Context<'_, '_, '_>,
    services: &mut (impl SelectRewriteAst + SubqueryServices + SelectOutputCatalog + WindowRewriteHost),
    parent: &mut Select,
    index: usize,
    aggregate: bool,
) -> DbResult<bool> {
    let source = parent
        .source
        .0
        .get(index)
        .ok_or_else(|| internal("invalid FROM index"))?;
    let subquery = has_subquery(source)?;
    let disabled = compile.connection().disabled_optimizations;
    let (select_count, cursor_count) =
        compile.with_parse(|parse| Ok((parse.next_select_id, parse.cursors)))?;
    if !flatten_allowed(parent, subquery, index, aggregate, disabled, select_count)
        || source
            .cte_use
            .map(|id| compile.cte_use(id))
            .transpose()?
            .is_some_and(|usage| usage.materialization == Materialization::Yes)
        || (subquery.prior.is_some()
            && compound_has_different_affinities(subquery, |expr| {
                services.affinity(compile, expr)
            })?)
    {
        return Ok(false);
    }
    if matches!(source.on_or_using, OnOrUsing::On(_)) {
        return Err(internal("flattening before JOIN predicates are resolved"));
    }
    let old_cursor = cursor(source)?;
    let context = auth_context_push(compile.tail(), source.name.as_deref().map(Arc::from));
    let decision = auth_check(compile, SQLITE_SELECT, None, None, None);
    auth_context_pop(compile.tail(), context);
    if decision? == AuthorizerDecision::Deny {
        return compile.with_parse(|parse| {
            Err(parse
                .error
                .clone()
                .unwrap_or_else(|| DbError::new(ResultCode::AUTH, "not authorized")))
        });
    }

    let source = &mut parent.source.0[index];
    let mut subquery =
        subquery_detach(source).ok_or_else(|| internal("missing flattening subquery"))?;
    source.name = None;
    source.alias = None;
    source.table = None;
    let prior_count = terms(&subquery).count() - 1;
    let mut peers = Vec::new();
    let mut mapping = Vec::new();
    if prior_count != 0 {
        peers.try_reserve_exact(prior_count)?;
        if parent.source.0.len() > 1 {
            mapping.try_reserve_exact(cursor_count as usize)?;
            mapping.resize(cursor_count as usize, None);
        }
        let order = mem::take(&mut parent.order_by);
        let limit = parent.limit.take();
        let copied = (|| -> DbResult<()> {
            for _ in 0..prior_count {
                let mut peer = services.duplicate_select(compile, parent)?;
                if !peers.is_empty() {
                    peer.compound_op = Some(CompoundOp::UnionAll);
                }
                compile.with_parse(|parse| {
                    parse.next_select_id = parse
                        .next_select_id
                        .checked_add(1)
                        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many SELECT terms"))?;
                    peer.id = Some(SelectId(parse.next_select_id));
                    if !mapping.is_empty() {
                        mapping.fill(None);
                        renumber_cursors(parse, &mut peer, Some(index), &mut mapping)?;
                    }
                    Ok(())
                })?;
                peers.push(Box::new(peer));
            }
            Ok(())
        })();
        parent.order_by = order;
        parent.limit = limit;
        copied?;
        parent.compound_op = Some(CompoundOp::UnionAll);
    }

    if prior_count == 0 {
        flatten_arm(
            compile,
            services,
            parent,
            &mut subquery,
            None,
            index,
            old_cursor,
        )?;
    } else {
        // The leftmost arm supplies the result collation for every substitution.
        let (leftmost, prefix) = split_leftmost(&mut subquery, prior_count)?;
        let mut inner = Some(prefix);
        let mut outer = &mut *parent;
        while let Some(arm) = inner {
            flatten_arm(
                compile,
                services,
                outer,
                arm,
                Some(&leftmost.result),
                index,
                old_cursor,
            )?;
            outer.prior = peers.pop();
            outer = outer
                .prior
                .as_deref_mut()
                .ok_or_else(|| internal("missing flattened UNION ALL arm"))?;
            inner = arm.prior.as_deref_mut();
        }
        let mut leftmost = leftmost;
        flatten_arm(
            compile,
            services,
            outer,
            &mut leftmost,
            None,
            index,
            old_cursor,
        )?;
        prior_mut(&mut subquery, prior_count - 1)?.prior = Some(leftmost);
    }
    services.preserve_aggregates(&mut subquery)?;
    Ok(true)
}

fn prior_mut(mut select: &mut Select, distance: usize) -> DbResult<&mut Select> {
    for _ in 0..distance {
        select = select
            .prior
            .as_deref_mut()
            .ok_or_else(|| internal("missing compound SELECT arm"))?;
    }
    Ok(select)
}

fn split_leftmost(select: &mut Select, prior_count: usize) -> DbResult<(Box<Select>, &mut Select)> {
    let leftmost = prior_mut(select, prior_count - 1)?
        .prior
        .take()
        .ok_or_else(|| internal("missing leftmost SELECT arm"))?;
    Ok((leftmost, select))
}

fn flatten_arm(
    compile: &mut Context<'_, '_, '_>,
    services: &mut (impl ExprEmitServices + SelectOutputCatalog),
    parent: &mut Select,
    inner: &mut Select,
    collation_source: Option<&ExprList>,
    index: usize,
    old_cursor: CursorId,
) -> DbResult<()> {
    let join = parent.source.0[index].join;
    let outer = join.intersects(JoinType::OUTER.union(JoinType::LEFT_OF_RIGHT_JOIN));
    let new_cursor = cursor(&inner.source.0[0])?;
    let count = inner.source.0.len();
    if count > 1 {
        reserve_sources(&mut parent.source, count - 1)?;
    }
    for source in &mut inner.source.0 {
        source
            .join
            .insert(JoinType(join.0 & JoinType::LEFT_OF_RIGHT_JOIN.0));
    }
    inner.source.0[0].join.insert(join);
    drop(
        parent
            .source
            .0
            .splice(index..=index, mem::take(&mut inner.source.0)),
    );

    if !inner.order_by.0.is_empty() {
        for item in &mut inner.order_by.0 {
            if let ExprListRef::OrderBy { result_column, .. } = &mut item.reference {
                *result_column = 0;
            }
        }
        parent.order_by = mem::take(&mut inner.order_by);
    }
    if let Some(mut predicate) = inner.predicate.take() {
        if outer {
            set_join_expr(&mut predicate, new_cursor, OnClauseKind::Outer);
        }
        parent.predicate = match parent.predicate.take() {
            None => Some(predicate),
            right => {
                let max_height = compile.connection().limits[EXPR_DEPTH_LIMIT];
                Some(compile.with_diagnostics(|parse, host| {
                    p_expr(
                        parse,
                        ExprOp::Token(TK_AND),
                        Some(predicate),
                        right,
                        max_height,
                        host,
                    )
                })?)
            }
        };
    }

    let mut duplicate = |expr: &Expr| services.duplicate_expr(expr);
    let mut substitution = SubstContext::new(
        compile,
        old_cursor,
        new_cursor,
        outer,
        &inner.result,
        collation_source.unwrap_or(&inner.result),
        &mut duplicate,
    );
    subst_select(&mut substitution, parent, false)?;
    parent
        .flags
        .insert(SelectFlags(inner.flags.0 & SelectFlags::COMPOUND.0));
    if inner.limit.is_some() {
        parent.limit = inner.limit.take();
    }
    for i in index..index + count {
        if let Some(id) = parent.source.0[i].table {
            let table = services.table(compile, id)?;
            let mut parse = Parse::default();
            recompute_columns_used(&mut parse, parent, i, |expr| column_usage(table, expr))?;
        }
    }
    Ok(())
}

fn column_bit(index: usize) -> Bitmask {
    1 << index.min(BMS as usize - 1)
}

fn column_usage(table: &Table, expr: &Expr) -> DbResult<Bitmask> {
    let index = usize::try_from(expr.column_or_variable)
        .map_err(|_| internal("negative column during FROM mask recomputation"))?;
    let column = table
        .columns
        .get(index)
        .ok_or_else(|| internal("column outside FROM table"))?;
    Ok(
        if table.flags.intersects(TableFlags::HAS_GENERATED)
            && column.flags.intersects(ColumnFlags::GENERATED)
        {
            Bitmask::MAX >> (BMS as usize).saturating_sub(table.columns.len())
        } else {
            column_bit(index)
        },
    )
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Side {
    Left,
    Right,
}

struct ConstantColumn {
    cursor: i32,
    column: i16,
    term: usize,
    side: Side,
    blob: bool,
    value: Expr,
}

struct WhereConst {
    constants: Vec<ConstantColumn>,
    has_blob: bool,
    exclude_on: ExprFlags,
    changes: usize,
    terms: usize,
}

fn optimizer_collation_is_binary(
    compile: &mut Context<'_, '_, '_>,
    result: DbResult<bool>,
) -> DbResult<bool> {
    match result {
        Err(error) if error.code == ResultCode::ERROR_MISSING_COLLSEQ => {
            record_error(compile, error)?;
            // SQLite treats a null comparator as binary for optimizer checks.
            Ok(true)
        }
        result => result,
    }
}

fn const_insert(
    compile: &mut Context<'_, '_, '_>,
    services: &mut impl SubqueryServices,
    state: &mut WhereConst,
    comparison: &Expr,
    column: &Expr,
    value: &Expr,
    side: Side,
) -> DbResult<()> {
    if column.flags.contains(ExprFlags::FIXED_COL)
        || services.affinity(compile, value)? != Affinity::None
    {
        return Ok(());
    }
    let collation = compile
        .with_comparison_collation(comparison, |collation| Ok(collation.is_builtin_binary));
    if !optimizer_collation_is_binary(compile, collation)? {
        return Ok(());
    }
    if ExprEmitter::new(compile, services).expr_can_return_subtype(value)?
        || state.constants.iter().any(|entry| {
            entry.cursor == column.table_or_register && entry.column == column.column_or_variable
        })
    {
        return Ok(());
    }
    let blob = matches!(
        services.affinity(compile, column)?,
        Affinity::None | Affinity::Blob
    );
    state.constants.try_reserve(1)?;
    state.constants.push(ConstantColumn {
        cursor: column.table_or_register,
        column: column.column_or_variable,
        term: state.terms,
        side,
        blob,
        value: services.duplicate_expr(value)?,
    });
    state.has_blob |= blob;
    Ok(())
}

fn find_const_in_where(
    compile: &mut Context<'_, '_, '_>,
    services: &mut impl SubqueryServices,
    state: &mut WhereConst,
    mut expr: &Expr,
) -> DbResult<()> {
    loop {
        if expr.flags.intersects(state.exclude_on) {
            break;
        }
        if !matches!(expr.op, ExprOp::Token(TK_AND | TK_EQ)) {
            break;
        }
        let (Some(left), Some(right)) = (&expr.left, &expr.right) else {
            return Err(internal("WHERE comparison has a missing operand"));
        };
        if expr.op == ExprOp::Token(TK_AND) {
            find_const_in_where(compile, services, state, right)?;
            expr = left;
            continue;
        }
        for (column, value, side) in [(&**right, &**left, Side::Right), (left, right, Side::Left)] {
            if is_column(column) && expr_is_constant(Some(compile), value)? {
                const_insert(compile, services, state, expr, column, value, side)?;
            }
        }
        break;
    }
    state.terms += 1;
    Ok(())
}

fn propagate_constant_expr_rewrite_one(
    duplicate: &mut impl FnMut(&Expr) -> DbResult<Expr>,
    state: &mut WhereConst,
    expr: &mut Expr,
    ignore_blob: bool,
) -> DbResult<WalkControl> {
    if !is_column(expr)
        || expr
            .flags
            .intersects(ExprFlags::FIXED_COL.union(state.exclude_on))
    {
        return Ok(WalkControl::Continue);
    }
    if let Some(entry) = state
        .constants
        .iter()
        .find(|entry| {
            entry.cursor == expr.table_or_register && entry.column == expr.column_or_variable
        })
        .filter(|entry| !(ignore_blob && entry.blob))
    {
        expr.left = Some(Box::new(duplicate(&entry.value)?));
        expr.flags.remove(ExprFlags::LEAF);
        expr.flags.insert(ExprFlags::FIXED_COL);
        state.changes += 1;
    }
    Ok(WalkControl::Prune)
}

fn propagate_constant_expr_rewrite(
    compile: &mut Context<'_, '_, '_>,
    services: &mut impl SubqueryServices,
    state: &mut WhereConst,
    expr: &mut Expr,
    defining: Option<Side>,
) -> DbResult<WalkControl> {
    if state.has_blob
        && matches!(
            expr.op,
            ExprOp::Token(TK_EQ | TK_GT | TK_LE | TK_LT | TK_GE | TK_IS)
        )
    {
        let (Some(left), Some(right)) = (&mut expr.left, &mut expr.right) else {
            return Err(internal("WHERE comparison has a missing operand"));
        };
        if defining != Some(Side::Left) && services.affinity(compile, right)? != Affinity::Text {
            propagate_constant_expr_rewrite_one(
                &mut |expr| services.duplicate_expr(expr),
                state,
                left,
                false,
            )?;
        }
        if defining != Some(Side::Right) && services.affinity(compile, left)? != Affinity::Text {
            propagate_constant_expr_rewrite_one(
                &mut |expr| services.duplicate_expr(expr),
                state,
                right,
                false,
            )?;
        }
    }
    propagate_constant_expr_rewrite_one(
        &mut |expr| services.duplicate_expr(expr),
        state,
        expr,
        state.has_blob,
    )
}

fn rewrite_const_terms<S: SubqueryServices>(
    compile: &mut Context<'_, '_, '_>,
    services: &mut S,
    state: &mut WhereConst,
    mut expr: &mut Expr,
    term: &mut usize,
) -> DbResult<()> {
    while expr.op == ExprOp::Token(TK_AND) && !expr.flags.intersects(state.exclude_on) {
        let (Some(left), Some(right)) = (&mut expr.left, &mut expr.right) else {
            return Err(internal("WHERE conjunction has a missing operand"));
        };
        rewrite_const_terms(compile, services, state, left, term)?;
        expr = right;
    }
    *term -= 1;
    let defining = state
        .constants
        .iter()
        .find(|entry| entry.term == *term)
        .map(|entry| entry.side);
    let visit = if let Some(side) = defining {
        // Do not turn the column in its own defining equality into a constant.
        propagate_constant_expr_rewrite(compile, services, state, expr, defining)?;
        match side {
            Side::Left => expr.right.as_deref_mut(),
            Side::Right => expr.left.as_deref_mut(),
        }
    } else {
        Some(expr)
    };
    let mut parse = Parse::default();
    let mut walker: Walker<
        '_,
        '_,
        (
            &mut Context<'_, '_, '_>,
            &mut S,
            &mut WhereConst,
            DbResult<()>,
        ),
    > = Walker {
        parse: &mut parse,
        context: (compile, services, state, Ok(())),
        expr_callback: Some(|w, expr| {
            let (compile, services, state, result) = &mut w.context;
            match propagate_constant_expr_rewrite(compile, *services, state, expr, None) {
                Ok(control) => control,
                Err(error) => {
                    *result = Err(error);
                    WalkControl::Abort
                }
            }
        }),
        select_callback: Some(select_walk_noop),
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
    };
    walk_expr(&mut walker, visit);
    walker.context.3
}

pub(crate) fn propagate_constants(
    compile: &mut Context<'_, '_, '_>,
    services: &mut impl SubqueryServices,
    select: &mut Select,
) -> DbResult<usize> {
    let Some(predicate) = &mut select.predicate else {
        return Ok(0);
    };
    let exclude_on = if select
        .source
        .0
        .first()
        .is_some_and(|source| source.join.contains(JoinType::LEFT_OF_RIGHT_JOIN))
    {
        JOIN_FLAGS
    } else {
        ExprFlags::OUTER_ON
    };
    let mut total = 0;
    loop {
        let mut state = WhereConst {
            constants: Vec::new(),
            has_blob: false,
            exclude_on,
            changes: 0,
            terms: 0,
        };
        find_const_in_where(compile, services, &mut state, predicate)?;
        if state.constants.is_empty() {
            break;
        }
        let mut terms = state.terms;
        rewrite_const_terms(compile, services, &mut state, predicate, &mut terms)?;
        total += state.changes;
        if state.changes == 0 {
            break;
        }
    }
    Ok(total)
}

fn find_window(expr: &Expr, owner: core::sqliteint::ExprId) -> Option<&core::sqliteint::Window> {
    if let ExprDetail::Window(window) = &expr.detail {
        if window.owner == Some(owner) {
            return Some(window);
        }
    }
    expr.left
        .as_deref()
        .and_then(|expr| find_window(expr, owner))
        .or_else(|| {
            expr.right
                .as_deref()
                .and_then(|expr| find_window(expr, owner))
        })
        .or_else(|| match &expr.arguments {
            ExprArguments::List(args) => args
                .0
                .iter()
                .find_map(|item| find_window(&item.expr, owner)),
            _ => None,
        })
}

fn window_partition(select: &Select) -> DbResult<Option<&ExprList>> {
    let Some(&owner) = select.window_exprs.first() else {
        return Ok(None);
    };
    let window = select
        .result
        .0
        .iter()
        .chain(&select.order_by.0)
        .find_map(|item| find_window(&item.expr, owner))
        .ok_or_else(|| internal("subquery window has no owning expression"))?;
    Ok(Some(&window.partition))
}

fn push_down_window_check(
    compile: &mut Context<'_, '_, '_>,
    services: &mut impl SubqueryServices,
    subquery: &Select,
    predicate: &Expr,
) -> DbResult<bool> {
    if let Some(partition) = window_partition(subquery)? {
        if partition.0.is_empty() {
            return Ok(false);
        }
        expr_is_constant_or_group_by(compile, services, predicate, partition)
    } else {
        Ok(true)
    }
}

fn push_down_is_equality_invariant(
    compile: &mut Context<'_, '_, '_>,
    services: &mut (impl SubqueryServices + SelectOutputCatalog),
    predicate: &Expr,
    source: &SrcItem,
) -> DbResult<bool> {
    let id = table_id(source)?;
    let table = services.table(compile, id)?;
    let cursor = i32::try_from(cursor(source)?.0)
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "SELECT cursor out of range"))?;
    let mut columns = ExprList::default();
    columns.0.try_reserve_exact(table.columns.len())?;
    for col in 0..table.columns.len() {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.table_or_register = cursor;
        expr.column_or_variable = i16::try_from(col)
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many subquery columns"))?;
        expr.detail = ExprDetail::Table(Some(id));
        expr.flags.insert(ExprFlags::LEAF);
        expr_list_append(&mut columns, expr)?;
    }
    expr_is_constant_or_group_by(compile, services, predicate, &columns)
}

fn result_collation_is_binary(compile: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<bool> {
    let named_binary = compile.with_collations(|parse, host| {
        Ok(host
            .expr_coll_seq(parse, expr)?
            .map(|collation| collation.name.eq_ignore_ascii_case(b"BINARY")))
    })?;
    match named_binary {
        None => Ok(true),
        Some(false) => Ok(false),
        Some(true) => {
            // A collation registered under the name BINARY need not use SQLite's comparator.
            let mut collate = Expr::new(ExprOp::Token(TK_COLLATE), expr.origin);
            collate.literal = ExprLiteral::Token(copy_parts(&[b"BINARY"])?.into_boxed_slice());
            collate
                .flags
                .insert(ExprFlags::COLLATE.union(ExprFlags::SKIP));
            collate.left = Some(Box::new(Expr::new(ExprOp::Token(TK_NULL), expr.origin)));
            let mut equality = Expr::new(ExprOp::Token(TK_EQ), expr.origin);
            equality.left = Some(Box::new(collate));
            equality.right = Some(Box::new(Expr::new(ExprOp::Token(TK_NULL), expr.origin)));
            compile
                .with_comparison_collation(&equality, |collation| Ok(collation.is_builtin_binary))
        }
    }
}

pub(crate) fn push_down_where_terms(
    compile: &mut Context<'_, '_, '_>,
    services: &mut (impl SelectRewriteAst + SubqueryServices + SelectOutputCatalog),
    parent: &mut Select,
    index: usize,
) -> DbResult<usize> {
    let Some(predicate) = &mut parent.predicate else {
        return Ok(0);
    };
    let source = parent
        .source
        .0
        .get_mut(index)
        .ok_or_else(|| internal("invalid FROM index"))?;
    let mut subquery = match mem::take(&mut source.binding) {
        SourceBinding::Subquery(subquery) => subquery,
        binding => {
            source.binding = binding;
            return Err(internal("push-down target is not a subquery"));
        }
    };
    let result = push_down_terms(
        compile,
        services,
        &mut subquery.select,
        predicate,
        &parent.source,
        index,
    );
    parent.source.0[index].binding = SourceBinding::Subquery(subquery);
    result
}

fn push_down_terms(
    compile: &mut Context<'_, '_, '_>,
    services: &mut (impl SelectRewriteAst + SubqueryServices + SelectOutputCatalog),
    subquery: &mut Select,
    mut predicate: &mut Expr,
    sources: &SrcList,
    index: usize,
) -> DbResult<usize> {
    let source = &sources.0[index];
    if subquery
        .flags
        .intersects(SelectFlags::RECURSIVE.union(SelectFlags::MULTI_PART))
        || source
            .join
            .intersects(JoinType::LEFT_OF_RIGHT_JOIN.union(JoinType::RIGHT))
    {
        return Ok(0);
    }
    let compound = subquery.prior.is_some();
    let mut distinct = false;
    let mut set_operator = false;
    for arm in terms(subquery) {
        if compound && has_window(arm) {
            return Ok(0);
        }
        distinct |= arm.flags.contains(SelectFlags::DISTINCT);
        set_operator |= arm.compound_op.is_some_and(|op| op != CompoundOp::UnionAll);
    }
    if compound && set_operator {
        for item in terms(subquery).flat_map(|arm| &arm.result.0) {
            let collation = result_collation_is_binary(compile, &item.expr);
            if !optimizer_collation_is_binary(compile, collation)? {
                return Ok(0);
            }
        }
    }
    if subquery.limit.is_some()
        || (!compound && window_partition(subquery)?.is_some_and(|partition| partition.0.is_empty()))
    {
        return Ok(0);
    }
    let collapse = distinct || set_operator;

    let mut changes = 0;
    while predicate.op == ExprOp::Token(TK_AND) {
        let (Some(left), Some(right)) = (&mut predicate.left, &mut predicate.right) else {
            return Err(internal("WHERE conjunction has a missing operand"));
        };
        changes += push_down_terms(compile, services, subquery, right, sources, index)?;
        predicate = left;
    }
    if (VIEW_CAN_HAVE_ROWID
        && matches!(predicate.op, ExprOp::Token(TK_ISNULL | TK_NOTNULL))
        && predicate
            .left
            .as_deref()
            .is_some_and(|expr| is_column(expr) && expr.column_or_variable < 0))
        || !expr_is_single_table_constraint(predicate, sources, index, true)?
        || (collapse && !push_down_is_equality_invariant(compile, services, predicate, source)?)
    {
        return Ok(changes);
    }

    subquery.flags.insert(SelectFlags::PUSH_DOWN);
    let cursor = cursor(source)?;
    let prior_count = terms(subquery).count() - 1;
    if prior_count == 0 {
        return Ok(changes
            + usize::from(push_down_arm(
                compile, services, subquery, predicate, cursor, None,
            )?));
    }
    let (mut leftmost, prefix) = split_leftmost(subquery, prior_count)?;
    let result = (|| {
        let mut arm = Some(prefix);
        while let Some(term) = arm {
            push_down_arm(
                compile,
                services,
                term,
                predicate,
                cursor,
                Some(&leftmost.result),
            )?;
            arm = term.prior.as_deref_mut();
        }
        push_down_arm(compile, services, &mut leftmost, predicate, cursor, None)
    })();
    prior_mut(subquery, prior_count - 1)?.prior = Some(leftmost);
    Ok(changes + usize::from(result?))
}

fn push_down_arm(
    compile: &mut Context<'_, '_, '_>,
    services: &mut (impl SelectRewriteAst + SubqueryServices),
    arm: &mut Select,
    predicate: &mut Expr,
    cursor: CursorId,
    collations: Option<&ExprList>,
) -> DbResult<bool> {
    let mut copy = services.duplicate_pushed_predicate(compile, predicate)?;
    unset_join_expr(&mut copy, None, true);
    let mut duplicate = |expr: &Expr| services.duplicate_expr(expr);
    let mut substitution = SubstContext::new(
        compile,
        cursor,
        cursor,
        false,
        &arm.result,
        collations.unwrap_or(&arm.result),
        &mut duplicate,
    );
    subst_expr(&mut substitution, &mut copy)?;
    if copy.op == ExprOp::Token(TK_IN) {
        if let ExprArguments::Select(clone) = &mut copy.arguments {
            let ExprArguments::Select(original) = &mut predicate.arguments else {
                return Err(internal("cloned IN RHS has no original SELECT"));
            };
            clone.flags.insert(SelectFlags::CLONED_RHS_IN);
            original.flags.insert(SelectFlags::CLONED_RHS_IN);
        }
    }
    if !push_down_window_check(compile, services, arm, &copy)? {
        return Ok(false);
    }
    let target = if arm.flags.contains(SelectFlags::AGGREGATE) {
        &mut arm.having
    } else {
        &mut arm.predicate
    };
    *target = if let Some(existing) = target.take() {
        let max_height = compile.connection().limits[EXPR_DEPTH_LIMIT];
        compile.with_diagnostics(|parse, host| {
            expr_and(parse, Some(existing), Some(copy), max_height, host)
        })?
    } else {
        Some(copy)
    };
    Ok(true)
}

pub(crate) fn disable_unused_subquery_result_columns(source: &mut SrcItem) -> DbResult<usize> {
    if source.correlated || source.cte_use.is_some() {
        return Ok(0);
    }
    let SourceBinding::Subquery(subquery) = &mut source.binding else {
        return Err(internal("unused-column rewrite requires a subquery"));
    };
    let sub = &mut *subquery.select;
    let count = sub.result.0.len();
    for arm in terms(sub) {
        if arm
            .flags
            .intersects(SelectFlags::DISTINCT.union(SelectFlags::AGGREGATE))
            || (arm.prior.is_some() && arm.compound_op != Some(CompoundOp::UnionAll))
            || has_window(arm)
        {
            return Ok(0);
        }
        if arm.result.0.len() != count {
            return Err(sqlite3_select_wrong_num_terms_error(sub));
        }
    }
    let mut used = source.col_used;
    for index in sub.order_by.0.iter().filter_map(result_column) {
        used |= column_bit(index);
    }
    let mut changes = 0;
    let mut term = Some(&mut *sub);
    while let Some(arm) = term {
        for (index, item) in arm.result.0.iter_mut().enumerate() {
            if used & column_bit(index) == 0 && item.expr.op != ExprOp::Token(TK_NULL) {
                item.expr.op = ExprOp::Token(TK_NULL);
                item.expr
                    .flags
                    .remove(ExprFlags::SKIP.union(ExprFlags::UNLIKELY));
                changes += 1;
            }
        }
        term = arm.prior.as_deref_mut();
    }
    if changes != 0 {
        sub.flags.insert(SelectFlags::PUSH_DOWN);
    }
    Ok(changes)
}

pub(crate) fn min_max_query(
    compile: &mut Context<'_, '_, '_>,
    services: &mut (impl WhereCodeServices + WindowAst),
    function: &Expr,
) -> DbResult<Option<(WhereFlags, ExprList)>> {
    if function.op != ExprOp::Token(TK_AGG_FUNCTION)
        || function.flags.contains(ExprFlags::WIN_FUNC)
        || Optimization::MinMaxOpt.disabled(compile.connection().disabled_optimizations)
    {
        return Ok(None);
    }
    let (ExprArguments::List(args), ExprLiteral::Token(name)) =
        (&function.arguments, &function.literal)
    else {
        return Ok(None);
    };
    let [arg] = args.0.as_slice() else {
        return Ok(None);
    };
    let (direction, sort) = if name.eq_ignore_ascii_case(b"min") {
        let sort = if services.expr_can_be_null(compile, &arg.expr)? {
            SortFlags::BIG_NULL
        } else {
            SortFlags::default()
        };
        (WhereFlags::ORDER_BY_MIN, sort)
    } else if name.eq_ignore_ascii_case(b"max") {
        (WhereFlags::ORDER_BY_MAX, SortFlags::DESC)
    } else {
        return Ok(None);
    };
    let mut order = services.duplicate_list(args)?;
    order.0[0].sort_flags = sort;
    Ok(Some((direction, order)))
}

pub(crate) fn is_simple_count(
    compile: &mut Context<'_, '_, '_>,
    catalog: &mut impl SelectOutputCatalog,
    select: &Select,
    info: &AggInfo,
) -> DbResult<Option<TableId>> {
    let ([item], [source], [function]) = (
        select.result.0.as_slice(),
        select.source.0.as_slice(),
        info.functions.as_slice(),
    ) else {
        return Ok(None);
    };
    let call = &item.expr;
    if !select.group_by.0.is_empty()
        || select.predicate.is_some()
        || select.having.is_some()
        || matches!(source.binding, SourceBinding::Subquery(_))
        || call.op != ExprOp::Token(TK_AGG_FUNCTION)
        || call.aggregate.is_none()
        || call.aggregate_index != 0
        || info.select != select.id
        || call
            .flags
            .intersects(ExprFlags::DISTINCT.union(ExprFlags::WIN_FUNC))
        || compile.expr(function.expr)?.aggregate != call.aggregate
    {
        return Ok(None);
    }
    let id = table_id(source)?;
    if !catalog.table(compile, id)?.is_ordinary() {
        return Ok(None);
    }
    let flags = compile.aggregate_definition(function.expr)?.flags;
    Ok((flags & SQLITE_FUNC_COUNT != 0).then_some(id))
}

pub(crate) fn sqlite3_indexed_by_lookup(
    compile: &mut Context<'_, '_, '_>,
    db: Option<DbId>,
    source: &mut SrcItem,
) -> DbResult<()> {
    let id = table_id(source)?;
    let SourceArguments::IndexedBy { name, index } = &mut source.arguments else {
        return Ok(());
    };
    if source.cte_use.is_some() {
        return Err(error_parts(&[b"no such index: \"", name, b"\""]));
    }
    if !Context::is_transient_table_id(id) {
        let db = db.ok_or_else(|| internal("persistent index source has no database"))?;
        let indexes = {
            let table = compile.catalog_table(db, id)?;
            let mut indexes = Vec::new();
            indexes.try_reserve_exact(table.indexes.len())?;
            indexes.extend_from_slice(&table.indexes);
            indexes
        };
        for candidate in indexes {
            if compile
                .catalog_index(db, candidate)?
                .name
                .eq_ignore_ascii_case(name)
            {
                *index = Some(candidate);
                return Ok(());
            }
        }
    }
    let error = error_parts(&[b"no such index: ", name]);
    compile.with_parse(|parse| {
        parse.check_schema = true;
        Ok(())
    })?;
    if error.code == ResultCode::ERROR {
        record_error(compile, error.clone())?;
    }
    Err(error)
}

fn subquery(select: Box<Select>) -> SourceBinding {
    SourceBinding::Subquery(Subquery {
        select,
        materialize_entry: None,
        return_register: None,
        result_register: None,
    })
}

pub(crate) fn convert_compound_select_to_subquery(select: &mut Select) -> DbResult<()> {
    if select.prior.is_none()
        || select.flags.contains(SelectFlags::RECURSIVE)
        || select
            .order_by
            .0
            .first()
            .is_none_or(|item| result_column(item).is_some())
        || !terms(select).any(|arm| arm.compound_op.is_some_and(|op| op != CompoundOp::UnionAll))
        || !select
            .order_by
            .0
            .iter()
            .any(|item| item.expr.flags.contains(ExprFlags::COLLATE))
    {
        return Ok(());
    }
    let mut result = ExprList::default();
    expr_list_append(
        &mut result,
        Expr::new(ExprOp::Token(TK_ASTERISK), ExprOrigin::Offset(0)),
    )?;
    let mut sources = Vec::new();
    sources.try_reserve_exact(1)?;
    let mut inner = mem::take(select);
    *select = Select {
        order_by: mem::take(&mut inner.order_by),
        limit: inner.limit.take(),
        result,
        id: inner.id,
        row_estimate: inner.row_estimate,
        limit_register: inner.limit_register,
        offset_register: inner.offset_register,
        flags: SelectFlags(
            (inner.flags.0 & !SelectFlags::COMPOUND.union(SelectFlags::DISTINCT).0)
                | SelectFlags::CONVERTED.0,
        ),
        ..Select::default()
    };
    sources.push(SrcItem {
        binding: subquery(Box::new(inner)),
        ..SrcItem::default()
    });
    select.source = SrcList(sources);
    Ok(())
}

pub(crate) fn cannot_be_function(source: &SrcItem) -> DbResult<()> {
    if matches!(source.arguments, SourceArguments::TableFunction(_)) {
        let name = source
            .name
            .as_deref()
            .ok_or_else(|| internal("table function has no name"))?;
        return Err(error_parts(&[b"'", name, b"' is not a function"]));
    }
    Ok(())
}

fn search_with(stack: &[With], name: &[u8]) -> Option<(usize, usize)> {
    for (scope, with) in stack.iter().enumerate().rev() {
        if let Some(index) = with
            .ctes
            .iter()
            .position(|cte| cte.name.eq_ignore_ascii_case(name))
        {
            return Some((scope, index));
        }
        if with.outermost_view {
            break;
        }
    }
    None
}

/// With no corresponding pop, the stack owns the WITH until parsing ends.
pub(crate) fn sqlite3_with_push(
    parse: &Parse<'_>,
    stack: &mut Vec<With>,
    clause: &mut Option<With>,
) -> DbResult<bool> {
    if clause.is_none() || parse.errors != 0 {
        return Ok(false);
    }
    stack.try_reserve(1)?;
    stack.extend(clause.take());
    Ok(true)
}

/// Called after the last arm of a SELECT; the caller remembers whether it pushed a scope.
pub(crate) fn sqlite3_select_pop_with(
    stack: &mut Vec<With>,
    clause: &mut Option<With>,
    pushed: bool,
) -> DbResult<()> {
    if pushed {
        *clause = Some(
            stack
                .pop()
                .ok_or_else(|| internal("missing active WITH scope"))?,
        );
    }
    Ok(())
}

pub(crate) fn transient_table(name: Box<[u8]>, columns: Vec<Column>, kind: TableKind) -> Table {
    Table {
        name,
        columns,
        indexes: Vec::new(),
        affinities: Vec::new(),
        checks_or_view_column_names: ExprList::default(),
        root: SchemaRoot::Unassigned,
        flags: TableFlags::EPHEMERAL.union(TableFlags::NO_VISIBLE_ROWID),
        integer_primary_key_column: None,
        non_virtual_columns: 0,
        row_estimate: 200,
        row_size_estimate: 0,
        key_conflict: ConflictAction::None,
        kind,
        triggers: Vec::new(),
        schema: SchemaId(0),
        column_hashes: [0; 16],
    }
}

pub(crate) fn sqlite3_expand_subquery(
    compile: &mut Context<'_, '_, '_>,
    catalog: &mut impl SelectOutputCatalog,
    source: &mut SrcItem,
    random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<()> {
    let select = has_subquery(source)?;
    let name = if let Some(alias) = source.alias.as_deref() {
        copy_parts(&[alias])?.into_boxed_slice()
    } else {
        let max = compile.connection().limits[LENGTH_LIMIT].max(0) as u32;
        let mut format = sqlite3_str_accum_init(None, max, SQLITE_PRINTF_INTERNAL);
        sqlite3_str_appendf(
            &mut format,
            b"%!S",
            &[PrintfArg::Source(source)],
            &mut PrintfContext::default(),
        )?;
        let name = sqlite3_str_accum_finish(format)?
            .ok_or_else(|| internal("subquery did not produce a table name"))?;
        copy_parts(&[&name])?.into_boxed_slice()
    };
    let columns = columns_from_expr_list(
        compile,
        catalog,
        find_leftmost_exprlist(select),
        random_suffix,
    )?;
    // The FROM node owns the executable query; as with SQLite's transient view,
    // the table descriptor carries only its shape.
    let table = transient_table(
        name,
        columns,
        TableKind::View {
            select: Box::default(),
        },
    );
    source.table = Some(compile.store_transient_table(table)?);
    compile.with_parse(|parse| match &parse.error {
        Some(error) => Err(error.clone()),
        None if parse.errors != 0 => Err(sql_error("SELECT preparation failed")),
        None => Ok(()),
    })
}

fn recursive_anchors(
    compile: &mut Context<'_, '_, '_>,
    select: &mut Select,
    name: &[u8],
    table: TableId,
) -> DbResult<(bool, usize)> {
    let op = select.compound_op;
    let may_recurse = matches!(op, Some(CompoundOp::Union | CompoundOp::UnionAll));
    if !may_recurse {
        return Ok((false, 0));
    }
    let mut arm = select;
    let mut count = 0;
    let mut recursive_cursor = None;
    while arm.compound_op == op {
        for source in &mut arm.source.0 {
            if !source.had_schema
                && matches!(
                    source.binding,
                    SourceBinding::Unqualified | SourceBinding::FixedSchema(_)
                )
                && source
                    .name
                    .as_deref()
                    .is_some_and(|candidate| candidate.eq_ignore_ascii_case(name))
            {
                if arm.flags.contains(SelectFlags::RECURSIVE) {
                    return Err(error_parts(&[
                        b"multiple references to recursive table: ",
                        name,
                    ]));
                }
                arm.flags.insert(SelectFlags::RECURSIVE);
                source.recursive = true;
                source.table = Some(table);
                source.cursor = Some(match recursive_cursor {
                    Some(cursor) => cursor,
                    None => {
                        let cursor = compile.alloc_cursors(NonZeroU32::MIN)?;
                        recursive_cursor = Some(cursor);
                        cursor
                    }
                });
            }
        }
        if !arm.flags.contains(SelectFlags::RECURSIVE) {
            break;
        }
        count += 1;
        arm = arm
            .prior
            .as_deref_mut()
            .ok_or_else(|| internal("recursive SELECT has no anchor"))?;
    }
    Ok((true, count))
}

fn convert_compounds_in_tree(select: &mut Select) -> DbResult<()> {
    let mut parse = Parse::default();
    let mut walker = Walker {
        parse: &mut parse,
        context: Ok(()),
        expr_callback: None,
        select_callback: Some(
            |w, select| match convert_compound_select_to_subquery(select) {
                Ok(()) => WalkControl::Continue,
                Err(error) => {
                    w.context = Err(error);
                    WalkControl::Abort
                }
            },
        ),
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
    };
    walk_select(&mut walker, Some(select));
    walker.context
}

fn set_cte_error(
    expansion: &mut SelectExpansion,
    scope: usize,
    index: usize,
    template: &[u8],
) -> DbResult<()> {
    expansion.with[scope].ctes[index].circular_error =
        Some(copy_parts(&[template])?.into_boxed_slice());
    Ok(())
}

pub(crate) fn resolve_from_term_to_cte(
    compile: &mut Context<'_, '_, '_>,
    services: &mut (impl SelectPrepServices + SelectRewriteAst + SelectOutputCatalog),
    expansion: &mut SelectExpansion,
    source: &mut SrcItem,
    random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<bool> {
    if expansion.with.is_empty()
        || compile.with_parse(|parse| Ok(parse.errors != 0))?
        || source.not_cte
        || source.had_schema
        || matches!(source.binding, SourceBinding::Database(_))
    {
        return Ok(false);
    }
    let name = source
        .name
        .as_deref()
        .ok_or_else(|| internal("CTE source has no name"))?;
    let Some((scope, index)) = search_with(&expansion.with, name) else {
        return Ok(false);
    };
    let cte = &mut expansion.with[scope].ctes[index];
    if let Some(template) = &cte.circular_error {
        return Err(match template.windows(2).position(|part| part == b"%s") {
            Some(pos) => error_parts(&[&template[..pos], &cte.name, &template[pos + 2..]]),
            None => error_parts(&[template]),
        });
    }
    cannot_be_function(source)?;
    let usage = match cte.usage {
        Some(id) => id,
        None => {
            let id = compile.store_cte_use(CteUse {
                materialization: cte.materialization,
                ..CteUse::default()
            })?;
            cte.usage = Some(id);
            id
        }
    };
    let name = copy_parts(&[&cte.name])?.into_boxed_slice();
    let table = compile.store_transient_table(transient_table(
        copy_parts(&[&name])?.into_boxed_slice(),
        Vec::new(),
        TableKind::Ordinary {
            add_column_offset: 0,
            foreign_keys: Vec::new(),
            defaults: ExprList::default(),
        },
    ))?;
    source.table = Some(table);
    let mut query = services.duplicate_select(compile, &cte.query)?;
    query.flags.insert(SelectFlags::COPY_CTE);
    if let SourceArguments::IndexedBy { name, .. } = &source.arguments {
        return Err(error_parts(&[b"no such index: \"", name, b"\""]));
    }
    source.cte_use = Some(usage);
    let usage = compile.cte_use_mut(usage)?;
    usage.uses = usage
        .uses
        .checked_add(1)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many uses of CTE"))?;
    let (may_recurse, recursive_arms) = recursive_anchors(compile, &mut query, &name, table)?;
    let limit = compile.connection().limits[CTE_LIMIT];
    if limit > 0 && compile.with_parse(|parse| Ok(parse.cursors >= limit as u32))? {
        return Err(sql_error("too many CTEs"));
    }

    // Expand against the scope of the definition, not the scope of the reference.
    let mut inner_scopes = Vec::new();
    inner_scopes.try_reserve_exact(expansion.with.len() - scope - 1)?;
    set_cte_error(expansion, scope, index, b"circular reference: %s")?;
    inner_scopes.extend(expansion.with.drain(scope + 1..));
    let result = (|| {
        compile.with_subquery_nesting(|compile| {
            if recursive_arms == 0 {
                return select_expander_walk(expansion, compile, services, &mut query);
            }
            if compile.with_parse(|parse| Ok(parse.has_compound))? {
                convert_compounds_in_tree(&mut query)?;
            }
            let with = query.with.take();
            let anchor = prior_mut(&mut query, recursive_arms)?;
            anchor.with = with;
            let result = select_expander_walk(expansion, compile, services, anchor);
            query.with = anchor.with.take();
            result
        })?;

        let declared = &expansion.with[scope].ctes[index].columns;
        let inferred = find_leftmost_exprlist(&query);
        let names = if declared.0.is_empty() {
            inferred
        } else {
            // A failed bare-star expansion leaves no expression list.
            if !inferred.0.is_empty() && inferred.0.len() != declared.0.len() {
                let suffix = format!(
                    " has {} values for {} columns",
                    inferred.0.len(),
                    declared.0.len()
                );
                return Err(error_parts(&[b"table ", &name, suffix.as_bytes()]));
            }
            declared
        };
        let columns = columns_from_expr_list(compile, services, names, random_suffix)?;
        compile.transient_table_mut(table)?.columns = columns;
        if may_recurse {
            let error = if recursive_arms == 0 {
                &b"recursive reference in a subquery: %s"[..]
            } else {
                &b"multiple recursive references: %s"[..]
            };
            set_cte_error(expansion, scope, index, error)?;
            select_expander_walk(expansion, compile, services, &mut query)?;
        }
        Ok(())
    })();
    expansion.with[scope].ctes[index].circular_error = None;
    expansion.with.extend(inner_scopes);
    result?;
    source.binding = subquery(Box::new(query));
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest},
        spine::CompileState,
        whereint::ComparisonCollation,
    };
    use core::sqliteint::{
        AggInfoId, AuthorizerRequest, CollationHost, CollationLookup, CollationLookupMode,
        ConnectionFlags, ConnectionId, ConnectionView, Cte, CteUseId, DiagnosticHost, Encoding,
        ExprListItem, ExprNameKind, FuncDef, FunctionId, FunctionResolution, Index, IndexId,
        IndexSample, NameContextId, OpenState, Register, ResolvedCollation, ResolverScopes,
        SchemaInitInfo, SchemaLoadState, SelectDest, SqlHost, StatementId, Token, Trigger,
        TriggerId, VirtualTableId,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use core::vdbemem::Mem;
    use syntax::parse::{TK_FUNCTION, TK_INTEGER, TK_LIMIT, TK_STRING};
    use vm::Operand;

    fn expr(op: u8) -> Expr {
        Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0))
    }

    fn integer(value: u32) -> Expr {
        let mut expr = expr(TK_INTEGER);
        expr.literal = ExprLiteral::Integer(value);
        expr.flags
            .insert(ExprFlags::INT_VALUE.union(ExprFlags::LEAF));
        expr
    }

    fn list(items: impl IntoIterator<Item = Expr>) -> ExprList {
        let mut list = ExprList::default();
        for expr in items {
            expr_list_append(&mut list, expr).unwrap();
        }
        list
    }

    fn binary(op: u8, left: Expr, right: Expr) -> Expr {
        let mut expr = expr(op);
        expr.left = Some(Box::new(left));
        expr.right = Some(Box::new(right));
        expr
    }

    fn column(index: i16, affinity: Affinity) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.affinity = affinity;
        expr.table_or_register = 1;
        expr.column_or_variable = index;
        expr.flags.insert(ExprFlags::LEAF);
        expr
    }

    fn table_source(name: &[u8]) -> SrcItem {
        SrcItem {
            name: Some(name.into()),
            ..SrcItem::default()
        }
    }

    fn query(values: impl IntoIterator<Item = Expr>) -> Select {
        Select {
            result: list(values),
            ..Select::default()
        }
    }

    fn source(select: Select) -> SrcItem {
        SrcItem {
            binding: subquery(Box::new(select)),
            ..SrcItem::default()
        }
    }

    #[test]
    fn neither_limit_offset_nor_a_where_above_an_inner_limit_can_be_flattened() {
        let mut parent = Select {
            source: SrcList(vec![SrcItem::default()]),
            ..Select::default()
        };
        let mut inner = query([integer(1)]);
        inner.source.0.push(table_source(b"t"));
        let mut limit = expr(TK_LIMIT);
        limit.left = Some(Box::new(integer(5)));
        inner.limit = Some(limit);
        assert!(flatten_allowed(&parent, &inner, 0, false, 0, 0));

        parent.predicate = Some(integer(0));
        assert!(!flatten_allowed(&parent, &inner, 0, false, 0, 0));
        parent.predicate = None;
        inner.limit.as_mut().unwrap().right = Some(Box::new(integer(0)));
        assert!(!flatten_allowed(&parent, &inner, 0, false, 0, 0));
        inner.limit = None;
        assert!(!flatten_allowed(
            &parent,
            &inner,
            0,
            false,
            Optimization::QueryFlattener.mask(),
            0
        ));
    }

    #[test]
    fn compound_flattening_checks_all_arms_and_resolved_ordering() {
        let mut parent = Select {
            source: SrcList(vec![SrcItem::default()]),
            ..Select::default()
        };
        let mut left = query([integer(1)]);
        left.source.0.push(table_source(b"t"));
        let mut right = query([integer(2)]);
        right.source.0.push(table_source(b"u"));
        right.prior = Some(Box::new(left));
        right.compound_op = Some(CompoundOp::UnionAll);
        parent.order_by = list([integer(1)]);
        assert!(!flatten_allowed(&parent, &right, 0, false, 0, 0));
        parent.order_by.0[0].reference = ExprListRef::OrderBy {
            result_column: 1,
            alias: 0,
        };
        assert!(flatten_allowed(&parent, &right, 0, false, 0, 0));

        right
            .prior
            .as_mut()
            .unwrap()
            .flags
            .insert(SelectFlags::DISTINCT);
        assert!(!flatten_allowed(&parent, &right, 0, false, 0, 0));
        right
            .prior
            .as_mut()
            .unwrap()
            .flags
            .remove(SelectFlags::DISTINCT);
        right.compound_op = Some(CompoundOp::Intersect);
        assert!(!flatten_allowed(&parent, &right, 0, false, 0, 0));
    }

    #[test]
    fn compound_conversion_keeps_sort_and_limit_outside_duplicate_elimination() {
        let mut select = query([integer(2)]);
        select.prior = Some(Box::new(query([integer(1)])));
        select.flags.insert(SelectFlags::COMPOUND);
        select.compound_op = Some(CompoundOp::UnionAll);
        let mut ordering = expr(TK_COLLATE);
        ordering.flags.insert(ExprFlags::COLLATE);
        select.order_by = list([ordering]);
        select.limit = Some(integer(3));
        select.with = Some(With::default());
        convert_compound_select_to_subquery(&mut select).unwrap();
        assert!(select.prior.is_some());

        select.compound_op = Some(CompoundOp::Except);
        convert_compound_select_to_subquery(&mut select).unwrap();
        assert!(select.flags.contains(SelectFlags::CONVERTED));
        assert!(!select.flags.contains(SelectFlags::COMPOUND));
        assert_eq!(select.result.0[0].expr.op, ExprOp::Token(TK_ASTERISK));
        assert_eq!(select.limit.as_ref().unwrap().op, ExprOp::Token(TK_INTEGER));
        assert!(select.with.is_none());
        assert_eq!(select.order_by.0.len(), 1);
        let body = has_subquery(&select.source.0[0]).unwrap();
        assert_eq!(body.compound_op, Some(CompoundOp::Except));
        assert!(body.prior.is_some() && body.with.is_some());
        assert!(body.order_by.0.is_empty() && body.limit.is_none());
    }

    #[test]
    fn unused_union_all_columns_preserve_ordering_and_the_overflow_mask() {
        let width = BMS + 2;
        let mut subselect = query((0..width).map(integer));
        subselect.prior = Some(Box::new(query((0..width).map(integer))));
        subselect.compound_op = Some(CompoundOp::UnionAll);
        subselect.order_by = list([integer(2)]);
        subselect.order_by.0[0].reference = ExprListRef::OrderBy {
            result_column: 2,
            alias: 0,
        };
        let mut source = source(subselect);
        source.col_used = column_bit(width as usize - 1);

        assert_eq!(
            disable_unused_subquery_result_columns(&mut source).unwrap(),
            2 * (BMS as usize - 2)
        );
        for arm in terms(has_subquery(&source).unwrap()) {
            for (index, item) in arm.result.0.iter().enumerate() {
                let kept = index == 1 || index >= BMS as usize - 1;
                assert_eq!(item.expr.op == ExprOp::Token(TK_INTEGER), kept);
            }
        }
        assert!(has_subquery(&source)
            .unwrap()
            .flags
            .contains(SelectFlags::PUSH_DOWN));
        assert_eq!(
            disable_unused_subquery_result_columns(&mut source).unwrap(),
            0
        );
    }

    #[test]
    fn ctes_and_set_compounds_keep_unused_columns_intact() {
        let mut subselect = query([integer(1)]);
        subselect.prior = Some(Box::new(query([integer(2)])));
        subselect.compound_op = Some(CompoundOp::Union);
        let mut source = source(subselect);
        assert_eq!(
            disable_unused_subquery_result_columns(&mut source).unwrap(),
            0
        );
        let SourceBinding::Subquery(sub) = &mut source.binding else {
            unreachable!()
        };
        sub.select.compound_op = Some(CompoundOp::UnionAll);
        source.cte_use = Some(CteUseId(0));
        assert_eq!(
            disable_unused_subquery_result_columns(&mut source).unwrap(),
            0
        );
        assert_eq!(
            has_subquery(&source).unwrap().result.0[0].expr.op,
            ExprOp::Token(TK_INTEGER)
        );
    }

    fn with_cte(name: &[u8], barrier: bool) -> With {
        With {
            ctes: vec![Cte {
                name: name.into(),
                columns: ExprList::default(),
                query: Box::new(query([integer(1)])),
                circular_error: None,
                usage: None,
                materialization: Materialization::Any,
            }],
            outermost_view: barrier,
        }
    }

    #[test]
    fn with_scopes_shadow_outer_names_but_a_view_hides_outer_ctes() {
        let parse = Parse::default();
        let mut stack = vec![with_cte(b"cte", false)];
        let mut inner = Some(with_cte(b"CTE", false));
        let pushed = sqlite3_with_push(&parse, &mut stack, &mut inner).unwrap();
        assert_eq!(search_with(&stack, b"cTe"), Some((1, 0)));
        sqlite3_select_pop_with(&mut stack, &mut inner, pushed).unwrap();
        assert!(inner.is_some());
        assert_eq!(search_with(&stack, b"cTe"), Some((0, 0)));

        let mut view = Some(with_cte(b"internal", true));
        sqlite3_with_push(&parse, &mut stack, &mut view).unwrap();
        assert_eq!(search_with(&stack, b"cte"), None);
        assert_eq!(search_with(&stack, b"Internal"), Some((1, 0)));
    }

    #[test]
    fn table_function_argument_error_preserves_non_utf8_names() {
        let mut source = table_source(b"\xff");
        cannot_be_function(&source).unwrap();
        source.arguments = SourceArguments::TableFunction(ExprList::default());
        let error = cannot_be_function(&source).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"'\xff' is not a function");
    }

    #[derive(Default)]
    struct Host {
        schema_load: SchemaInitInfo,
        custom_binary: bool,
        collation_calls: Vec<Vec<u8>>,
    }

    impl Host {
        fn inspect_collation(&mut self, expr: &Expr) -> DbResult<()> {
            if expr.op == ExprOp::Token(TK_COLLATE) {
                let ExprLiteral::Token(name) = &expr.literal else {
                    panic!("expected a collation name")
                };
                self.collation_calls.push(name.to_vec());
                return Err(DbError::from_bytes(
                    if name.as_ref() == b"fatal" {
                        ResultCode::IOERR
                    } else {
                        ResultCode::ERROR_MISSING_COLLSEQ
                    },
                    [b"no such collation sequence: ", name.as_ref()].concat(),
                ));
            }
            Ok(())
        }
    }

    macro_rules! unused_methods {
        ($(fn $name:ident $(<$lt:lifetime>)? ($($args:tt)*) -> $ret:ty);+ $(;)?) => {$(
            fn $name $(<$lt>)? ($($args)*) -> $ret {
                panic!("unexpected {}", stringify!($name))
            }
        )+};
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &[],
                encoding: Encoding::Utf8,
                flags: Default::default(),
                db_flags: Default::default(),
                disabled_optimizations: 0,
                limits: &HARD_LIMITS,
                schema_load: &self.schema_load,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }

        fn binary_collation_is_builtin(&self, resolved_encoding: Option<Encoding>) -> DbResult<bool> {
            assert!(resolved_encoding.is_none_or(|encoding| encoding == Encoding::Utf8));
            Ok(!self.custom_binary)
        }

        fn comparison_collation(
            &mut self,
            _: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<ComparisonCollation<'_>> {
            if let Some(right) = &expr.right {
                self.inspect_collation(right)?;
            }
            Ok(ComparisonCollation {
                name: b"BINARY",
                encoding: Encoding::Utf8,
                is_builtin_binary: self.binary_collation_is_builtin(Some(Encoding::Utf8))?,
            })
        }

        fn has_authorizer(&self) -> bool {
            false
        }

        fn collations(&mut self) -> &mut dyn CollationHost {
            self
        }

        unused_methods! {
            fn schema(&self, _: DbId) -> DbResult<CatalogSchema<'_>>;
            fn table(&self, _: TableId) -> DbResult<&Table>;
            fn index(&self, _: IndexId) -> DbResult<&Index>;
            fn trigger(&self, _: TriggerId) -> DbResult<&Trigger>;
            fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]>;
            fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()>;
            fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>>;
            fn find_function(&self, _: &[u8], _: i16, _: Encoding, _: bool) -> FunctionResolution<'_>;
            fn diagnostics(&mut self) -> &mut dyn DiagnosticHost;
            fn authorize(&mut self, _: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision>;
            fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId>;
            fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan>;
            fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()>;
            fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()>;
            fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()>;
            fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()>;
            fn sql_host(&mut self) -> &mut dyn SqlHost;
        }
    }

    impl CollationHost for Host {
        fn find_coll_seq(
            &mut self,
            encoding: Encoding,
            name: Option<&[u8]>,
            mode: CollationLookupMode,
        ) -> DbResult<CollationLookup<'_>> {
            assert_eq!(
                (encoding, name, mode),
                (Encoding::Utf8, None, CollationLookupMode::Existing)
            );
            Ok(CollationLookup::Callable(ResolvedCollation {
                name: b"BINARY",
                encoding,
                aligned: false,
                compare: &<[u8]>::cmp,
            }))
        }

        fn expr_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<Option<ResolvedCollation<'_>>> {
            self.inspect_collation(expr)?;
            Ok(None)
        }

        fn expr_skip_collate_and_likely<'a>(&self, expr: &'a Expr) -> &'a Expr {
            expr
        }

        unused_methods! {
            fn locate_coll_seq(&mut self, _: &mut Parse<'_>, _: &[u8], _: SchemaLoadState) -> DbResult<CollationLookup<'_>>;
            fn expr_nn_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn expr_coll_seq_match(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<bool>;
            fn expr_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare(&self, _: &[u8], _: &[u8]) -> std::cmp::Ordering;
            fn is_binary(&self, _: Option<ResolvedCollation<'_>>) -> bool;
            fn expr_add_collate_token(&mut self, _: &mut Parse<'_>, _: Expr, _: Token<'_>, _: bool) -> DbResult<Expr>;
            fn expr_add_collate_string(&mut self, _: &mut Parse<'_>, _: Expr, _: &[u8]) -> DbResult<Expr>;
            fn expr_skip_collate<'a>(&self, _: &'a Expr) -> &'a Expr;
        }
    }

    struct Services;

    impl ExprEmitServices for Services {
        fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
            use crate::expr::ast_affinity::AstCopy;
            AstCopy::new(&mut |_| unreachable!(), &mut || unreachable!()).expr_dup(expr, false)
        }

        unused_methods! {
            fn database_for_table(&self, _: &Context<'_, '_, '_>, _: TableId) -> DbResult<DbId>;
            fn aggregate(&self, _: AggInfoId) -> DbResult<&AggInfo>;
            fn code_subselect(&mut self, _: &mut Context<'_, '_, '_>, _: &Expr) -> DbResult<Register>;
            fn code_in(&mut self, _: &mut Context<'_, '_, '_>, _: &Expr, _: Operand, _: Operand, _: &mut crate::expr::emit::ExprCodeState) -> DbResult<()>;
        }
    }

    impl SubqueryServices for Services {
        fn affinity(&mut self, _: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity> {
            Ok(expr.affinity)
        }

        unused_methods! {
            fn select(&mut self, _: &mut Context<'_, '_, '_>, _: &mut Select, _: &mut SelectDest) -> DbResult<()>;
        }
    }

    impl SelectOutputCatalog for Services {
        fn table<'a>(
            &'a mut self,
            compile: &'a mut Context<'_, '_, '_>,
            table: TableId,
        ) -> DbResult<&'a Table> {
            compile.transient_table(table)
        }

        unused_methods! {
            fn create_column(&mut self, _: &mut Context<'_, '_, '_>, _: &mut SrcItem, _: u16) -> DbResult<Expr>;
        }
    }

    impl SelectRewriteAst for Services {
        fn duplicate_select(
            &mut self,
            _: &mut Context<'_, '_, '_>,
            select: &Select,
        ) -> DbResult<Select> {
            use crate::expr::ast_affinity::AstCopy;
            AstCopy::new(&mut |_| unreachable!(), &mut || unreachable!()).select_dup(select, false)
        }

        fn duplicate_pushed_predicate(
            &mut self,
            _: &mut Context<'_, '_, '_>,
            predicate: &Expr,
        ) -> DbResult<Expr> {
            ExprEmitServices::duplicate_expr(self, predicate)
        }
    }

    impl WindowAst for Services {
        unused_methods! {
            fn duplicate_expr(&mut self, _: &Expr) -> DbResult<Expr>;
            fn duplicate_list(&mut self, _: &ExprList) -> DbResult<ExprList>;
            fn constant(&mut self, _: &mut Expr) -> bool;
            fn rename_expr_unmap(&mut self, _: &mut Parse<'_>, _: &Expr) -> ();
            fn compare_expr(&mut self, _: &Expr, _: &Expr) -> crate::window::WindowCompare;
            fn is_integer(&mut self, _: &Expr) -> DbResult<bool>;
        }
    }

    impl WindowRewriteHost for Services {
        fn preserve_aggregates(&mut self, select: &mut Select) -> DbResult<()> {
            assert!(terms(select).all(|arm| arm.source.0.is_empty()));
            Ok(())
        }

        unused_methods! {
            fn reserve_subquery_table(&mut self, _: &mut Context<'_, '_, '_>) -> DbResult<TableId>;
            fn finish_subquery_table(&mut self, _: &mut Context<'_, '_, '_>, _: TableId, _: &mut Select) -> DbResult<()>;
            fn function(&mut self, _: FunctionId) -> DbResult<Arc<FuncDef>>;
        }
    }

    impl SelectPrepServices for Services {
        fn resolve_cte(
            &mut self,
            compile: &mut Context<'_, '_, '_>,
            expansion: &mut SelectExpansion,
            source: &mut SrcItem,
        ) -> DbResult<bool> {
            resolve_from_term_to_cte(compile, self, expansion, source, || unreachable!())
        }

        fn process_join(&mut self, _: &mut Context<'_, '_, '_>, _: &mut Select) -> DbResult<()> {
            Ok(())
        }

        unused_methods! {
            fn convert_compound(&mut self, _: &mut Context<'_, '_, '_>, _: &mut Select) -> DbResult<()>;
            fn lookup_table(&mut self, _: &mut Context<'_, '_, '_>, _: &SrcItem) -> DbResult<(DbId, TableId)>;
            fn copy_view(&mut self, _: &mut Context<'_, '_, '_>, _: DbId, _: TableId) -> DbResult<Box<Select>>;
            fn expand_subquery(&mut self, _: &mut Context<'_, '_, '_>, _: &mut SrcItem) -> DbResult<()>;
            fn lookup_index(&mut self, _: &mut Context<'_, '_, '_>, _: &mut SrcItem) -> DbResult<()>;
            fn source_table<'a>(&'a self, _: &'a mut Context<'_, '_, '_>, _: &SrcItem) -> DbResult<(&'a Table, Option<DbId>)>;
            fn rowid_alias<'a>(&self, _: &'a Table) -> Option<&'a [u8]>;
            fn match_nested_name(&self, _: &ExprListItem, _: &[u8]) -> bool;
            fn unmap_star_token(&mut self, _: &mut Context<'_, '_, '_>, _: &Expr) -> DbResult<()>;
            fn resolve_select_names(&mut self, _: &mut Context<'_, '_, '_>, _: &mut Select, _: &mut ResolverScopes<'_>, _: Option<NameContextId>) -> DbResult<()>;
            fn subquery_column_types(&mut self, _: &mut Context<'_, '_, '_>, _: TableId, _: &Select, _: Affinity) -> DbResult<()>;
        }
    }

    #[test]
    fn cte_references_share_usage_and_restore_the_defining_scope_after_circularity() {
        let mut host = Host::default();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 0);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        let mut scopes = SelectExpansion::default();
        scopes.with.push(with_cte(b"outer", false));
        scopes.with.push(with_cte(b"inner", false));
        let mut first = table_source(b"OUTER");
        let mut second = table_source(b"outer");
        assert!(Services
            .resolve_cte(&mut compile, &mut scopes, &mut first)
            .unwrap());
        assert!(Services
            .resolve_cte(&mut compile, &mut scopes, &mut second)
            .unwrap());
        assert_ne!(first.table, second.table);
        assert_eq!(first.cte_use, second.cte_use);
        assert_eq!(compile.cte_use(first.cte_use.unwrap()).unwrap().uses, 2);

        scopes.with[0].ctes[0]
            .query
            .source
            .0
            .push(table_source(b"outer"));
        let error = Services
            .resolve_cte(&mut compile, &mut scopes, &mut table_source(b"outer"))
            .unwrap_err();
        assert_eq!(error.message_bytes(), b"circular reference: outer");
        assert!(scopes.with[0].ctes[0].circular_error.is_none());
        assert_eq!(search_with(&scopes.with, b"inner"), Some((1, 0)));
        assert_eq!(compile.subquery_nesting_depth(), 0);
    }

    fn bound_column(cursor: CursorId, table: TableId, affinity: Affinity) -> Expr {
        let mut expr = column(0, affinity);
        expr.table_or_register = cursor.0 as i32;
        expr.detail = ExprDetail::Table(Some(table));
        expr
    }

    fn one_column_table(compile: &mut Context<'_, '_, '_>, affinity: Affinity) -> TableId {
        let mut result = list([integer(1)]);
        result.0[0].name_kind = ExprNameKind::Name;
        result.0[0].name = Some(b"value".as_slice().into());
        let mut source = source(Select {
            result,
            id: Some(SelectId(4)),
            ..Select::default()
        });
        sqlite3_expand_subquery(compile, &mut Services, &mut source, || unreachable!()).unwrap();
        let id = source.table.unwrap();
        let table = compile.transient_table_mut(id).unwrap();
        assert_eq!(&*table.name, b"(subquery-4)");
        assert!(!table.visible_rowid());
        table.columns[0].affinity = affinity;
        id
    }

    #[test]
    fn flattening_union_all_copies_peers_and_remaps_each_companion_cursor() {
        let mut host = Host::default();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 0);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        let table = one_column_table(&mut compile, Affinity::Integer);
        let mut prior = None;
        let mut expected = Vec::new();
        for _ in 0..3 {
            let cursor = compile.alloc_cursors(NonZeroU32::MIN).unwrap();
            let mut arm = query([bound_column(cursor, table, Affinity::Integer)]);
            arm.source.0.push(SrcItem {
                table: Some(table),
                cursor: Some(cursor),
                ..SrcItem::default()
            });
            arm.flags.insert(SelectFlags::COMPOUND);
            arm.compound_op = prior.as_ref().map(|_| CompoundOp::UnionAll);
            arm.prior = prior;
            prior = Some(Box::new(arm));
            expected.push(cursor);
        }
        let inner = prior.unwrap();
        let inner_cursor = compile.alloc_cursors(NonZeroU32::MIN).unwrap();
        let companion = compile.alloc_cursors(NonZeroU32::MIN).unwrap();
        let mut outer = query([
            bound_column(inner_cursor, table, Affinity::Integer),
            bound_column(companion, table, Affinity::Integer),
        ]);
        outer.source.0 = vec![
            SrcItem {
                table: Some(table),
                cursor: Some(inner_cursor),
                binding: subquery(inner),
                ..SrcItem::default()
            },
            SrcItem {
                table: Some(table),
                cursor: Some(companion),
                ..SrcItem::default()
            },
        ];
        assert!(flatten_subquery(&mut compile, &mut Services, &mut outer, 0, false).unwrap());
        let mut companion_cursors = Vec::new();
        for (index, arm) in terms(&outer).enumerate() {
            assert_eq!(arm.compound_op, (index < 2).then_some(CompoundOp::UnionAll));
            assert_eq!(arm.source.0[0].cursor, Some(expected[2 - index]));
            assert_eq!(arm.source.0[0].col_used, 1);
            assert_eq!(
                arm.result.0[0].expr.table_or_register,
                expected[2 - index].0 as i32
            );
            let cursor = arm.source.0[1].cursor.unwrap();
            assert!(!companion_cursors.contains(&cursor));
            assert_eq!(arm.result.0[1].expr.table_or_register, cursor.0 as i32);
            companion_cursors.push(cursor);
        }
        assert_eq!(companion_cursors.len(), 3);
    }

    #[test]
    fn push_down_protects_distinct_representatives_and_targets_having_for_aggregates() {
        let mut host = Host::default();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 0);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        let id = one_column_table(&mut compile, Affinity::Blob);
        let outer_col = || bound_column(CursorId(2), id, Affinity::Blob);
        let inner_col = || bound_column(CursorId(1), id, Affinity::Blob);
        let mut distinct = query([inner_col()]);
        distinct.flags.insert(SelectFlags::DISTINCT);
        let mut target = source(distinct);
        target.table = Some(id);
        target.cursor = Some(CursorId(2));
        let mut typeof_column = expr(TK_FUNCTION);
        typeof_column.flags.insert(ExprFlags::CONST_FUNC);
        typeof_column.literal = ExprLiteral::Token(b"typeof".as_slice().into());
        typeof_column.arguments = ExprArguments::List(list([outer_col()]));
        let mut integer_name = expr(TK_STRING);
        integer_name.literal = ExprLiteral::Token(b"integer".as_slice().into());
        let mut outer = Select {
            source: SrcList(vec![target]),
            predicate: Some(binary(TK_EQ, typeof_column, integer_name)),
            ..Select::default()
        };
        assert_eq!(
            push_down_where_terms(&mut compile, &mut Services, &mut outer, 0).unwrap(),
            0
        );
        assert!(has_subquery(&outer.source.0[0])
            .unwrap()
            .predicate
            .is_none());

        let SourceBinding::Subquery(sub) = &mut outer.source.0[0].binding else {
            unreachable!()
        };
        sub.select.flags.remove(SelectFlags::DISTINCT);
        sub.select.flags.insert(SelectFlags::AGGREGATE);
        outer.predicate = Some(binary(TK_GE, outer_col(), integer(1)));
        assert_eq!(
            push_down_where_terms(&mut compile, &mut Services, &mut outer, 0).unwrap(),
            1
        );
        let sub = has_subquery(&outer.source.0[0]).unwrap();
        assert!(sub.predicate.is_none());
        assert_eq!(
            sub.having
                .as_ref()
                .unwrap()
                .left
                .as_ref()
                .unwrap()
                .table_or_register,
            1
        );
        assert_eq!(
            outer
                .predicate
                .as_ref()
                .unwrap()
                .left
                .as_ref()
                .unwrap()
                .table_or_register,
            2
        );
    }

    fn collated_integer(name: &[u8]) -> Expr {
        let mut collate = expr(TK_COLLATE);
        collate
            .flags
            .insert(ExprFlags::COLLATE.union(ExprFlags::SKIP));
        collate.literal = ExprLiteral::Token(name.into());
        collate.left = Some(Box::new(integer(1)));
        collate
    }

    #[test]
    fn compound_pushdown_visits_missing_collations_in_arm_order() {
        let mut host = Host::default();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 0);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        let mut right = query([collated_integer(b"c2")]);
        right.compound_op = Some(CompoundOp::Union);
        let mut middle = query([collated_integer(b"c1")]);
        middle.compound_op = Some(CompoundOp::Union);
        middle.prior = Some(Box::new(query([integer(1)])));
        right.prior = Some(Box::new(middle));
        let table = one_column_table(&mut compile, Affinity::None);
        let cursor = CursorId(2);
        let mut target = source(right);
        target.table = Some(table);
        target.cursor = Some(cursor);
        let mut select = Select {
            source: SrcList(vec![target]),
            predicate: Some(binary(
                TK_GT,
                bound_column(cursor, table, Affinity::None),
                integer(0),
            )),
            ..Select::default()
        };
        push_down_where_terms(&mut compile, &mut Services, &mut select, 0).unwrap();
        let error = super::super::resolve_aggregate::parse_ok(&mut compile).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
        assert_eq!(error.message_bytes(), b"no such collation sequence: c1");
        assert_eq!(host.collation_calls, [b"c2", b"c1"]);
    }

    #[test]
    fn constant_discovery_defers_only_missing_collations() {
        for (right, expected, last, calls) in [
            (
                b"c2".as_slice(),
                ResultCode::ERROR_MISSING_COLLSEQ,
                b"c1".as_slice(),
                vec![b"c2".to_vec(), b"c1".to_vec()],
            ),
            (
                b"fatal",
                ResultCode::IOERR,
                b"fatal",
                vec![b"fatal".to_vec()],
            ),
        ] {
            let mut host = Host::default();
            let mut parse = Parse::default();
            let mut state = CompileState::new(&mut host, &mut parse, 0);
            let mut compile =
                CompileContext::new(&mut state, Default::default(), Default::default(), 0);
            let equals = |index, name| {
                binary(TK_EQ, column(index, Affinity::None), collated_integer(name))
            };
            let mut select = Select {
                predicate: Some(binary(TK_AND, equals(0, b"c1"), equals(1, right))),
                ..Select::default()
            };
            let error = propagate_constants(&mut compile, &mut Services, &mut select)
                .and_then(|_| super::super::resolve_aggregate::parse_ok(&mut compile))
                .unwrap_err();
            assert_eq!(error.code, expected);
            assert!(error.message_bytes().ends_with(last));
            assert_eq!(host.collation_calls, calls);
        }
    }

    #[test]
    fn propagation_keeps_defining_equalities_and_reaches_a_fixpoint_without_changing_affinities() {
        let mut host = Host::default();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 0);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);

        let a = || column(0, Affinity::None);
        let b = || column(1, Affinity::Integer);
        let mut call = expr(TK_FUNCTION);
        call.arguments = ExprArguments::List(list([a()]));
        let mut select = Select {
            predicate: Some(binary(
                TK_AND,
                binary(TK_EQ, a(), integer(123)),
                binary(
                    TK_AND,
                    binary(TK_EQ, b(), a()),
                    binary(TK_AND, binary(TK_GE, b(), integer(0)), call),
                ),
            )),
            ..Select::default()
        };
        assert_eq!(
            propagate_constants(&mut compile, &mut Services, &mut select).unwrap(),
            2
        );
        let root = select.predicate.as_ref().unwrap();
        let defining_a = root.left.as_deref().unwrap().left.as_deref().unwrap();
        assert!(!defining_a.flags.contains(ExprFlags::FIXED_COL));
        let second = root.right.as_deref().unwrap();
        let definition_b = second.left.as_deref().unwrap();
        assert!(!definition_b
            .left
            .as_ref()
            .unwrap()
            .flags
            .contains(ExprFlags::FIXED_COL));
        assert!(definition_b
            .right
            .as_ref()
            .unwrap()
            .flags
            .contains(ExprFlags::FIXED_COL));
        let last = second.right.as_deref().unwrap();
        let fixed_b = last.left.as_deref().unwrap().left.as_deref().unwrap();
        assert_eq!(
            (fixed_b.op, fixed_b.affinity),
            (ExprOp::Column, Affinity::Integer)
        );
        assert!(fixed_b.flags.contains(ExprFlags::FIXED_COL));
        let ExprArguments::List(args) = &last.right.as_deref().unwrap().arguments else {
            unreachable!()
        };
        assert!(!args.0[0].expr.flags.contains(ExprFlags::FIXED_COL));
        assert_eq!(
            propagate_constants(&mut compile, &mut Services, &mut select).unwrap(),
            0
        );
    }

    #[test]
    fn propagation_rejects_replaced_binary_and_outer_join_equalities() {
        let mut parse = Parse::default();
        let mut host = Host {
            custom_binary: true,
            ..Host::default()
        };
        let make_select = |outer_join| {
            let a = || column(0, Affinity::Text);
            let mut eq = binary(TK_EQ, a(), integer(123));
            if outer_join {
                set_join_expr(&mut eq, CursorId(1), OnClauseKind::Outer);
            }
            Select {
                predicate: Some(binary(TK_AND, eq, binary(TK_GE, a(), integer(0)))),
                ..Select::default()
            }
        };
        let mut state = CompileState::new(&mut host, &mut parse, 0);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        assert_eq!(
            propagate_constants(&mut compile, &mut Services, &mut make_select(false)).unwrap(),
            0
        );
        let mut host = Host::default();
        let mut state = CompileState::new(&mut host, &mut parse, 0);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        assert_eq!(
            propagate_constants(&mut compile, &mut Services, &mut make_select(true)).unwrap(),
            0
        );
    }

    #[test]
    fn recursive_arms_share_a_cursor_and_report_duplicate_recursive_references() {
        let recursive = |prior| Select {
            prior: Some(Box::new(prior)),
            compound_op: Some(CompoundOp::UnionAll),
            source: SrcList(vec![table_source(b"Tree")]),
            ..Select::default()
        };
        let mut select = recursive(recursive(query([integer(1)])));
        let mut parse = Parse::default();
        let mut host = Host::default();
        let mut state = CompileState::new(&mut host, &mut parse, 0);
        let mut compile =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        let table = TableId(19);
        let (eligible, arms) =
            recursive_anchors(&mut compile, &mut select, b"tree", table).unwrap();
        assert!(eligible);
        assert_eq!(arms, 2);
        let first = &select.source.0[0];
        let second = &select.prior.as_ref().unwrap().source.0[0];
        assert!(first.recursive && second.recursive);
        assert_eq!((first.table, first.cursor), (Some(table), second.cursor));

        let mut select = recursive(query([integer(1)]));
        select.source.0.push(table_source(b"TREE"));
        let error = recursive_anchors(&mut compile, &mut select, b"tree", table).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"multiple references to recursive table: tree"
        );
    }
}
