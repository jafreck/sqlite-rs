//! Join path selection and order-sensitive WHERE plan transformations.

use std::{cmp::Ordering, mem, rc::Rc};

use core::sqliteint::{
    Affinity, Bitmask, ColumnFlags, ConflictAction, CteUse, CteUseId, CursorId, DbError, DbResult,
    DistinctMode, Expr, ExprArguments, ExprDetail, ExprFlags, ExprList, ExprListRef, ExprLiteral,
    ExprOp, ExprOrigin, FrameBound, Index, IndexedColumn, IndexedExpr, JoinType, KeyCollation,
    LogEst, Materialization, Optimization, ResultCode, SortFlags, SourceArguments, SourceBinding,
    SrcItem, SrcList, TableFlags, TableKind, WhereFlags, BMS, LOGEST_MAX, LOGEST_MIN, XN_ROWID,
};
use core::util::{log_est, log_est_add};
use syntax::parse::{
    TK_AGG_COLUMN, TK_AGG_FUNCTION, TK_CAST, TK_COLUMN, TK_DOT, TK_FUNCTION, TK_ID, TK_IF_NULL_ROW,
    TK_REGISTER,
};

use super::terms_stats::{est_log, where_find_term, where_scan_init};
use crate::expr::ast_affinity::{
    comparison_collation_for_transient_table, expr_collations_match, with_expr_collation_name,
};
use crate::expr::matching_aggregates::{expr_compare_skip, ExprComparison};
use crate::spine::CompileContext;
use crate::wherecode::WhereCodeServices;
use crate::whereexpr::{where_expr_list_usage, where_expr_usage_nn, where_loop_bloomable};
use crate::whereint::*;

// This profile does not compile WHERETRACE_ENABLED, so arguments are not evaluated.
macro_rules! wheretrace_all_loops {
    ($info:expr, $clause:expr) => {};
}
pub(crate) use wheretrace_all_loops;

const GROUP_OR_DISTINCT: WhereFlags = WhereFlags::GROUP_BY.union(WhereFlags::DISTINCT_BY);
const MIN_MAX: WhereFlags = WhereFlags::ORDER_BY_MIN.union(WhereFlags::ORDER_BY_MAX);
const IN_ORDER: WhereFlags = WhereFlags::ORDER_BY_LIMIT.union(MIN_MAX);
const OUTER_OR_CROSS: JoinType = JoinType::OUTER.union(JoinType::CROSS);
const NULLABLE_JOIN: JoinType = JoinType::LEFT
    .union(JoinType::RIGHT)
    .union(JoinType::LEFT_OF_RIGHT_JOIN);

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn from_item<'a>(source: &'a SrcList, plan: &WhereLoopPlan) -> DbResult<&'a SrcItem> {
    source
        .0
        .get(usize::from(plan.table))
        .ok_or_else(|| internal("WHERE loop has no FROM term"))
}

fn source_cursor(source: &SrcItem) -> DbResult<CursorId> {
    source
        .cursor
        .ok_or_else(|| internal("WHERE source has no cursor"))
}

fn order_column(expr: &Expr, cursor: CursorId) -> Option<i16> {
    (matches!(
        expr.op,
        ExprOp::Column | ExprOp::Token(TK_COLUMN | TK_AGG_COLUMN)
    ) && u32::try_from(expr.table_or_register) == Ok(cursor.0))
    .then_some(expr.column_or_variable)
}

fn prefix_mask(count: usize) -> Bitmask {
    (1 << count) - 1
}

struct OrderMatch {
    satisfied: Bitmask,
    reverse: Bitmask,
    order_distinct: bool,
    distinct_loops: Bitmask,
}

impl OrderMatch {
    fn new() -> Self {
        Self {
            satisfied: 0,
            reverse: 0,
            order_distinct: true,
            distinct_loops: 0,
        }
    }

    fn count(&self, len: usize) -> i8 {
        if self.satisfied == prefix_mask(len) {
            len as i8
        } else if self.order_distinct {
            -1
        } else {
            self.satisfied.trailing_ones() as i8
        }
    }
}

fn where_path_match_subquery_ob(
    order: &PathOrder<'_>,
    subquery_order: &ExprList,
    (cursor, depth): (CursorId, usize),
    coroutine: bool,
    matched: &mut OrderMatch,
    mut collations_match: impl FnMut(&Expr, &Expr) -> DbResult<bool>,
) -> DbResult<bool> {
    let first = matched.satisfied.trailing_ones() as usize;
    let mut matched_any = false;
    let mut reverse = false;
    for (offset, (outer, inner)) in order.terms.0[first..].iter().zip(&subquery_order.0).enumerate() {
        let ExprListRef::OrderBy { result_column, .. } = inner.reference else {
            break;
        };
        if result_column == 0
            || order_column(&outer.expr, cursor).and_then(|col| u16::try_from(col).ok())
                != Some(result_column - 1)
            || !collations_match(&outer.expr, &inner.expr)?
        {
            break;
        }
        if !order.control.contains(WhereFlags::GROUP_BY) {
            if outer.sort_flags.contains(SortFlags::BIG_NULL)
                != inner.sort_flags.contains(SortFlags::BIG_NULL)
            {
                break;
            }
            let opposite = outer.sort_flags.contains(SortFlags::DESC)
                != inner.sort_flags.contains(SortFlags::DESC);
            if offset == 0 {
                reverse = opposite;
                if reverse {
                    if coroutine {
                        break;
                    }
                    matched.reverse |= 1 << depth;
                }
            } else if reverse != opposite {
                break;
            }
        }
        matched.satisfied |= 1 << (first + offset);
        matched_any = true;
    }
    Ok(matched_any)
}

fn path_term(
    clause: &WhereClause,
    reference: Option<WhereTermRef>,
) -> DbResult<&WhereTerm> {
    reference
        .filter(|reference| reference.outer_depth == 0)
        .and_then(|reference| clause.terms.get(reference.term))
        .ok_or_else(|| internal("invalid WHERE equality term reference"))
}

fn index_collation(index: &Index, column: usize) -> DbResult<&[u8]> {
    match index.collations.get(column) {
        Some(KeyCollation::IntrinsicBinary) => Ok(b"BINARY"),
        Some(KeyCollation::Named(name)) => Ok(name),
        None => Err(internal("missing WHERE index collation")),
    }
}

#[derive(Clone, Copy)]
struct OrderKey {
    column: IndexedColumn,
    desc: bool,
    nullable: bool,
}

struct IndexOrder<'a> {
    keys: usize,
    index: Option<&'a Index>,
    table: Option<&'a PlanningTable>,
}

impl IndexOrder<'_> {
    fn key(&self, position: usize) -> DbResult<OrderKey> {
        let (Some(index), Some(table)) = (self.index, self.table) else {
            return Ok(OrderKey {
                column: IndexedColumn::Rowid,
                desc: false,
                nullable: false,
            });
        };
        let desc = index
            .sort_orders
            .get(position)
            .ok_or_else(|| internal("missing WHERE index sort flags"))?
            .contains(SortFlags::DESC);
        let (column, nullable) = match index.columns[position] {
            IndexedColumn::Column(column) if Some(column) == table.integer_primary_key_column => {
                (IndexedColumn::Rowid, false)
            }
            IndexedColumn::Column(column) => {
                let nullable = table
                    .columns
                    .get(usize::from(column))
                    .ok_or_else(|| internal("WHERE index column is outside the table"))?
                    .not_null
                    == ConflictAction::None;
                (IndexedColumn::Column(column), nullable)
            }
            column => (column, column == IndexedColumn::Expression),
        };
        Ok(OrderKey {
            column,
            desc,
            nullable,
        })
    }

    fn len(&self) -> usize {
        self.index.map_or(1, |index| index.columns.len())
    }

    fn big_null_allowed(&self, position: usize, equalities: usize) -> bool {
        position == equalities
            && (position < self.keys
                || self.table.is_some_and(PlanningTable::has_rowid)
                || self.index.is_some_and(|index| !index.is_primary_key()))
    }
}

fn match_index_column(
    context: &mut CompileContext<'_, '_, '_>,
    index: Option<&Index>,
    position: usize,
    key: OrderKey,
    item: &Expr,
    cursor: CursorId,
) -> DbResult<bool> {
    let expr = context
        .with_collations(|_, collations| Ok(collations.expr_skip_collate_and_likely(item)))?;
    let matches = match key.column {
        IndexedColumn::Rowid => return Ok(order_column(expr, cursor) == Some(XN_ROWID)),
        IndexedColumn::Column(column) => {
            order_column(expr, cursor).and_then(|col| u16::try_from(col).ok()) == Some(column)
        }
        IndexedColumn::Expression => {
            let expression = index
                .and_then(|index| index.expressions.0.get(position))
                .ok_or_else(|| internal("missing WHERE index expression"))?;
            expr_compare_skip(Some(expr), Some(&expression.expr), Some(cursor))?
                == ExprComparison::Equal
        }
    };
    if !matches {
        return Ok(false);
    }
    let collation = index_collation(
        index.ok_or_else(|| internal("non-rowid sort key has no index"))?,
        position,
    )?;
    with_expr_collation_name(context, item, |name| Ok(name.eq_ignore_ascii_case(collation)))
}

struct PathOrder<'a> {
    terms: &'a ExprList,
    control: WhereFlags,
}

impl PathOrder<'_> {
    fn equality_operators(&self) -> u16 {
        WO_EQ
            | WO_IS
            | WO_ISNULL
            | if self.control.intersects(IN_ORDER) {
                WO_IN
            } else {
                0
            }
    }

    fn match_equalities(
        &self,
        context: &mut CompileContext<'_, '_, '_>,
        services: &mut impl WhereCodeServices,
        clause: &WhereClause,
        candidate: &WhereLoop,
        (cursor, ready): (CursorId, Bitmask),
        matched: &mut OrderMatch,
    ) -> DbResult<()> {
        for (i, item) in self.terms.0.iter().enumerate() {
            if matched.satisfied & (1 << i) != 0 {
                continue;
            }
            let expr = context.with_collations(|_, collations| {
                Ok(collations.expr_skip_collate_and_likely(&item.expr))
            })?;
            let Some(column) = order_column(expr, cursor) else {
                continue;
            };
            let Some(term) = where_find_term(
                context,
                services,
                (clause, &[]),
                (cursor, column),
                !ready,
                u32::from(self.equality_operators()),
                None,
            )?
            else {
                continue;
            };
            if term.operator == WO_IN
                && !candidate.terms.iter().flatten().any(|reference| {
                    reference.outer_depth == 0
                        && clause
                            .terms
                            .get(reference.term)
                            .is_some_and(|selected| std::ptr::eq(selected, term))
                })
            {
                continue;
            }
            if column >= 0 && term.operator & (WO_EQ | WO_IS) != 0 {
                let order_name = with_expr_collation_name(context, &item.expr, |name| {
                    let mut order_name = Vec::new();
                    order_name.try_reserve_exact(name.len())?;
                    order_name.extend_from_slice(name);
                    Ok(order_name)
                })?;
                let local = comparison_collation_for_transient_table(context, &term.expr)?;
                if !context.with_collations(|parse, collations| {
                    Ok(collations
                        .expr_compare_coll_seq(parse, local.as_ref().unwrap_or(&term.expr))?
                        .name
                        .eq_ignore_ascii_case(&order_name))
                })? {
                    continue;
                }
                let right = term
                    .expr
                    .right
                    .as_deref()
                    .map_or(Ok(Affinity::None), |expr| {
                        services.expr_affinity(context, expr)
                    })?;
                if right != Affinity::None {
                    let left = term
                        .expr
                        .left
                        .as_deref()
                        .ok_or_else(|| internal("missing WHERE equality left operand"))?;
                    if right != services.expr_affinity(context, left)? {
                        continue;
                    }
                }
            }
            matched.satisfied |= 1 << i;
        }
        Ok(())
    }

    fn match_index(
        &self,
        context: &mut CompileContext<'_, '_, '_>,
        clause: &WhereClause,
        candidate: &mut WhereLoop,
        index: IndexOrder<'_>,
        (cursor, depth): (CursorId, usize),
        matched: &mut OrderMatch,
    ) -> DbResult<()> {
        let WhereLoopDetail::Btree(btree) = &mut candidate.plan.detail else {
            return Err(internal("expected a B-tree WHERE loop"));
        };
        let equalities = usize::from(btree.equalities);
        let skipped = usize::from(candidate.plan.skipped);
        let mut scan_reverse = None;
        let mut rowid_matched = false;
        for position in 0..index.len() {
            let mut can_match = true;
            if (skipped..equalities).contains(&position) {
                let term = path_term(clause, candidate.terms.get(position).copied().flatten())?;
                if term.operator & self.equality_operators() != 0 {
                    if term.operator & (WO_IS | WO_ISNULL) != 0 {
                        matched.order_distinct = false;
                    }
                    continue;
                }
                // Multiple fields of one vector IN cannot each establish ordering.
                for later in position + 1..equalities {
                    let other = path_term(clause, candidate.terms.get(later).copied().flatten())?;
                    if Rc::ptr_eq(&term.expr, &other.expr) {
                        can_match = false;
                        break;
                    }
                }
            }
            let key = index.key(position)?;
            if key.column == IndexedColumn::Expression || key.nullable && position >= equalities {
                matched.order_distinct = false;
            }

            let mut found = None;
            if can_match {
                for (i, item) in self.terms.0.iter().enumerate() {
                    if matched.satisfied & (1 << i) != 0 {
                        continue;
                    }
                    if match_index_column(context, index.index, position, key, &item.expr, cursor)?
                    {
                        found = Some((i, item.sort_flags));
                        break;
                    }
                    if !self.control.intersects(GROUP_OR_DISTINCT) {
                        break;
                    }
                }
            }
            if let Some((i, sort)) = found {
                if self.control.contains(WhereFlags::DISTINCT_BY) {
                    btree.distinct_columns = u16::try_from(position + 1)
                        .map_err(|_| internal("too many WHERE index columns"))?;
                }
                let mut compatible = true;
                if !self.control.contains(WhereFlags::GROUP_BY) {
                    let opposite = key.desc != sort.contains(SortFlags::DESC);
                    if let Some(reverse) = scan_reverse {
                        compatible = reverse == opposite;
                    } else {
                        scan_reverse = Some(opposite);
                        if opposite {
                            matched.reverse |= 1 << depth;
                        }
                    }
                }
                if compatible && sort.contains(SortFlags::BIG_NULL) {
                    compatible = index.big_null_allowed(position, equalities);
                    if compatible {
                        candidate.plan.flags |= WHERE_BIGNULL_SORT;
                    }
                }
                if compatible {
                    rowid_matched |= key.column == IndexedColumn::Rowid;
                    matched.satisfied |= 1 << i;
                    continue;
                }
            }
            if position < index.keys {
                matched.order_distinct = false;
            }
            break;
        }
        matched.order_distinct |= rowid_matched;
        Ok(())
    }
}

fn where_path_satisfies_order_by(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    inputs: &WhereInputs<'_>,
    info: &mut WhereInfo,
    order: PathOrder<'_>,
    outer: &[WhereLoopId],
    last: WhereLoopId,
) -> DbResult<(i8, Bitmask)> {
    let disabled = context.connection().disabled_optimizations;
    let len = order.terms.0.len();
    if len >= BMS as usize || (!outer.is_empty() && Optimization::OrderByIdxJoin.disabled(disabled))
    {
        return Ok((0, 0));
    }
    let done = prefix_mask(len);
    let mut matched = OrderMatch::new();
    let mut ready = 0;
    let mut previous = 0;
    for (depth, id) in outer.iter().copied().chain([last]).enumerate() {
        if !matched.order_distinct || matched.satisfied == done {
            break;
        }
        ready |= previous;
        let candidate = info
            .loops
            .get_mut(id)
            .ok_or_else(|| internal("missing WHERE path loop"))?;
        previous = candidate.plan.mask_self;
        if depth < outer.len() && order.control.contains(WhereFlags::ORDER_BY_LIMIT) {
            continue;
        }
        if let WhereLoopDetail::Virtual(vtab) = &candidate.plan.detail {
            if vtab.ordered != 0
                && inputs
                    .order_by
                    .is_some_and(|requested| std::ptr::eq(requested, order.terms))
            {
                matched.satisfied = done;
            } else {
                matched.order_distinct = false;
            }
            break;
        }
        let source = from_item(inputs.source, &candidate.plan)?;
        let cursor = source_cursor(source)?;
        order.match_equalities(
            context,
            services,
            &info.clause,
            candidate,
            (cursor, ready),
            &mut matched,
        )?;
        let flags = candidate.plan.flags;
        if flags & WHERE_ONEROW == 0 {
            let WhereLoopDetail::Btree(btree) = &candidate.plan.detail else {
                return Err(internal("expected a B-tree WHERE loop"));
            };
            if flags & WHERE_IPK != 0 {
                if let Some(subquery_order) = btree
                    .order_by
                    .as_ref()
                    .filter(|_| Optimization::OrderBySubq.enabled(disabled))
                {
                    if where_path_match_subquery_ob(
                        &order,
                        subquery_order,
                        (cursor, depth),
                        flags & WHERE_COROUTINE != 0,
                        &mut matched,
                        |lhs, rhs| expr_collations_match(context, lhs, rhs),
                    )? {
                        matched.order_distinct = false;
                        continue;
                    }
                }
                order.match_index(
                    context,
                    &info.clause,
                    candidate,
                    IndexOrder {
                        keys: 1,
                        index: None,
                        table: None,
                    },
                    (cursor, depth),
                    &mut matched,
                )?;
            } else {
                let Some(id) = btree.index else {
                    return Ok((0, matched.reverse));
                };
                let table = source
                    .table
                    .ok_or_else(|| internal("indexed WHERE source has no table"))?;
                let db = services.database_for_table(context, table)?;
                let index = context.catalog_index_owned(db, id)?;
                if index.unordered {
                    return Ok((0, matched.reverse));
                }
                let table = context.catalog_table_owned(db, table)?;
                matched.order_distinct = index.is_unique() && flags & WHERE_SKIPSCAN == 0;
                let index = IndexOrder {
                    keys: usize::from(index.key_columns),
                    index: Some(&index),
                    table: Some(&table),
                };
                order.match_index(
                    context,
                    &info.clause,
                    candidate,
                    index,
                    (cursor, depth),
                    &mut matched,
                )?;
            }
        }
        if matched.order_distinct {
            matched.distinct_loops |= candidate.plan.mask_self;
            for (i, item) in order.terms.0.iter().enumerate() {
                if matched.satisfied & (1 << i) == 0 {
                    let usage = where_expr_usage_nn(context, &mut info.masks, &item.expr)?;
                    if usage & !matched.distinct_loops == 0
                        && (usage != 0 || expr_is_constant(&item.expr))
                    {
                        matched.satisfied |= 1 << i;
                    }
                }
            }
        }
    }
    Ok((matched.count(len), matched.reverse))
}

pub(crate) fn where_is_sorted(info: &WhereInfo) -> bool {
    debug_assert!(info.control.intersects(GROUP_OR_DISTINCT));
    debug_assert!(info.control.contains(WhereFlags::SORT_BY_GROUP));
    info.sorted
}

fn where_sorting_cost(
    info: &WhereInfo,
    columns: usize,
    mut rows: LogEst,
    order_terms: usize,
    sorted: usize,
) -> DbResult<LogEst> {
    let width = columns
        .checked_add(59)
        .ok_or_else(|| internal("invalid sort row width"))?
        / 30;
    let mut cost = rows.wrapping_add(log_est(width as u64));
    if sorted > 0 {
        let percent = (order_terms - sorted) * 100 / order_terms;
        cost = cost.wrapping_add(log_est(percent as u64) - 66);
    }
    if info.control.contains(WhereFlags::USE_LIMIT) {
        cost = cost.wrapping_add(if sorted == 0 { 10 } else { 16 });
        rows = rows.min(
            info.limit
                .ok_or_else(|| internal("WHERE sort is missing its LIMIT estimate"))?,
        );
    } else if info.control.contains(WhereFlags::WANT_DISTINCT) && rows > 10 {
        rows -= 10;
    }
    Ok(cost.wrapping_add(est_log(rows)))
}

fn compute_mx_choice(info: &mut WhereInfo, source: &SrcList, disabled: u64) -> usize {
    let count = info.levels.len();
    if count >= 4 && !info.star_done && Optimization::StarQuery.enabled(disabled) {
        info.star_done = true;
        let mut start = 0;
        let mut self_joins = 0;
        for (i, fact) in source.0.iter().take(count).enumerate() {
            let fact_bit = 1 << i;
            if fact.join.intersects(OUTER_OR_CROSS) {
                if i + 3 > count {
                    break;
                }
                while info
                    .loops
                    .get(start)
                    .is_some_and(|candidate| usize::from(candidate.plan.table) <= i)
                {
                    start += 1;
                }
            }
            let mut dimensions = 0;
            for candidate in &info.loops[start..] {
                let plan = &candidate.plan;
                let dimension = &source.0[usize::from(plan.table)];
                if dimension.join.intersects(OUTER_OR_CROSS) {
                    break;
                }
                if plan.prereq & fact_bit != 0 && plan.mask_self & (dimensions | self_joins) == 0 {
                    if fact.table.is_some() && fact.table == dimension.table {
                        self_joins |= fact_bit;
                    } else {
                        dimensions |= plan.mask_self;
                    }
                }
            }
            if dimensions.count_ones() < 3 {
                continue;
            }
            info.star_used = true;
            let mut fact_cost = LOGEST_MIN;
            for candidate in &info.loops[start..] {
                match usize::from(candidate.plan.table).cmp(&i) {
                    Ordering::Less => {}
                    Ordering::Equal => fact_cost = fact_cost.max(candidate.plan.run_cost),
                    Ordering::Greater => break,
                }
            }
            if fact_cost < LOGEST_MAX {
                fact_cost += 1;
            }
            for candidate in &mut info.loops[start..] {
                if dimensions & candidate.plan.mask_self != 0 && candidate.terms.is_empty() {
                    candidate.plan.run_cost = candidate.plan.run_cost.max(fact_cost);
                }
            }
        }
    }
    if info.star_used {
        18
    } else {
        12
    }
}

fn where_loop_is_no_better(
    context: &mut CompileContext<'_, '_, '_>,
    services: &impl WhereCodeServices,
    source: &SrcList,
    candidate: &WhereLoop,
    baseline: &WhereLoop,
) -> DbResult<bool> {
    if candidate.plan.flags & baseline.plan.flags & WHERE_INDEXED == 0 {
        return Ok(true);
    }
    let mut size = |candidate: &WhereLoop| {
        let WhereLoopDetail::Btree(btree) = &candidate.plan.detail else {
            return Err(internal("expected indexed WHERE loop"));
        };
        let id = btree
            .index
            .ok_or_else(|| internal("indexed WHERE loop has no index"))?;
        let table = from_item(source, &candidate.plan)?
            .table
            .ok_or_else(|| internal("indexed WHERE source has no table"))?;
        Ok(context
            .catalog_index(services.database_for_table(context, table)?, id)?
            .row_size_estimate)
    };
    Ok(size(candidate)? >= size(baseline)?)
}

fn path_buffer(width: usize, depth: usize) -> DbResult<Vec<WherePath>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(width)?;
    for _ in 0..width {
        let mut loops = Vec::new();
        loops.try_reserve_exact(depth)?;
        buffer.push(WherePath {
            loop_mask: 0,
            reverse_mask: 0,
            rows: 0,
            cost: 0,
            unsorted_cost: 0,
            ordered: 0,
            loops,
        });
    }
    Ok(buffer)
}

fn can_extend(path: &WherePath, plan: &WhereLoopPlan) -> bool {
    plan.prereq & !path.loop_mask == 0
        && plan.mask_self & path.loop_mask == 0
        && (plan.flags & WHERE_AUTO_INDEX == 0 || path.rows >= 3)
}

fn extend_cost(path: &WherePath, plan: &WhereLoopPlan) -> (LogEst, LogEst) {
    let mut run = plan.run_cost.wrapping_add(path.rows);
    if plan.setup_cost != 0 {
        run = log_est_add(plan.setup_cost, run);
    }
    (
        log_est_add(run, path.unsorted_cost),
        plan.output_rows.wrapping_add(path.rows),
    )
}

fn worst_path(paths: &[WherePath]) -> (usize, (LogEst, LogEst)) {
    // The source seeds the first slot's tie threshold with its row estimate.
    let mut worst = (0, (paths[0].cost, paths[0].rows));
    for (i, path) in paths.iter().enumerate().skip(1) {
        let score = (path.cost, path.unsorted_cost);
        if score > worst.1 {
            worst = (i, score);
        }
    }
    worst
}

pub(crate) fn where_path_solver(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    inputs: &WhereInputs<'_>,
    info: &mut WhereInfo,
    row_estimate: LogEst,
) -> DbResult<()> {
    let count = info.levels.len();
    if count > inputs.source.0.len() || count > BMS as usize {
        return Err(internal("invalid WHERE level count"));
    }
    let (query_loops, errors) =
        context.with_parse(|parse| Ok((parse.query_loop_estimate, parse.errors)))?;
    let width = match count {
        0 | 1 => 1,
        2 => 5,
        _ if errors != 0 => 1,
        _ => compute_mx_choice(
            info,
            inputs.source,
            context.connection().disabled_optimizations,
        ),
    };
    let order = inputs.order_by.filter(|_| row_estimate != 0);
    let order_terms = order.map_or(0, |order| order.0.len());
    let mut sort_cost = Vec::new();
    sort_cost.try_reserve_exact(order_terms)?;
    sort_cost.resize(order_terms, None);
    let mut from = path_buffer(width, count)?;
    let mut to = path_buffer(width, count)?;
    from[0].rows = query_loops.min(48);
    if order_terms != 0 {
        from[0].ordered = if count == 0 { order_terms as i8 } else { -1 };
    }
    let mut from_len = 1;
    for depth in 0..count {
        let mut to_len = 0;
        let mut worst = (0, (0, 0));
        for path in &from[..from_len] {
            for id in 0..info.loops.len() {
                let plan = &info.loops[id].plan;
                if !can_extend(path, plan) {
                    continue;
                }
                let (mut unsorted, rows) = extend_cost(path, plan);
                let mask = path.loop_mask | plan.mask_self;
                let (ordered, reverse) = match order {
                    Some(order) if path.ordered < 0 => where_path_satisfies_order_by(
                        context,
                        services,
                        inputs,
                        info,
                        PathOrder {
                            terms: order,
                            control: info.control,
                        },
                        &path.loops,
                        id,
                    )?,
                    _ => (path.ordered, path.reverse_mask),
                };
                let cost = if let Some(cache) = usize::try_from(ordered)
                    .ok()
                    .and_then(|i| sort_cost.get_mut(i))
                {
                    let sorting = if let Some(sorting) = *cache {
                        sorting
                    } else {
                        let columns = inputs
                            .select
                            .ok_or_else(|| internal("WHERE sort has no SELECT"))?
                            .result
                            .0
                            .len();
                        let sorting = where_sorting_cost(
                            info,
                            columns,
                            row_estimate,
                            order_terms,
                            ordered as usize,
                        )?;
                        *cache = Some(sorting);
                        sorting
                    };
                    log_est_add(unsorted, sorting).wrapping_add(3)
                } else {
                    let cost = unsorted;
                    unsorted = unsorted.wrapping_sub(2);
                    cost
                };

                let existing = to[..to_len].iter().position(|old| {
                    old.loop_mask == mask
                        && ((old.ordered < 0) == (ordered < 0) || depth + 1 == count)
                });
                let slot = if let Some(i) = existing {
                    let old = &to[i];
                    match (cost, rows, unsorted).cmp(&(old.cost, old.rows, old.unsorted_cost)) {
                        Ordering::Greater => continue,
                        Ordering::Equal
                            if where_loop_is_no_better(
                                context,
                                services,
                                inputs.source,
                                &info.loops[id],
                                &info.loops[old.loops[depth]],
                            )? =>
                        {
                            continue
                        }
                        _ => i,
                    }
                } else if to_len < width {
                    to_len += 1;
                    to_len - 1
                } else if (cost, unsorted) >= worst.1 {
                    continue;
                } else {
                    worst.0
                };
                let winner = &mut to[slot];
                winner.loop_mask = mask;
                winner.reverse_mask = reverse;
                winner.rows = rows;
                winner.cost = cost;
                winner.unsorted_cost = unsorted;
                winner.ordered = ordered;
                winner.loops.clear();
                winner.loops.extend_from_slice(&path.loops);
                winner.loops.push(id);
                if to_len == width {
                    worst = worst_path(&to);
                }
            }
        }
        if to_len == 0 {
            return Err(DbError::new(ResultCode::ERROR, "no query solution"));
        }
        mem::swap(&mut from, &mut to);
        from_len = to_len;
    }
    debug_assert_eq!(from_len, 1);
    let best = &from[0];
    for (level, &id) in info.levels.iter_mut().zip(&best.loops) {
        let plan = &info.loops[id].plan;
        level.selected_loop = Some(id);
        level.from = plan.table;
        level.table_cursor = Some(source_cursor(from_item(inputs.source, plan)?)?);
    }
    apply_path_order(context, services, inputs, info, best, row_estimate)?;
    info.output_rows = best.rows;
    Ok(())
}

fn apply_path_order(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    inputs: &WhereInputs<'_>,
    info: &mut WhereInfo,
    best: &WherePath,
    row_estimate: LogEst,
) -> DbResult<()> {
    let path = best.loops.split_last().map(|(&last, outer)| (last, outer));
    if info.control.contains(WhereFlags::WANT_DISTINCT)
        && !info.control.contains(WhereFlags::DISTINCT_BY)
        && info.distinct == DistinctMode::Noop
        && row_estimate != 0
    {
        let result = inputs
            .result
            .ok_or_else(|| internal("DISTINCT WHERE plan has no result set"))?;
        if let Some((last, outer)) = path {
            let (ordered, _) = where_path_satisfies_order_by(
                context,
                services,
                inputs,
                info,
                PathOrder {
                    terms: result,
                    control: WhereFlags::DISTINCT_BY,
                },
                outer,
                last,
            )?;
            if usize::try_from(ordered) == Ok(result.0.len()) {
                info.distinct = DistinctMode::Ordered;
            }
        } else {
            info.distinct = DistinctMode::Ordered;
        }
    }
    info.ordered_inner_loop = false;
    let Some(order) = inputs.order_by else {
        return Ok(());
    };
    info.order_satisfied = best.ordered;
    if info.control.contains(WhereFlags::DISTINCT_BY) {
        if usize::try_from(best.ordered) == Ok(order.0.len()) {
            info.distinct = DistinctMode::Ordered;
        }
    } else {
        info.reverse_mask = best.reverse_mask;
        if info.order_satisfied <= 0 {
            info.order_satisfied = 0;
            if let Some((last, outer)) = path {
                let flags = info.loops[last].plan.flags;
                if flags & WHERE_ONEROW == 0
                    && flags & (WHERE_IPK | WHERE_COLUMN_IN) != (WHERE_IPK | WHERE_COLUMN_IN)
                {
                    let (ordered, reverse) = where_path_satisfies_order_by(
                        context,
                        services,
                        inputs,
                        info,
                        PathOrder {
                            terms: order,
                            control: WhereFlags::ORDER_BY_LIMIT,
                        },
                        outer,
                        last,
                    )?;
                    if usize::try_from(ordered) == Ok(order.0.len()) {
                        info.ordered_inner_loop = true;
                        info.reverse_mask = reverse;
                    }
                }
            }
        } else if path.is_some() && info.order_satisfied == 1 && info.control.intersects(MIN_MAX) {
            info.ordered_inner_loop = true;
        }
    }
    if let Some((last, outer)) = path.filter(|_| {
        info.control.contains(WhereFlags::SORT_BY_GROUP)
            && usize::try_from(info.order_satisfied) == Ok(order.0.len())
    }) {
        let (ordered, reverse) = where_path_satisfies_order_by(
            context,
            services,
            inputs,
            info,
            PathOrder {
                terms: order,
                control: WhereFlags::ORDER_BY_NORMAL,
            },
            outer,
            last,
        )?;
        if usize::try_from(ordered) == Ok(order.0.len()) {
            info.sorted = true;
            info.reverse_mask = reverse;
        }
    }
    Ok(())
}

pub(crate) fn where_interstage_heuristic(info: &mut WhereInfo) {
    for level in &info.levels {
        let Some(chosen) = level.selected_loop.and_then(|id| info.loops.get(id)) else {
            break;
        };
        let flags = chosen.plan.flags;
        if flags & WHERE_VIRTUALTABLE != 0 {
            if chosen.terms.is_empty() {
                break;
            }
            continue;
        }
        if flags & (WHERE_COLUMN_EQ | WHERE_COLUMN_NULL | WHERE_COLUMN_IN) == 0 {
            break;
        }
        let table = chosen.plan.table;
        for candidate in &mut info.loops {
            if candidate.plan.table == table
                && candidate.plan.flags & (WHERE_CONSTRAINT | WHERE_AUTO_INDEX) == 0
            {
                candidate.plan.prereq = Bitmask::MAX;
            }
        }
    }
}

fn shortcut_term(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    clause: &WhereClause,
    cursor: CursorId,
    column: i16,
    operators: u16,
    index: Option<&Index>,
) -> DbResult<Option<WhereTermRef>> {
    let mut scan = where_scan_init(
        context,
        services,
        clause,
        &[],
        (cursor, column),
        u32::from(operators),
        index,
    )?;
    while let Some(reference) = scan.where_scan_next(context, services)? {
        if path_term(clause, Some(reference))?.prereq_right == 0 {
            return Ok(Some(reference));
        }
    }
    Ok(None)
}

pub(crate) fn where_short_cut(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    inputs: &WhereInputs<'_>,
    info: &mut WhereInfo,
) -> DbResult<bool> {
    if info.levels.len() != 1 || info.control.contains(WhereFlags::OR_SUBCLAUSE) {
        return Ok(false);
    }
    let source = inputs
        .source
        .0
        .first()
        .ok_or_else(|| internal("WHERE shortcut has no FROM term"))?;
    if source.not_indexed || matches!(source.arguments, SourceArguments::IndexedBy { .. }) {
        return Ok(false);
    }
    let table_id = source
        .table
        .ok_or_else(|| internal("WHERE shortcut has no table"))?;
    if CompileContext::is_transient_table_id(table_id) {
        return Ok(false);
    }
    let db = services.database_for_table(context, table_id)?;
    let table = context.catalog_table_owned(db, table_id)?;
    if table.is_virtual {
        return Ok(false);
    }
    let cursor = source_cursor(source)?;
    let mut candidate = WhereLoop::default();
    let mut btree = WhereBtreeLoop::default();
    let mut transitive = false;
    if let Some(term) = shortcut_term(
        context,
        services,
        &info.clause,
        cursor,
        XN_ROWID,
        WO_EQ | WO_IS,
        None,
    )? {
        transitive = info.clause.terms[term.term].left_cursor != Some(cursor)
            || info.clause.terms[term.term].left_column() != Some(XN_ROWID);
        candidate.terms.try_reserve_exact(1)?;
        candidate.terms.push(Some(term));
        candidate.plan.flags = WHERE_COLUMN_EQ | WHERE_IPK | WHERE_ONEROW;
        candidate.plan.run_cost = 33;
        btree.equalities = 1;
    } else {
        for id in table.indexes.iter().copied() {
            let index = context.catalog_index_owned(db, id)?;
            // SQLite's inline WhereLoop term array has room for three constraints.
            if !index.is_unique() || index.predicate.is_some() || index.key_columns > 3 {
                continue;
            }
            let mask = WO_EQ | if index.unique_not_null { WO_IS } else { 0 };
            let mut selected = [None; 3];
            let mut found = 0;
            for (position, slot) in selected
                .iter_mut()
                .take(usize::from(index.key_columns))
                .enumerate()
            {
                let Some(term) = shortcut_term(
                    context,
                    services,
                    &info.clause,
                    cursor,
                    position as i16,
                    mask,
                    Some(&index),
                )?
                else {
                    break;
                };
                *slot = Some(term);
                found += 1;
            }
            if found != usize::from(index.key_columns) {
                continue;
            }
            if let Some(last) = found.checked_sub(1) {
                let term = path_term(&info.clause, selected[last])?;
                let column = match index.columns[last] {
                    IndexedColumn::Column(col) if Some(col) != table.integer_primary_key_column => {
                        col as i16
                    }
                    IndexedColumn::Column(_) | IndexedColumn::Rowid => XN_ROWID,
                    IndexedColumn::Expression => core::sqliteint::XN_EXPR,
                };
                transitive = term.left_cursor != Some(cursor) || term.left_column() != Some(column);
            }
            candidate.terms.try_reserve_exact(found)?;
            candidate.terms.extend_from_slice(&selected[..found]);
            candidate.plan.flags = WHERE_COLUMN_EQ | WHERE_ONEROW | WHERE_INDEXED;
            if index.covering || source.col_used & index.not_indexed_columns == 0 {
                candidate.plan.flags |= WHERE_IDX_ONLY;
            }
            candidate.plan.run_cost = 39;
            btree.equalities = index.key_columns;
            btree.index = Some(id);
            break;
        }
    }
    if candidate.plan.flags == 0 {
        return Ok(false);
    }
    if transitive {
        candidate.plan.flags |= WHERE_TRANSCONS;
    }
    candidate.plan.detail = WhereLoopDetail::Btree(btree);
    candidate.plan.output_rows = 1;
    candidate.plan.mask_self = 1;
    info.loops.try_reserve(1)?;
    let id = info.loops.len();
    info.loops.push(candidate);
    info.levels[0].selected_loop = Some(id);
    info.levels[0].table_cursor = Some(cursor);
    info.levels[0].from = 0;
    info.output_rows = 1;
    if let Some(order) = inputs.order_by {
        info.order_satisfied = order.0.len() as i8;
    }
    if info.control.contains(WhereFlags::WANT_DISTINCT) {
        info.distinct = DistinctMode::Unique;
    }
    Ok(true)
}

fn expr_subtree_matches(expr: &Expr, predicate: fn(&Expr) -> bool) -> bool {
    fn list_matches(list: &ExprList, predicate: fn(&Expr) -> bool) -> bool {
        list.0
            .iter()
            .all(|item| expr_subtree_matches(&item.expr, predicate))
    }
    let mut expr = expr;
    loop {
        if !predicate(expr) {
            return false;
        }
        if expr
            .flags
            .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
        {
            return true;
        }
        if expr
            .left
            .as_deref()
            .is_some_and(|left| !expr_subtree_matches(left, predicate))
        {
            return false;
        }
        if let Some(right) = &expr.right {
            expr = right;
            continue;
        }
        match &expr.arguments {
            ExprArguments::Select(_) => return false,
            ExprArguments::List(list) if !list_matches(list, predicate) => return false,
            _ => {}
        }
        if let ExprDetail::Window(window) = &expr.detail {
            return list_matches(&window.order_by, predicate)
                && list_matches(&window.partition, predicate)
                && window
                    .filter
                    .as_deref()
                    .is_none_or(|expr| expr_subtree_matches(expr, predicate))
                && [&window.start, &window.end]
                    .into_iter()
                    .all(|bound| match bound {
                        FrameBound::Preceding(expr) | FrameBound::Following(expr) => {
                            expr_subtree_matches(expr, predicate)
                        }
                        FrameBound::Unbounded | FrameBound::Current => true,
                    });
        }
        return true;
    }
}

fn expr_node_is_deterministic(expr: &Expr) -> bool {
    expr.op != ExprOp::Token(TK_FUNCTION) || expr.flags.contains(ExprFlags::CONST_FUNC)
}

pub(crate) fn expr_is_deterministic(expr: &Expr) -> bool {
    // The SELECT-fail callback rejects the subquery node without walking its body.
    expr_subtree_matches(expr, expr_node_is_deterministic)
}

fn expr_is_constant(expr: &Expr) -> bool {
    expr_subtree_matches(expr, |expr| match expr.op {
        ExprOp::Column | ExprOp::Token(TK_COLUMN | TK_AGG_COLUMN | TK_AGG_FUNCTION) => {
            expr.flags.contains(ExprFlags::FIXED_COL)
        }
        ExprOp::Register
        | ExprOp::Raise(_)
        | ExprOp::Token(TK_REGISTER | TK_DOT | TK_IF_NULL_ROW) => false,
        ExprOp::Token(TK_ID) => matches!(&expr.literal, ExprLiteral::Token(name)
            if name.eq_ignore_ascii_case(b"true") || name.eq_ignore_ascii_case(b"false")),
        ExprOp::Token(TK_FUNCTION) => {
            expr_node_is_deterministic(expr) && !expr.flags.contains(ExprFlags::WIN_FUNC)
        }
        _ => true,
    })
}

fn omit_unused_left_joins(
    info: &mut WhereInfo,
    source: &SrcList,
    tab_used: Bitmask,
    mut not_ready: Bitmask,
) -> DbResult<Bitmask> {
    let has_right_join = source
        .0
        .first()
        .is_some_and(|item| item.join.contains(JoinType::LEFT_OF_RIGHT_JOIN));
    for level in (1..info.levels.len()).rev() {
        let id = info.levels[level]
            .selected_loop
            .ok_or_else(|| internal("missing selected WHERE loop"))?;
        let plan = &info.loops[id].plan;
        let source = from_item(source, plan)?;
        if source.join.0 & (JoinType::LEFT.0 | JoinType::RIGHT.0) != JoinType::LEFT.0
            || (!info.control.contains(WhereFlags::WANT_DISTINCT) && plan.flags & WHERE_ONEROW == 0)
            || tab_used & plan.mask_self != 0
        {
            continue;
        }
        let origin = ExprOrigin::Join(source_cursor(source)?);
        if info.clause.terms.iter().any(|term| {
            let own_join = term.expr.origin == origin;
            (term.prereq_all & plan.mask_self != 0
                && (!own_join || !term.expr.flags.contains(ExprFlags::OUTER_ON)))
                || (has_right_join && own_join && term.expr.flags.contains(ExprFlags::INNER_ON))
        }) {
            continue;
        }
        let lower = prefix_mask(level);
        info.reverse_mask = (lower & info.reverse_mask) | ((info.reverse_mask >> 1) & !lower);
        not_ready &= !plan.mask_self;
        for term in &mut info.clause.terms {
            if term.prereq_all & plan.mask_self != 0 {
                term.flags |= TERM_CODED;
                term.prereq_all = 0;
            }
        }
        info.levels.remove(level);
    }
    Ok(not_ready)
}

pub(crate) fn where_omit_noop_join(
    context: &mut CompileContext<'_, '_, '_>,
    inputs: &WhereInputs<'_>,
    info: &mut WhereInfo,
    not_ready: Bitmask,
) -> DbResult<Bitmask> {
    let result = inputs
        .result
        .ok_or_else(|| internal("join omission requires a result list"))?;
    let mut used = where_expr_list_usage(context, &mut info.masks, Some(result))?;
    used |= where_expr_list_usage(context, &mut info.masks, inputs.order_by)?;
    omit_unused_left_joins(info, inputs.source, used, not_ready)
}

pub(crate) fn where_check_if_bloom_filter_is_useful(
    context: &mut CompileContext<'_, '_, '_>,
    services: &impl WhereCodeServices,
    source: &SrcList,
    info: &mut WhereInfo,
) -> DbResult<()> {
    let mut probes: LogEst = 0;
    for (depth, level) in info.levels.iter().enumerate() {
        let id = level
            .selected_loop
            .ok_or_else(|| internal("missing selected WHERE loop"))?;
        let candidate = &mut info.loops[id];
        let item = from_item(source, &candidate.plan)?;
        let table = item
            .table
            .ok_or_else(|| internal("WHERE source has no table"))?;
        if CompileContext::is_transient_table_id(table) {
            break;
        }
        let db = services.database_for_table(context, table)?;
        let descriptor = context.catalog_table(db, table)?;
        if !descriptor.flags.contains(TableFlags::HAS_STAT1) {
            break;
        }
        let rows = descriptor.row_estimate;
        context.mark_table_for_reanalysis(db, table)?;
        let required = WHERE_SELFCULL | WHERE_COLUMN_EQ;
        if depth > 0 && candidate.plan.flags & required == required && probes > rows {
            let index = match &candidate.plan.detail {
                WhereLoopDetail::Btree(btree) => btree
                    .index
                    .map(|id| context.catalog_index(db, id))
                    .transpose()?,
                WhereLoopDetail::Virtual(_) => None,
            };
            if where_loop_bloomable(candidate, index) {
                candidate.plan.flags |= WHERE_BLOOMFILTER;
                candidate.plan.flags &= !WHERE_IDX_ONLY;
            }
        }
        probes = probes.wrapping_add(candidate.plan.output_rows);
    }
    Ok(())
}

pub(crate) fn where_add_indexed_expr(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    index: &Index,
    index_cursor: CursorId,
    source: &SrcItem,
) -> DbResult<()> {
    let table_cursor = source_cursor(source)?;
    let db = services.database_for_table(context, index.table)?;
    for (i, indexed) in index.columns.iter().enumerate() {
        let expr = match *indexed {
            IndexedColumn::Rowid => continue,
            IndexedColumn::Expression => {
                let expr = &index
                    .expressions
                    .0
                    .get(i)
                    .ok_or_else(|| internal("missing index expression"))?
                    .expr;
                if expr_is_constant(expr) {
                    continue;
                }
                services.duplicate_expr(expr)?
            }
            IndexedColumn::Column(column) => {
                let table = context.catalog_table(db, index.table)?;
                let col = table
                    .columns
                    .get(usize::from(column))
                    .ok_or_else(|| internal("index column out of range"))?;
                if !col.flags.contains(ColumnFlags::VIRTUAL) {
                    continue;
                }
                let TableKind::Ordinary { defaults, .. } = &table.kind else {
                    return Err(internal("virtual generated column has no ordinary table"));
                };
                let generator = col
                    .default_index
                    .and_then(|slot| defaults.0.get(usize::from(slot.get() - 1)))
                    .ok_or_else(|| internal("virtual generated column has no expression"))?;
                let col_affinity = col.affinity;
                let expr = services.duplicate_expr(&generator.expr)?;
                let expression_affinity = services.expr_affinity(context, &expr)?;
                if (col_affinity == Affinity::Real) != (expression_affinity == Affinity::Real) {
                    continue;
                }
                let inner = context.with_collations(|_, collations| {
                    Ok(collations.expr_skip_collate_and_likely(&expr))
                })?;
                if inner.op == ExprOp::Token(TK_CAST)
                    && services.expr_affinity(context, inner)? == Affinity::Numeric
                {
                    continue;
                }
                expr
            }
        };
        if expr_is_constant(&expr) {
            continue;
        }
        let entry = IndexedExpr {
            expr,
            table_cursor,
            index_cursor,
            index_column: i32::try_from(i)
                .map_err(|_| internal("index expression column out of range"))?,
            affinity: *index
                .affinities
                .get(i)
                .ok_or_else(|| internal("missing expression index affinity"))?,
            maybe_null_row: source.join.intersects(NULLABLE_JOIN),
        };
        context.with_parse(|parse| {
            parse.indexed_exprs.try_reserve(1)?;
            parse.indexed_exprs.insert(0, entry);
            Ok(())
        })?;
    }
    Ok(())
}

pub(crate) fn where_reverse_scan_order<'a>(
    info: &mut WhereInfo,
    source: &SrcList,
    mut cte_use: impl FnMut(CteUseId) -> DbResult<&'a CteUse>,
) -> DbResult<()> {
    if source.0.len() > BMS as usize {
        return Err(internal("invalid WHERE source count"));
    }
    for (i, item) in source.0.iter().enumerate() {
        let ordered_cte =
            if let (Some(id), SourceBinding::Subquery(subquery)) = (item.cte_use, &item.binding) {
                cte_use(id)?.materialization == Materialization::Yes
                    && !subquery.select.order_by.0.is_empty()
            } else {
                false
            };
        if !ordered_cte {
            info.reverse_mask |= 1 << i;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::emit::tests::{prepare, Host, Services, INDEX, TABLE};
    use super::*;
    use core::sqliteint::{ExprListItem, ExprNameKind, OnePass, Pc, Select, Subquery, TableId};
    use syntax::parse::{TK_COLLATE, TK_INTEGER, TK_SELECT};
    use vm::Operand;

    fn info(levels: usize) -> WhereInfo {
        WhereInfo {
            one_pass_cursors: [None; 2],
            continue_target: Operand::Int(0),
            break_target: Operand::Int(0),
            saved_query_loop: 0,
            control: WhereFlags::default(),
            limit: None,
            order_satisfied: 0,
            one_pass: OnePass::Off,
            distinct: DistinctMode::Noop,
            deferred_seek: false,
            untested_terms: false,
            ordered_inner_loop: false,
            sorted: false,
            star_done: false,
            star_used: false,
            output_rows: 0,
            top: Pc(0),
            end_where: None,
            loops: Vec::new(),
            reverse_mask: 0,
            clause: WhereClause::default(),
            masks: WhereMaskSet::default(),
            levels: (0..levels).map(|_| WhereLevel::default()).collect(),
        }
    }

    fn expr(token: u8) -> Expr {
        Expr::new(ExprOp::Token(token), ExprOrigin::Offset(0))
    }

    fn order_item(column: i16, result_column: u16, sort_flags: SortFlags) -> ExprListItem {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.table_or_register = 42;
        expr.column_or_variable = column;
        ExprListItem {
            expr,
            name: None,
            name_kind: ExprNameKind::Name,
            sort_flags,
            done: false,
            reusable: false,
            sorter_ref: false,
            explicit_nulls_order: false,
            used: false,
            using_term: false,
            star_name: false,
            no_expand: false,
            reference: ExprListRef::OrderBy {
                result_column,
                alias: 0,
            },
        }
    }

    fn candidate(table: u8, flags: u32, cost: LogEst, prereq: Bitmask) -> WhereLoop {
        WhereLoop {
            plan: WhereLoopPlan {
                table,
                mask_self: 1 << table,
                prereq,
                flags,
                run_cost: cost,
                ..WhereLoopPlan::default()
            },
            terms: if flags & WHERE_COLUMN_EQ != 0 {
                vec![Some(WhereTermRef {
                    outer_depth: 0,
                    term: 0,
                })]
            } else {
                Vec::new()
            },
        }
    }

    #[test]
    fn two_solver_passes_choose_a_reversed_index_with_a_sortable_suffix() {
        let mut host = Host::new();
        host.index.columns = vec![
            IndexedColumn::Column(0),
            IndexedColumn::Column(1),
            IndexedColumn::Rowid,
        ];
        host.index.key_columns = 2;
        host.index.sort_orders = vec![SortFlags::default(); 3];
        host.index.collations = (0..3).map(|_| KeyCollation::IntrinsicBinary).collect();
        prepare(&mut host, |context| {
            let source = SrcList(vec![SrcItem {
                table: Some(TABLE),
                cursor: Some(CursorId(42)),
                ..SrcItem::default()
            }]);
            let order = ExprList(vec![
                order_item(0, 1, SortFlags::DESC),
                order_item(1, 2, SortFlags::default()),
            ]);
            let select = Select {
                result: ExprList(vec![
                    order_item(0, 0, SortFlags::default()),
                    order_item(1, 0, SortFlags::default()),
                ]),
                ..Select::default()
            };
            let inputs = WhereInputs {
                source: &source,
                order_by: Some(&order),
                result: Some(&select.result),
                select: Some(&select),
            };
            let mut info = info(1);
            info.control = WhereFlags::ORDER_BY_NORMAL.union(WhereFlags::USE_LIMIT);
            info.limit = Some(log_est(4));
            info.masks = WhereMaskSet::from_sources(&source)?;
            let mut table_scan = candidate(0, WHERE_IPK, 100, 0);
            table_scan.plan.output_rows = 100;
            table_scan.plan.detail = WhereLoopDetail::Btree(WhereBtreeLoop::default());
            let mut index_scan = candidate(0, WHERE_INDEXED, 101, 0);
            index_scan.plan.output_rows = 100;
            index_scan.plan.sort_index = 1;
            index_scan.plan.detail = WhereLoopDetail::Btree(WhereBtreeLoop {
                index: Some(INDEX),
                ..WhereBtreeLoop::default()
            });
            info.loops = vec![table_scan, index_scan];
            where_path_solver(context, &mut Services, &inputs, &mut info, 0)?;
            assert_eq!(info.levels[0].selected_loop, Some(0));
            where_interstage_heuristic(&mut info);
            let rows = info.output_rows + 1;
            where_path_solver(context, &mut Services, &inputs, &mut info, rows)?;
            assert_eq!(info.levels[0].selected_loop, Some(1));
            assert_eq!(info.reverse_mask, 1);
            assert_eq!(info.order_satisfied, 1);
            assert!(!info.ordered_inner_loop);
            Ok(())
        })
        .unwrap();
    }

    fn sources(joins: &[JoinType]) -> SrcList {
        SrcList(
            joins
                .iter()
                .enumerate()
                .map(|(i, &join)| SrcItem {
                    cursor: Some(CursorId(i as u32)),
                    table: Some(TableId(i as u32)),
                    join,
                    ..SrcItem::default()
                })
                .collect(),
        )
    }

    #[test]
    fn subquery_order_requires_one_direction_and_leaves_a_sortable_suffix() {
        let mut order = ExprList(vec![
            order_item(0, 0, SortFlags::DESC),
            order_item(1, 0, SortFlags::default()),
        ]);
        let inner = ExprList(vec![
            order_item(0, 1, SortFlags::default()),
            order_item(1, 2, SortFlags::default()),
        ]);
        let apply = |order: &ExprList, coroutine| {
            let mut matched = OrderMatch::new();
            let found = where_path_match_subquery_ob(
                &PathOrder {
                    terms: order,
                    control: WhereFlags::ORDER_BY_NORMAL,
                },
                &inner,
                (CursorId(42), 2),
                coroutine,
                &mut matched,
                |_, _| Ok(true),
            )
            .unwrap();
            (found, matched.satisfied, matched.reverse)
        };
        assert_eq!(apply(&order, false), (true, 1, 4));
        assert_eq!(apply(&order, true), (false, 0, 0));
        order.0[1].sort_flags = SortFlags::DESC;
        assert_eq!(apply(&order, false), (true, 3, 4));
        order.0[0].sort_flags.insert(SortFlags::BIG_NULL);
        assert_eq!(apply(&order, false), (false, 0, 0));
        order.0[0].sort_flags = SortFlags::DESC;
        order.0[0].expr = expr(TK_COLLATE);
        assert_eq!(apply(&order, false), (false, 0, 0));
    }

    #[test]
    fn ordered_prefix_does_not_count_terms_after_a_gap() {
        let mut matched = OrderMatch::new();
        matched.satisfied = 0b101;
        assert_eq!(matched.count(3), -1);
        matched.order_distinct = false;
        assert_eq!(matched.count(3), 1);
        matched.satisfied = prefix_mask(63);
        assert_eq!(matched.count(63), 63);
    }

    #[test]
    fn sort_cost_scales_with_prefix_limit_and_distinct() {
        let mut info = info(0);
        assert_eq!(where_sorting_cost(&info, 1, 100, 4, 0).unwrap(), 143);
        assert_eq!(where_sorting_cost(&info, 1, 100, 4, 2).unwrap(), 133);
        info.control = WhereFlags::WANT_DISTINCT;
        assert_eq!(where_sorting_cost(&info, 1, 100, 4, 0).unwrap(), 142);
        info.control.insert(WhereFlags::USE_LIMIT);
        assert!(where_sorting_cost(&info, 1, 100, 4, 2).is_err());
        info.limit = Some(10);
        assert_eq!(where_sorting_cost(&info, 1, 100, 4, 2).unwrap(), 116);
    }

    #[test]
    fn path_extension_charges_setup_once_and_rejects_unready_automatic_indexes() {
        let mut paths = path_buffer(1, 2).unwrap();
        let path = &mut paths[0];
        let mut index = candidate(1, WHERE_AUTO_INDEX, 40, 1).plan;
        index.setup_cost = 50;
        index.output_rows = 10;

        assert!(!can_extend(path, &index));
        path.loop_mask = 1;
        path.rows = 2;
        assert!(!can_extend(path, &index));
        path.rows = 3;
        assert!(can_extend(path, &index));

        path.rows = 30;
        path.unsorted_cost = 60;
        assert_eq!(extend_cost(path, &index), (78, 40));
        path.loop_mask = 3;
        assert!(!can_extend(path, &index));
    }

    #[test]
    fn star_query_raises_only_dimension_scan_cost_and_respects_join_barriers() {
        let mut source = sources(&[JoinType::INNER; 4]);
        let build = || {
            let mut info = info(4);
            info.loops.push(candidate(0, WHERE_IPK, 100, 0));
            for i in 1..4 {
                info.loops.push(candidate(i, WHERE_IPK, 40, 0));
                info.loops.push(candidate(i, WHERE_COLUMN_EQ, 20, 1));
            }
            info
        };
        let mut star = build();
        assert_eq!(compute_mx_choice(&mut star, &source, 0), 18);
        assert_eq!(star.loops[1].plan.run_cost, 101);
        assert_eq!(star.loops[2].plan.run_cost, 20);
        star.loops[1].plan.run_cost = 40;
        assert_eq!(compute_mx_choice(&mut star, &source, 0), 18);
        assert_eq!(star.loops[1].plan.run_cost, 40);
        assert_eq!(
            compute_mx_choice(&mut build(), &source, Optimization::StarQuery.mask()),
            12
        );
        source.0[2].join = JoinType::CROSS;
        assert_eq!(compute_mx_choice(&mut build(), &source, 0), 12);
    }

    #[test]
    fn interstage_disables_only_scans_before_the_first_chosen_full_scan() {
        let mut info = info(3);
        info.loops = vec![
            candidate(0, WHERE_COLUMN_EQ, 30, 0),
            candidate(0, WHERE_IPK, 40, 0),
            candidate(0, WHERE_AUTO_INDEX, 40, 0),
            candidate(1, WHERE_IPK, 40, 0),
            candidate(2, WHERE_COLUMN_EQ, 30, 0),
            candidate(2, WHERE_IPK, 40, 0),
        ];
        for (level, id) in info.levels.iter_mut().zip([0, 3, 4]) {
            level.selected_loop = Some(id);
        }
        where_interstage_heuristic(&mut info);
        assert_eq!(info.loops[1].plan.prereq, Bitmask::MAX);
        assert_eq!(info.loops[2].plan.prereq, 0);
        assert_eq!(info.loops[5].plan.prereq, 0);
    }

    #[test]
    fn omitting_left_join_reindexes_reverse_bits_and_codes_only_its_on_terms() {
        let source = sources(&[JoinType::INNER, JoinType::LEFT, JoinType::LEFT]);
        let mut info = info(3);
        info.reverse_mask = 0b101;
        for i in 0..3 {
            info.loops.push(candidate(i, WHERE_ONEROW, 20, 0));
            info.levels[usize::from(i)].selected_loop = Some(usize::from(i));
        }
        let mut on = expr(TK_INTEGER);
        on.origin = ExprOrigin::Join(CursorId(1));
        on.flags.insert(ExprFlags::OUTER_ON);
        info.clause.terms.push(WhereTerm {
            expr: Rc::new(on),
            predicate_id: None,
            truth_prob: 0,
            flags: 0,
            operator: 0,
            children: 0,
            match_op: 0,
            parent: None,
            left_cursor: None,
            detail: WhereTermDetail::Column {
                column: 0,
                field: 0,
            },
            prereq_right: 0,
            prereq_all: 0b011,
        });
        assert_eq!(
            omit_unused_left_joins(&mut info, &source, 0b100, 0b111).unwrap(),
            0b101
        );
        assert_eq!(info.levels[1].selected_loop, Some(2));
        assert_eq!(info.reverse_mask, 0b11);
        assert_eq!(info.clause.terms[0].flags & TERM_CODED, TERM_CODED);
        assert_eq!(info.clause.terms[0].prereq_all, 0);
    }

    #[test]
    fn expression_hoisting_rejects_volatile_calls_and_does_not_walk_subqueries() {
        let mut function = expr(TK_FUNCTION);
        function.flags.insert(ExprFlags::CONST_FUNC);
        assert!(expr_is_deterministic(&function));
        function.left = Some(Box::new(expr(TK_FUNCTION)));
        assert!(!expr_is_deterministic(&function));
        let mut subquery = expr(TK_SELECT);
        subquery.arguments = ExprArguments::Select(Box::default());
        assert!(!expr_is_deterministic(&subquery));
        assert!(!expr_is_constant(&subquery));
    }

    #[test]
    fn reverse_unordered_scan_preserves_only_explicitly_materialized_ordered_ctes() {
        let mut source = sources(&[JoinType::INNER; 3]);
        for (i, item) in source.0.iter_mut().take(2).enumerate() {
            item.cte_use = Some(CteUseId(i as u32));
            item.binding = SourceBinding::Subquery(Subquery {
                select: Box::new(Select {
                    order_by: ExprList(vec![order_item(0, 1, SortFlags::default())]),
                    ..Select::default()
                }),
                materialize_entry: None,
                return_register: None,
                result_register: None,
            });
        }
        let ctes = [
            CteUse {
                materialization: Materialization::Yes,
                ..CteUse::default()
            },
            CteUse {
                materialization: Materialization::Any,
                ..CteUse::default()
            },
        ];
        let mut info = info(3);
        where_reverse_scan_order(&mut info, &source, |id| Ok(&ctes[id.0 as usize])).unwrap();
        assert_eq!(info.reverse_mask, 0b110);
    }
}
