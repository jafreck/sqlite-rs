//! Candidate scan enumeration. Loop term references remain relative to the
//! clause being planned; OR-arm candidates contribute costs, not borrowed plans.

use std::{mem, num::NonZeroU32, ops::Range, rc::Rc};

use core::global::SQLITE3_CONFIG;
use core::sqliteint::{
    Affinity, Bitmask, CollationHost, ConflictAction, ConnectionFlags, CursorId, DbError, DbId,
    DbResult, Expr, ExprArguments, ExprDetail, ExprFlags, ExprList, ExprLiteral, ExprOp,
    ExprOrigin, FrameBound, Index, IndexId, IndexKind, IndexedColumn, IndexedExpr, JoinType,
    KeyCollation, LogEst, Optimization, Parse, ResultCode, Select, SelectFlags, SortFlags,
    SourceArguments, SourceBinding, SrcItem, TableFlags, TableId, VirtualTableId, WalkControl,
    WhereFlags, Window, TOPBIT, XN_EXPR, XN_ROWID,
};
use core::util::{log_est, log_est_add, log_est_from_double};
use core::vdbemem::{ValueEnvironment, ValueRef, ValueSettings};
use syntax::parse::{
    TK_AGG_COLUMN, TK_AGG_FUNCTION, TK_AND, TK_CAST, TK_COLLATE, TK_COLUMN, TK_DOT, TK_EQ,
    TK_EXISTS, TK_FUNCTION, TK_ID, TK_IF_NULL_ROW, TK_IN, TK_INTEGER, TK_IS, TK_REGISTER,
    TK_SELECT, TK_SELECT_COLUMN, TK_STRING, TK_UMINUS, TK_UPLUS, TK_VARIABLE, TK_VECTOR,
};

use crate::expr::ast_affinity::{
    comparison_collation_for_transient_table, expr_vector_size, original_opcode,
};
use crate::expr::emit::ExprEmitServices;
use crate::expr::matching_aggregates::{
    expr_compare, expr_compare_skip, expr_covered_by_index, expr_implies_expr, ExprComparison,
};
use crate::host::{
    CompileHost, VtabConstraint, VtabConstraintUse, VtabDistinct, VtabOrderTerm, VtabPlan,
    VtabPlanRequest,
};
use crate::spine::CompileContext;
use crate::whereexpr::{expr_is_like_operator, WherePredicateOccurrences};
use crate::whereint::{
    PlanningTable, WhereBtreeLoop, WhereClause, WhereInfo, WhereInputs, WhereLoop, WhereLoopDetail,
    WhereLoopPlan, WhereMaskSet, WhereOrCost, WhereOrSet, WhereTerm, WhereTermDetail, WhereTermRef,
    WhereVtabLoop, SQLITE_BLDF1_INDEXED, SQLITE_BLDF1_UNIQUE, SQLITE_QUERY_PLANNER_LIMIT,
    SQLITE_QUERY_PLANNER_LIMIT_INCR, TERM_HEURTRUTH, TERM_LIKEOPT, TERM_SLICE, TERM_VIRTUAL,
    TERM_VNULL, WHERE_AUTO_INDEX, WHERE_BTM_LIMIT, WHERE_COLUMN_EQ, WHERE_COLUMN_IN,
    WHERE_COLUMN_NULL, WHERE_COLUMN_RANGE, WHERE_COROUTINE, WHERE_EXPRIDX, WHERE_IDX_ONLY,
    WHERE_INDEXED, WHERE_IN_SEEKSCAN, WHERE_IPK, WHERE_MULTI_OR, WHERE_ONEROW, WHERE_SELFCULL,
    WHERE_SKIPSCAN, WHERE_TOP_LIMIT, WHERE_TRANSCONS, WHERE_UNQ_WANTED, WHERE_VIRTUALTABLE, WO_AND,
    WO_AUX, WO_EQ, WO_EQUIV, WO_GE, WO_GT, WO_IN, WO_IS, WO_ISNULL, WO_LE, WO_LT, WO_OR,
};

use super::terms_stats::{
    constraint_compatible_with_outer_join, where_or_insert, where_range_scan_est,
    where_scan_equiv_coll_ok,
};

const OUTER_OPERAND: JoinType = JoinType::LEFT
    .union(JoinType::LEFT_OF_RIGHT_JOIN)
    .union(JoinType::RIGHT);
const OUTER_OR_CROSS: JoinType = JoinType::OUTER.union(JoinType::CROSS);
const RANGE_OPS: u16 = WO_GT | WO_GE | WO_LT | WO_LE;
const INDEX_CONSTRAINT_ISNULL: u8 = 71;
const INDEX_CONSTRAINT_IS: u8 = 72;
const INDEX_CONSTRAINT_LIMIT: u8 = 73;
const INDEX_CONSTRAINT_OFFSET: u8 = 74;
const INDEX_CONSTRAINT_LIKE: u8 = 65;
const BINARY: &[u8] = b"BINARY";

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn source_cursor(source: &SrcItem) -> DbResult<CursorId> {
    source
        .cursor
        .ok_or_else(|| internal("WHERE source has no cursor"))
}

fn opcode(expr: &Expr) -> u8 {
    match expr.op {
        ExprOp::Token(op) => op,
        ExprOp::Column => TK_COLUMN,
        ExprOp::Register => TK_REGISTER,
        ExprOp::Raise(_) => syntax::parse::TK_RAISE,
    }
}

fn token(expr: &Expr) -> Option<&[u8]> {
    match &expr.literal {
        ExprLiteral::Token(bytes) => Some(bytes),
        _ => None,
    }
}

fn list(expr: &Expr) -> &[core::sqliteint::ExprListItem] {
    match &expr.arguments {
        ExprArguments::List(list) => &list.0,
        _ => &[],
    }
}

fn column(expr: &Expr) -> Option<(CursorId, i16)> {
    matches!(opcode(expr), TK_COLUMN | TK_AGG_COLUMN)
        .then(|| u32::try_from(expr.table_or_register).ok())
        .flatten()
        .map(|cursor| (CursorId(cursor), expr.column_or_variable))
}

fn index_column(column: IndexedColumn) -> DbResult<i16> {
    match column {
        IndexedColumn::Column(column) => {
            i16::try_from(column).map_err(|_| internal("index column out of range"))
        }
        IndexedColumn::Rowid => Ok(XN_ROWID),
        IndexedColumn::Expression => Ok(XN_EXPR),
    }
}

fn correct_outer_on(expr: &Expr, cursor: CursorId) -> bool {
    !expr.flags.contains(ExprFlags::OUTER_ON) || expr.origin == ExprOrigin::Join(cursor)
}

fn estimate_log(rows: LogEst) -> LogEst {
    if rows <= 10 {
        0
    } else {
        log_est(rows as u64) - 33
    }
}

// SQLITE_ENABLE_COSTMULT is not enabled in the supported build profile.
fn apply_cost_multiplier(cost: LogEst) -> LogEst {
    cost
}

fn where_loop_init() -> WhereLoop {
    WhereLoop::default()
}

fn where_loop_clear_union(candidate: &mut WhereLoop) {
    candidate.plan.detail = WhereLoopDetail::default();
}

fn where_loop_clear(candidate: &mut WhereLoop) {
    where_loop_clear_union(candidate);
    candidate.terms = Vec::new();
    candidate.plan.flags = 0;
}

fn where_loop_resize(candidate: &mut WhereLoop, slots: usize) -> DbResult<()> {
    if slots > candidate.terms.capacity() {
        let capacity = slots
            .checked_add(7)
            .ok_or_else(|| internal("WHERE loop term count overflow"))?
            & !7;
        candidate
            .terms
            .try_reserve_exact(capacity - candidate.terms.len())?;
    }
    Ok(())
}

fn where_loop_xfer(to: &mut WhereLoop, mut from: WhereLoop) {
    mem::swap(to, &mut from);
    where_loop_delete(from);
}

fn where_loop_delete(mut candidate: WhereLoop) {
    where_loop_clear(&mut candidate);
}

pub(crate) fn where_info_free(info: WhereInfo) {
    drop(info);
}

fn where_loop_cheaper_proper_subset(
    x: &WhereLoop,
    y: &WhereLoop,
    same_term: impl Fn(WhereTermRef, WhereTermRef) -> bool,
) -> bool {
    let (a, b) = (&x.plan, &y.plan);
    if a.run_cost > b.run_cost && a.output_rows > b.output_rows {
        return false;
    }
    if let (WhereLoopDetail::Btree(a_key), WhereLoopDetail::Btree(b_key)) = (&a.detail, &b.detail) {
        if a_key.equalities < b_key.equalities
            && a_key.index == b_key.index
            && a.skipped == 0
            && b.skipped == 0
        {
            return true;
        }
    }
    x.terms.len() - usize::from(a.skipped) < y.terms.len() - usize::from(b.skipped)
        && b.skipped <= a.skipped
        && x.terms.iter().flatten().all(|&term| {
            y.terms
                .iter()
                .flatten()
                .any(|&other| same_term(term, other))
        })
        && (a.flags & WHERE_IDX_ONLY == 0 || b.flags & WHERE_IDX_ONLY != 0)
}

fn where_loop_adjust_cost(
    loops: &[WhereLoop],
    candidate: &mut WhereLoop,
    same_term: impl Fn(WhereTermRef, WhereTermRef) -> bool,
) {
    if candidate.plan.flags & WHERE_INDEXED == 0 {
        return;
    }
    for existing in loops {
        let p = &existing.plan;
        if p.table != candidate.plan.table || p.flags & WHERE_INDEXED == 0 {
            continue;
        }
        if where_loop_cheaper_proper_subset(existing, candidate, &same_term) {
            candidate.plan.run_cost = candidate.plan.run_cost.min(p.run_cost);
            candidate.plan.output_rows = candidate
                .plan
                .output_rows
                .min(p.output_rows.wrapping_sub(1));
        } else if where_loop_cheaper_proper_subset(candidate, existing, |candidate, existing| {
            same_term(existing, candidate)
        }) {
            candidate.plan.run_cost = candidate.plan.run_cost.max(p.run_cost);
            candidate.plan.output_rows = candidate
                .plan
                .output_rows
                .max(p.output_rows.wrapping_add(1));
        }
    }
}

fn is_subset(a: Bitmask, b: Bitmask) -> bool {
    a & b == a
}

fn where_loop_find_lesser(loops: &[WhereLoop], candidate: &WhereLoopPlan) -> Option<usize> {
    for (i, existing) in loops.iter().enumerate() {
        let p = &existing.plan;
        if p.table != candidate.table || p.sort_index != candidate.sort_index {
            continue;
        }
        let no_more_dependencies = is_subset(candidate.prereq, p.prereq);
        if p.flags & WHERE_AUTO_INDEX != 0
            && candidate.skipped == 0
            && candidate.flags & (WHERE_INDEXED | WHERE_COLUMN_EQ)
                == WHERE_INDEXED | WHERE_COLUMN_EQ
            && no_more_dependencies
        {
            return Some(i);
        }
        if is_subset(p.prereq, candidate.prereq)
            && p.setup_cost <= candidate.setup_cost
            && p.run_cost <= candidate.run_cost
            && p.output_rows <= candidate.output_rows
        {
            return None;
        }
        if no_more_dependencies
            && p.setup_cost >= candidate.setup_cost
            && p.run_cost >= candidate.run_cost
            && p.output_rows >= candidate.output_rows
        {
            return Some(i);
        }
    }
    Some(loops.len())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Search {
    Continue,
    Limit,
}

fn where_loop_insert(
    loops: &mut Vec<WhereLoop>,
    or_costs: Option<&mut WhereOrSet>,
    limit: &mut u32,
    mut candidate: WhereLoop,
    same_term: impl Fn(WhereTermRef, WhereTermRef) -> bool,
) -> DbResult<Search> {
    if *limit == 0 {
        if let Some(set) = or_costs {
            set.len = 0;
        }
        return Ok(Search::Limit);
    }
    *limit -= 1;
    where_loop_adjust_cost(loops, &mut candidate, same_term);
    if let Some(set) = or_costs {
        if !candidate.terms.is_empty() {
            where_or_insert(
                set,
                WhereOrCost {
                    prereq: candidate.plan.prereq,
                    run_cost: candidate.plan.run_cost,
                    output_rows: candidate.plan.output_rows,
                },
            );
        }
    } else if let Some(slot) = where_loop_find_lesser(loops, &candidate.plan) {
        if slot == loops.len() {
            loops.try_reserve(1)?;
            loops.push(candidate);
        } else {
            while let Some(tail) = where_loop_find_lesser(&loops[slot + 1..], &candidate.plan) {
                let index = slot + 1 + tail;
                if index == loops.len() {
                    break;
                }
                where_loop_delete(loops.remove(index));
            }
            where_loop_xfer(&mut loops[slot], candidate);
        }
    }
    Ok(Search::Continue)
}

#[derive(Clone, Copy)]
struct Clauses<'a> {
    clause: &'a WhereClause,
    outer: Option<&'a Clauses<'a>>,
    // A standalone OR arm is exposed as a single-term clause without copying it.
    single: Option<usize>,
}

impl<'a> Clauses<'a> {
    fn indices(self) -> Range<usize> {
        self.single.map_or(0..self.clause.terms.len(), |i| i..i + 1)
    }

    fn at_depth(self, depth: usize) -> Self {
        let mut clauses = self;
        for _ in 0..depth {
            clauses = *clauses
                .outer
                .expect("WHERE term belongs to an enclosing clause");
        }
        clauses
    }

    fn term(self, reference: WhereTermRef) -> &'a WhereTerm {
        &self.at_depth(reference.outer_depth).clause.terms[reference.term]
    }

    fn terms(self) -> impl Iterator<Item = (WhereTermRef, &'a WhereTerm)> {
        std::iter::successors(Some(self), |view| view.outer.copied())
            .enumerate()
            .flat_map(|(outer_depth, view)| {
                view.indices()
                    .map(move |term| (WhereTermRef { outer_depth, term }, &view.clause.terms[term]))
            })
    }
}

fn expr_node_pattern_length_est(pattern: &[u8], like: bool) -> usize {
    let mut length = 0;
    let mut bytes = pattern.iter().copied().take_while(|&b| b != 0).peekable();
    let (many, one) = if like { (b'%', b'_') } else { (b'*', b'?') };
    while let Some(byte) = bytes.next() {
        if !like && byte == b'[' {
            bytes.next();
            while bytes.peek().is_some_and(|&b| b != b']') {
                bytes.next();
            }
        } else if byte != many && byte != one {
            length += 1;
        }
    }
    length
}

fn est_like_pattern_length(pattern: &Expr, like: bool) -> DbResult<usize> {
    let mut size = 0;
    walk_expression(
        pattern,
        &mut |expr| {
            if opcode(expr) == TK_STRING {
                let bytes = token(expr).ok_or_else(|| internal("pattern has no string token"))?;
                size = size.max(expr_node_pattern_length_est(bytes, like));
            }
            Ok(WalkControl::Continue)
        },
        false,
    )?;
    Ok(size)
}

fn small_integer(context: &mut CompileContext<'_, '_, '_>, mut expr: &Expr) -> DbResult<bool> {
    let mut wrapped = false;
    loop {
        match opcode(expr) {
            TK_UPLUS | TK_UMINUS => {
                let Some(child) = expr.left.as_deref() else {
                    return Ok(false);
                };
                expr = child;
                wrapped = true;
            }
            TK_INTEGER => {
                return Ok((!wrapped || expr.op2 == 0)
                    && matches!(expr.literal, ExprLiteral::Integer(0 | 1)));
            }
            TK_VARIABLE if !wrapped => {
                let parameter = u32::try_from(expr.column_or_variable)
                    .ok()
                    .and_then(NonZeroU32::new)
                    .ok_or_else(|| internal("invalid WHERE parameter"))?;
                let Some(value) = context.planning_binding(parameter, true)? else {
                    return Ok(false);
                };
                return Ok(matches!(value.value_ref()?, ValueRef::Integer(0 | 1)));
            }
            _ => return Ok(false),
        }
    }
}

fn where_loop_output_adjust(
    context: &mut CompileContext<'_, '_, '_>,
    inputs: &WhereInputs<'_>,
    source: &SrcItem,
    clauses: Clauses<'_>,
    candidate: &mut WhereLoop,
    rows: LogEst,
    mut heuristic_terms: Option<&mut Vec<usize>>,
) -> DbResult<()> {
    if inputs.source.0.len() <= 1 && inputs.order_by.is_none() {
        return Ok(());
    }
    let plan = &mut candidate.plan;
    let not_allowed = !(plan.prereq | plan.mask_self);
    let mut reduction = 0;
    let base = clauses
        .single
        .map_or(0..clauses.clause.base_terms, |i| i..i + 1);
    for term_index in base {
        let term = &clauses.clause.terms[term_index];
        if term.prereq_all & not_allowed != 0
            || term.prereq_all & plan.mask_self == 0
            || term.flags & TERM_VIRTUAL != 0
            || candidate.terms.iter().flatten().any(|reference| {
                reference.outer_depth == 0
                    && (reference.term == term_index
                        || clauses.term(*reference).parent == Some(term_index))
            })
        {
            continue;
        }
        context.check_progress()?;
        if plan.mask_self == term.prereq_all
            && (term.operator & 0x3f != 0
                || !source
                    .join
                    .intersects(JoinType::LEFT.union(JoinType::LEFT_OF_RIGHT_JOIN)))
        {
            plan.flags |= WHERE_SELFCULL;
        }
        if term.truth_prob <= 0 {
            plan.output_rows = plan.output_rows.wrapping_add(term.truth_prob);
        } else {
            plan.output_rows = plan.output_rows.wrapping_sub(1);
            if term.operator & (WO_EQ | WO_IS) != 0 {
                let small = match term.expr.right.as_deref() {
                    Some(expr) => small_integer(context, expr)?,
                    None => false,
                };
                let cap = if small { 10 } else { 20 };
                if reduction < cap {
                    if let Some(terms) = heuristic_terms.as_deref_mut() {
                        if term.flags & TERM_HEURTRUTH == 0 && !terms.contains(&term_index) {
                            terms.try_reserve(1)?;
                            terms.push(term_index);
                        }
                    }
                    reduction = cap;
                }
            } else if term.expr.flags.contains(ExprFlags::INFIX_FUNC)
                && opcode(&term.expr) == TK_FUNCTION
            {
                let operation = expr_is_like_operator(&term.expr)?;
                if operation != 0 {
                    let pattern = list(&term.expr)
                        .first()
                        .ok_or_else(|| internal("missing infix pattern"))?;
                    let length =
                        est_like_pattern_length(&pattern.expr, operation == INDEX_CONSTRAINT_LIKE)?;
                    plan.output_rows = plan
                        .output_rows
                        .wrapping_sub((length as LogEst).wrapping_mul(2));
                }
            }
        }
    }
    plan.output_rows = plan.output_rows.min(rows.wrapping_sub(reduction));
    Ok(())
}

fn walk_expression(
    expr: &Expr,
    visit: &mut impl FnMut(&Expr) -> DbResult<WalkControl>,
    subqueries: bool,
) -> DbResult<bool> {
    let mut expr = expr;
    loop {
        match visit(expr)? {
            WalkControl::Abort => return Ok(false),
            WalkControl::Prune => return Ok(true),
            WalkControl::Continue => {}
        }
        if expr
            .flags
            .intersects(ExprFlags::LEAF.union(ExprFlags::TOKEN_ONLY))
        {
            return Ok(true);
        }
        if let Some(left) = expr.left.as_deref() {
            if !walk_expression(left, visit, subqueries)? {
                return Ok(false);
            }
        }
        if let Some(right) = expr.right.as_deref() {
            expr = right;
            continue;
        }
        match &expr.arguments {
            ExprArguments::Select(select) => {
                return if subqueries {
                    walk_query(select, visit)
                } else {
                    Ok(false)
                }
            }
            ExprArguments::List(list) => {
                if !walk_list(list, visit, subqueries)? {
                    return Ok(false);
                }
            }
            ExprArguments::None => {}
        }
        return match &expr.detail {
            ExprDetail::Window(window) => walk_window(window, visit, subqueries),
            _ => Ok(true),
        };
    }
}

fn walk_list(
    list: &ExprList,
    visit: &mut impl FnMut(&Expr) -> DbResult<WalkControl>,
    subqueries: bool,
) -> DbResult<bool> {
    for item in &list.0 {
        if !walk_expression(&item.expr, visit, subqueries)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn walk_window(
    window: &Window,
    visit: &mut impl FnMut(&Expr) -> DbResult<WalkControl>,
    subqueries: bool,
) -> DbResult<bool> {
    if !walk_list(&window.order_by, visit, subqueries)?
        || !walk_list(&window.partition, visit, subqueries)?
    {
        return Ok(false);
    }
    if let Some(filter) = window.filter.as_deref() {
        if !walk_expression(filter, visit, subqueries)? {
            return Ok(false);
        }
    }
    for frame in [&window.start, &window.end] {
        if let FrameBound::Following(expr) | FrameBound::Preceding(expr) = frame {
            if !walk_expression(expr, visit, subqueries)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn walk_query(
    select: &Select,
    visit: &mut impl FnMut(&Expr) -> DbResult<WalkControl>,
) -> DbResult<bool> {
    for select in std::iter::successors(Some(select), |select| select.prior.as_deref()) {
        if !walk_list(&select.result, visit, true)? {
            return Ok(false);
        }
        if let Some(expr) = &select.predicate {
            if !walk_expression(expr, visit, true)? {
                return Ok(false);
            }
        }
        if !walk_list(&select.group_by, visit, true)? {
            return Ok(false);
        }
        if let Some(expr) = &select.having {
            if !walk_expression(expr, visit, true)? {
                return Ok(false);
            }
        }
        if !walk_list(&select.order_by, visit, true)? {
            return Ok(false);
        }
        if let Some(expr) = &select.limit {
            if !walk_expression(expr, visit, true)? {
                return Ok(false);
            }
        }
        for source in &select.source.0 {
            if let SourceBinding::Subquery(subquery) = &source.binding {
                if !walk_query(&subquery.select, visit)? {
                    return Ok(false);
                }
            }
            if let SourceArguments::TableFunction(list) = &source.arguments {
                if !walk_list(list, visit, true)? {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

struct CoveringIndexCheck<'a> {
    index: &'a Index,
    cursor: CursorId,
    clause: Option<&'a WhereClause>,
    occurrences: Option<&'a WherePredicateOccurrences<'a>>,
    indexed_expression: bool,
    unindexed_column: bool,
}

fn expr_is_covered_by_index(expr: &Expr, index: &Index, cursor: CursorId) -> DbResult<bool> {
    for (slot, &column) in index.columns.iter().enumerate() {
        if column == IndexedColumn::Expression
            && expr_compare(
                None,
                Some(expr),
                Some(index_expression(index, slot)?),
                Some(cursor),
            )? == ExprComparison::Equal
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn where_term_implied_by_partial_index(
    check: &CoveringIndexCheck<'_>,
    expr: &Expr,
) -> DbResult<bool> {
    let Some(clause) = check.clause else {
        return Ok(false);
    };
    let occurrence = check
        .occurrences
        .and_then(|occurrences| occurrences.id_of(expr));
    if !clause.terms.iter().any(|term| {
        std::ptr::eq(term.expr.as_ref(), expr)
            || occurrence.is_some() && occurrence == term.predicate_id
    }) {
        return Ok(false);
    }
    let mut part = check
        .index
        .predicate
        .as_ref()
        .ok_or_else(|| internal("missing partial predicate"))?;
    while opcode(part) == TK_AND {
        if expr_compare(None, Some(expr), part.right.as_deref(), Some(check.cursor))?
            == ExprComparison::Equal
        {
            return Ok(true);
        }
        part = part
            .left
            .as_deref()
            .ok_or_else(|| internal("missing partial-index conjunct"))?;
    }
    Ok(expr_compare(None, Some(expr), Some(part), Some(check.cursor))? == ExprComparison::Equal)
}

fn where_is_covering_index_walk_callback(
    check: &mut CoveringIndexCheck<'_>,
    expr: &Expr,
) -> DbResult<WalkControl> {
    if where_term_implied_by_partial_index(check, expr)? {
        return Ok(WalkControl::Prune);
    }
    if matches!(opcode(expr), TK_COLUMN | TK_AGG_COLUMN) {
        if let Some((cursor, col)) = column(expr) {
            if cursor == check.cursor
                && !check.index.columns.iter().any(|entry| match *entry {
                    IndexedColumn::Column(indexed) => u16::try_from(col) == Ok(indexed),
                    IndexedColumn::Rowid => col == XN_ROWID,
                    IndexedColumn::Expression => false,
                })
            {
                check.unindexed_column = true;
                return Ok(WalkControl::Abort);
            }
        }
    } else if check.index.has_expression
        && expr_is_covered_by_index(expr, check.index, check.cursor)?
    {
        check.indexed_expression = true;
        return Ok(WalkControl::Prune);
    }
    Ok(WalkControl::Continue)
}

fn where_is_covering_index(
    select: Option<&Select>,
    index: &Index,
    cursor: CursorId,
    clause: Option<&WhereClause>,
    occurrences: Option<&WherePredicateOccurrences<'_>>,
) -> DbResult<u32> {
    let Some(select) = select else { return Ok(0) };
    if !index.has_expression
        && clause.is_none()
        && !index
            .columns
            .iter()
            .any(|c| matches!(c, IndexedColumn::Column(i) if *i >= 63))
    {
        return Ok(0);
    }
    let mut check = CoveringIndexCheck {
        index,
        cursor,
        clause,
        occurrences,
        indexed_expression: false,
        unindexed_column: false,
    };
    walk_query(select, &mut |expr| {
        where_is_covering_index_walk_callback(&mut check, expr)
    })?;
    Ok(if check.unindexed_column {
        0
    } else if check.indexed_expression {
        WHERE_EXPRIDX
    } else {
        WHERE_IDX_ONLY
    })
}

fn where_usable_partial_index(
    context: &mut CompileContext<'_, '_, '_>,
    cursor: CursorId,
    join: JoinType,
    clause: Clauses<'_>,
    mut predicate: &Expr,
) -> DbResult<bool> {
    if join.contains(JoinType::LEFT_OF_RIGHT_JOIN) {
        return Ok(false);
    }
    while opcode(predicate) == TK_AND {
        let left = predicate
            .left
            .as_deref()
            .ok_or_else(|| internal("missing partial-index conjunct"))?;
        if !where_usable_partial_index(context, cursor, join, clause, left)? {
            return Ok(false);
        }
        predicate = predicate
            .right
            .as_deref()
            .ok_or_else(|| internal("missing partial-index conjunct"))?;
    }
    for i in clause.indices() {
        let term = &clause.clause.terms[i];
        if term.flags & TERM_VNULL == 0
            && correct_outer_on(&term.expr, cursor)
            && (!join.contains(JoinType::OUTER) || term.expr.flags.contains(ExprFlags::OUTER_ON))
            && expr_implies_expr(Some(context), &term.expr, predicate, Some(cursor))?
            && !expr_implies_expr(Some(context), &term.expr, predicate, None)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn index_expression(index: &Index, column: usize) -> DbResult<&Expr> {
    index
        .expressions
        .0
        .get(column)
        .map(|item| &item.expr)
        .ok_or_else(|| internal("missing index expression"))
}

fn index_might_help_with_order_by(
    context: &mut CompileContext<'_, '_, '_>,
    order_by: Option<&ExprList>,
    index: &Index,
    cursor: CursorId,
) -> DbResult<bool> {
    if index.unordered {
        return Ok(false);
    }
    if let Some(order_by) = order_by {
        let key = &index.columns[..usize::from(index.key_columns)];
        for item in &order_by.0 {
            let expr = context.with_collations(|_, collations| {
                Ok(collations.expr_skip_collate_and_likely(&item.expr))
            })?;
            if let Some((_, column)) = column(expr).filter(|&(table, _)| table == cursor) {
                if column < 0 || key.contains(&IndexedColumn::Column(column as u16)) {
                    return Ok(true);
                }
            } else {
                for (i, &column) in key.iter().enumerate() {
                    if column == IndexedColumn::Expression
                        && expr_compare_skip(
                            Some(expr),
                            Some(index_expression(index, i)?),
                            Some(cursor),
                        )? == ExprComparison::Equal
                    {
                        return Ok(true);
                    }
                }
            }
        }
    }
    Ok(false)
}

fn constant_expression(expr: &Expr) -> DbResult<bool> {
    walk_expression(
        expr,
        &mut |expr| {
            let constant = match opcode(expr) {
                TK_COLUMN | TK_AGG_COLUMN | TK_AGG_FUNCTION => {
                    expr.flags.contains(ExprFlags::FIXED_COL)
                }
                TK_IF_NULL_ROW
                | TK_REGISTER
                | TK_DOT
                | TK_SELECT_COLUMN
                | TK_SELECT
                | TK_EXISTS
                | syntax::parse::TK_RAISE => false,
                TK_ID => token(expr).is_some_and(|name| {
                    name.eq_ignore_ascii_case(b"true") || name.eq_ignore_ascii_case(b"false")
                }),
                TK_FUNCTION => {
                    !expr.flags.contains(ExprFlags::WIN_FUNC)
                        && expr.flags.contains(ExprFlags::CONST_FUNC)
                }
                _ => true,
            };
            Ok(if constant {
                WalkControl::Continue
            } else {
                WalkControl::Abort
            })
        },
        false,
    )
}

fn column_affinity(
    context: &mut CompileContext<'_, '_, '_>,
    services: &dyn ExprEmitServices,
    mut expr: &Expr,
) -> DbResult<Affinity> {
    loop {
        let op = original_opcode(expr);
        match op {
            TK_COLUMN | TK_AGG_COLUMN => {
                if expr.column_or_variable < 0 {
                    return Ok(Affinity::Integer);
                }
                return if let ExprDetail::Table(Some(table)) = expr.detail {
                    let descriptor = if CompileContext::is_transient_table_id(table) {
                        context.transient_table(table)?
                    } else {
                        let db = services.database_for_table(context, table)?;
                        context.catalog_table(db, table)?
                    };
                    descriptor
                        .columns
                        .get(expr.column_or_variable as usize)
                        .map(|column| column.affinity)
                        .ok_or_else(|| internal("WHERE expression column out of range"))
                } else {
                    Ok(expr.affinity)
                };
            }
            TK_CAST => {
                return token(expr)
                    .map(|name| ValueSettings::default().cast_affinity(name))
                    .ok_or_else(|| internal("missing CAST type"))
            }
            TK_SELECT_COLUMN if matches!(expr.detail, ExprDetail::RegisterCount(_)) => {
                // A materialized projection keeps the result expression, not the SELECT.
                let Some(source) = expr.left.as_deref() else {
                    return Ok(expr.affinity);
                };
                expr = source;
            }
            TK_SELECT | TK_SELECT_COLUMN => {
                let field = if op == TK_SELECT_COLUMN {
                    let index = usize::try_from(expr.column_or_variable)
                        .map_err(|_| internal("negative SELECT field"))?;
                    expr = expr
                        .left
                        .as_deref()
                        .ok_or_else(|| internal("missing SELECT field source"))?;
                    index
                } else {
                    0
                };
                expr = vector_field(expr, field)
                    .ok_or_else(|| internal("missing SELECT result field"))?;
            }
            TK_VECTOR | TK_FUNCTION if op == TK_VECTOR || expr.affinity == Affinity::Defer => {
                let first = list(expr)
                    .first()
                    .ok_or_else(|| internal("empty WHERE expression list"))?;
                let affinity = column_affinity(context, services, &first.expr)?;
                return Ok(if op == TK_FUNCTION && affinity == Affinity::Real {
                    Affinity::Numeric
                } else {
                    affinity
                });
            }
            _ if expr
                .flags
                .intersects(ExprFlags::SKIP.union(ExprFlags::IF_NULL_ROW)) =>
            {
                expr = expr
                    .left
                    .as_deref()
                    .ok_or_else(|| internal("missing wrapped WHERE expression"))?;
            }
            _ => return Ok(expr.affinity),
        }
    }
}

fn comparison_affinity(left: Affinity, right: Affinity) -> Affinity {
    match (left, right) {
        (Affinity::None, aff) | (aff, Affinity::None) => aff,
        _ if left.is_numeric() || right.is_numeric() => Affinity::Numeric,
        _ => Affinity::Blob,
    }
}

fn affinity_compatible(comparison: Affinity, indexed: Affinity) -> bool {
    match comparison {
        Affinity::None | Affinity::Blob => true,
        Affinity::Text => indexed == Affinity::Text,
        _ => indexed.is_numeric(),
    }
}

fn vector_field(expr: &Expr, field: usize) -> Option<&Expr> {
    match (original_opcode(expr), &expr.arguments) {
        (TK_SELECT, ExprArguments::Select(select)) => {
            select.result.0.get(field).map(|item| &item.expr)
        }
        (TK_VECTOR, ExprArguments::List(list)) => list.0.get(field).map(|item| &item.expr),
        (TK_SELECT | TK_VECTOR, _) => None,
        _ if field == 0 => Some(expr),
        _ => None,
    }
}

fn binary_collation<'expr, T>(
    context: &mut CompileContext<'_, '_, '_>,
    lhs: Option<&'expr Expr>,
    rhs: Option<&'expr Expr>,
    commuted: bool,
    output: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    context.with_collations(|parse, host| {
        resolve_binary_collation(parse, host, lhs, rhs, commuted, output)
    })
}

fn resolve_binary_collation<'expr, T>(
    parse: &mut Parse<'_>,
    host: &mut dyn CollationHost,
    mut lhs: Option<&'expr Expr>,
    mut rhs: Option<&'expr Expr>,
    commuted: bool,
    output: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    if commuted {
        mem::swap(&mut lhs, &mut rhs);
    }
    match (lhs, rhs) {
        (Some(lhs), Some(rhs)) => output(host.binary_compare_coll_seq(parse, lhs, rhs)?.name),
        (Some(expr), None) | (None, Some(expr)) => output(
            host.expr_coll_seq(parse, expr)?
                .map_or(BINARY, |seq| seq.name),
        ),
        (None, None) => output(BINARY),
    }
}

fn term_collation<T>(
    context: &mut CompileContext<'_, '_, '_>,
    expr: &Expr,
    output: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    let local = comparison_collation_for_transient_table(context, expr)?;
    context.edit_parse(|parse, host| {
        resolve_term_collation(parse, host, local.as_ref().unwrap_or(expr), output)
    })
}

fn resolve_term_collation<T>(
    parse: &mut Parse<'_>,
    host: &mut dyn CompileHost,
    expr: &Expr,
    output: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    let lhs = expr.left.as_deref();
    if lhs.is_none() {
        return output(BINARY);
    }
    if lhs.is_some_and(|lhs| original_opcode(lhs) == TK_VECTOR) && opcode(expr) != TK_IN {
        return resolve_binary_collation(
            parse,
            host.collations(),
            lhs.and_then(|e| vector_field(e, 0)),
            expr.right
                .as_deref()
                .filter(|e| original_opcode(e) != TK_SELECT)
                .and_then(|e| vector_field(e, 0)),
            expr.flags.contains(ExprFlags::COMMUTED),
            output,
        );
    }
    output(host.collations().expr_compare_coll_seq(parse, expr)?.name)
}

fn key_collation(index: &Index, slot: usize) -> DbResult<&[u8]> {
    match index.collations.get(slot) {
        Some(KeyCollation::Named(name)) => Ok(name),
        Some(KeyCollation::IntrinsicBinary) => Ok(BINARY),
        None => Err(internal("missing index collation")),
    }
}

fn where_range_vector_len(
    context: &mut CompileContext<'_, '_, '_>,
    services: &dyn ExprEmitServices,
    table: &PlanningTable,
    cursor: CursorId,
    index: &Index,
    equalities: usize,
    term: &WhereTerm,
) -> DbResult<u16> {
    let left = term
        .expr
        .left
        .as_deref()
        .ok_or_else(|| internal("missing range LHS"))?;
    let right = term
        .expr
        .right
        .as_deref()
        .ok_or_else(|| internal("missing range RHS"))?;
    let limit = expr_vector_size(left)?.min(index.columns.len() - equalities);
    let mut width = 1;
    for i in 1..limit {
        let lhs = vector_field(left, i).ok_or_else(|| internal("missing range LHS field"))?;
        let rhs = vector_field(right, i).ok_or_else(|| internal("missing range RHS field"))?;
        let col = index_column(index.columns[equalities + i])?;
        if opcode(lhs) != TK_COLUMN
            || column(lhs) != Some((cursor, col))
            || index.sort_orders.get(equalities + i) != index.sort_orders.get(equalities)
        {
            break;
        }
        let affinity = table_affinity(table, col)?;
        if comparison_affinity(
            column_affinity(context, services, lhs)?,
            column_affinity(context, services, rhs)?,
        ) != affinity
        {
            break;
        }
        let key = key_collation(index, equalities + i)?;
        if !binary_collation(
            context,
            Some(lhs),
            (original_opcode(right) != TK_SELECT).then_some(rhs),
            term.expr.flags.contains(ExprFlags::COMMUTED),
            |name| Ok(name.eq_ignore_ascii_case(key)),
        )? {
            break;
        }
        width += 1;
    }
    Ok(width)
}

fn table_affinity(table: &PlanningTable, col: i16) -> DbResult<Affinity> {
    if col == XN_ROWID {
        return Ok(Affinity::Integer);
    }
    table
        .columns
        .get(col as usize)
        .map(|column| column.affinity)
        .ok_or_else(|| internal("WHERE table column out of range"))
}

enum PartialIndexOutput<'a> {
    Mask(&'a mut Bitmask),
    Constants {
        index_cursor: CursorId,
        source: &'a SrcItem,
        expressions: &'a mut Vec<IndexedExpr>,
    },
}

fn partial_index_expr(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut dyn ExprEmitServices,
    table: &PlanningTable,
    mut predicate: &Expr,
    output: &mut PartialIndexOutput<'_>,
) -> DbResult<()> {
    if opcode(predicate) == TK_AND {
        let right = predicate
            .right
            .as_deref()
            .ok_or_else(|| internal("missing partial-index conjunct"))?;
        partial_index_expr(context, services, table, right, output)?;
        predicate = predicate
            .left
            .as_deref()
            .ok_or_else(|| internal("missing partial-index conjunct"))?;
    }
    if !matches!(opcode(predicate), TK_EQ | TK_IS) {
        return Ok(());
    }
    let (Some(left), Some(right)) = (predicate.left.as_deref(), predicate.right.as_deref()) else {
        return Err(internal("missing partial-index comparison operand"));
    };
    if opcode(left) != TK_COLUMN
        || left.column_or_variable < 0
        || !constant_expression(right)?
        || !context
            .with_comparison_collation(predicate, |collation| Ok(collation.is_builtin_binary))?
    {
        return Ok(());
    }
    let column = table
        .columns
        .get(left.column_or_variable as usize)
        .ok_or_else(|| internal("partial-index column out of range"))?;
    let affinity = column.affinity;
    if matches!(affinity, Affinity::None | Affinity::Blob) {
        return Ok(());
    }
    let rhs_affinity = column_affinity(context, services, right)?;
    if rhs_affinity != Affinity::None && rhs_affinity != affinity {
        return Ok(());
    }
    match output {
        PartialIndexOutput::Mask(mask) if left.column_or_variable < 63 => {
            **mask &= !(1 << left.column_or_variable);
        }
        PartialIndexOutput::Mask(_) => {}
        PartialIndexOutput::Constants {
            index_cursor,
            source,
            expressions,
        } => {
            let rhs = services.duplicate_expr(right)?;
            let expr = if table.flags.contains(TableFlags::STRICT) {
                let name = column
                    .standard_type
                    .standard_name()
                    .or(column.declared_type.as_deref())
                    .ok_or_else(|| internal("missing type for STRICT index column"))?;
                let mut bytes = Vec::new();
                bytes.try_reserve_exact(name.len())?;
                bytes.extend_from_slice(name);
                let mut cast = Expr::new(ExprOp::Token(TK_CAST), rhs.origin);
                cast.literal = ExprLiteral::Token(bytes.into_boxed_slice());
                cast.height = rhs.height.saturating_add(1);
                cast.flags = ExprFlags(rhs.flags.0 & ExprFlags::PROPAGATE.0);
                cast.left = Some(Box::new(rhs));
                cast
            } else {
                rhs
            };
            expressions.try_reserve(1)?;
            expressions.push(IndexedExpr {
                expr,
                table_cursor: source_cursor(source)?,
                index_cursor: *index_cursor,
                index_column: i32::from(left.column_or_variable),
                affinity,
                maybe_null_row: source
                    .join
                    .intersects(JoinType::LEFT.union(JoinType::LEFT_OF_RIGHT_JOIN)),
            });
        }
    }
    Ok(())
}

pub(crate) fn where_part_idx_expr(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut dyn ExprEmitServices,
    table: &PlanningTable,
    index: &Index,
    source: &SrcItem,
    index_cursor: CursorId,
) -> DbResult<()> {
    if source.join.contains(JoinType::RIGHT) {
        return Err(internal(
            "partial-index substitution on the right operand of RIGHT JOIN",
        ));
    }
    if let Some(predicate) = &index.predicate {
        let mut expressions = Vec::new();
        partial_index_expr(
            context,
            services,
            table,
            predicate,
            &mut PartialIndexOutput::Constants {
                index_cursor,
                source,
                expressions: &mut expressions,
            },
        )?;
        context.with_parse(|parse| {
            expressions.reverse();
            expressions.try_reserve(parse.partial_index_exprs.len())?;
            expressions.append(&mut parse.partial_index_exprs);
            parse.partial_index_exprs = expressions;
            Ok(())
        })?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct ScanTable<'a> {
    source: &'a SrcItem,
    table: &'a PlanningTable,
    id: TableId,
    db: Option<DbId>,
    cursor: CursorId,
    ordinal: u8,
    mask: Bitmask,
    prereq: Bitmask,
    unusable: Bitmask,
    virtual_instance: Option<VirtualTableId>,
}

impl ScanTable<'_> {
    fn catalog_db(self) -> DbResult<DbId> {
        self.db.ok_or_else(|| internal("WHERE scan has no catalog database"))
    }
}

struct Enumeration<'a, 'scope, 'sql, 'draft, 'query> {
    context: &'a mut CompileContext<'scope, 'sql, 'draft>,
    services: &'a mut dyn ExprEmitServices,
    inputs: &'query WhereInputs<'query>,
    root: &'query WhereClause,
    occurrences: Option<&'query WherePredicateOccurrences<'query>>,
    loops: &'a mut Vec<WhereLoop>,
    heuristic_terms: &'a mut Vec<usize>,
    control: WhereFlags,
}

impl Enumeration<'_, '_, '_, '_, '_> {
    fn adjust(
        &mut self,
        scan: ScanTable<'_>,
        clause: Clauses<'_>,
        candidate: &mut WhereLoop,
        rows: LogEst,
    ) -> DbResult<()> {
        where_loop_output_adjust(
            self.context,
            self.inputs,
            scan.source,
            clause,
            candidate,
            rows,
            std::ptr::eq(clause.clause, self.root).then_some(&mut *self.heuristic_terms),
        )
    }

    fn insert(
        &mut self,
        clauses: Clauses<'_>,
        or_costs: Option<&mut WhereOrSet>,
        limit: &mut u32,
        candidate: WhereLoop,
    ) -> DbResult<Search> {
        let root = self.root;
        where_loop_insert(
            self.loops,
            or_costs,
            limit,
            candidate,
            |existing, proposed| {
                existing.outer_depth == 0
                    && existing.term == proposed.term
                    && std::ptr::eq(root, clauses.at_depth(proposed.outer_depth).clause)
            },
        )
    }

    fn affinity(&mut self, expr: &Expr) -> DbResult<Affinity> {
        column_affinity(self.context, self.services, expr)
    }

    fn comparison_affinity(&mut self, term: &WhereTerm) -> DbResult<Affinity> {
        let expr = &*term.expr;
        let lhs = expr
            .left
            .as_deref()
            .ok_or_else(|| internal("missing index comparison LHS"))?;
        if term.operator & WO_IN != 0 {
            if let ExprArguments::Select(select) = &expr.arguments {
                let field = usize::from(term.vector_field().saturating_sub(1));
                let left =
                    vector_field(lhs, field).ok_or_else(|| internal("missing IN LHS field"))?;
                let right = &select
                    .result
                    .0
                    .get(field)
                    .ok_or_else(|| internal("missing IN result field"))?
                    .expr;
                return Ok(comparison_affinity(
                    self.affinity(left)?,
                    self.affinity(right)?,
                ));
            }
        }
        let left = self.affinity(lhs)?;
        let right = expr
            .right
            .as_deref()
            .map(|rhs| self.affinity(rhs))
            .transpose()?
            .unwrap_or(Affinity::None);
        Ok(comparison_affinity(left, right))
    }

    fn index_term_collation_matches(&mut self, term: &WhereTerm, key: &[u8]) -> DbResult<bool> {
        let expr = &*term.expr;
        if term.operator & WO_IN != 0 {
            if let ExprArguments::Select(select) = &expr.arguments {
                let field = usize::from(term.vector_field().saturating_sub(1));
                let lhs = expr
                    .left
                    .as_deref()
                    .and_then(|lhs| vector_field(lhs, field));
                let rhs = select.result.0.get(field).map(|item| &item.expr);
                return binary_collation(self.context, lhs, rhs, false, |name| {
                    Ok(name.eq_ignore_ascii_case(key))
                });
            }
        }
        term_collation(
            self.context,
            expr,
            |name| Ok(name.eq_ignore_ascii_case(key)),
        )
    }

    fn automatic_index_column(
        &mut self,
        scan: ScanTable<'_>,
        indexes: &[(IndexId, Index)],
        term: &WhereTerm,
    ) -> DbResult<bool> {
        if term.left_cursor != Some(scan.cursor)
            || term.operator & (WO_EQ | WO_IS) == 0
            || term.prereq_right & scan.mask != 0
            || !constraint_compatible_with_outer_join(term, scan.source)
        {
            return Ok(false);
        }
        let Some(col) = term.left_column().filter(|&col| col >= 0) else {
            return Ok(false);
        };
        if !affinity_compatible(
            self.comparison_affinity(term)?,
            table_affinity(scan.table, col)?,
        ) {
            return Ok(false);
        }
        for (_, index) in indexes {
            if let Some(position) = index.columns[..usize::from(index.key_columns)]
                .iter()
                .position(|column| *column == IndexedColumn::Column(col as u16))
            {
                if position == 0 || (index.has_stat1 && index.row_estimates[position + 1] > 20) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn covering_flags(
        &mut self,
        scan: ScanTable<'_>,
        clause: Clauses<'_>,
        index: &Index,
    ) -> DbResult<(u32, Bitmask)> {
        if index.covering {
            return Ok((WHERE_IDX_ONLY, 0));
        }
        let mut missing = scan.source.col_used & index.not_indexed_columns;
        let mut implied = None;
        if let Some(predicate) = &index.predicate {
            if !self.control.contains(WhereFlags::OR_SUBCLAUSE) {
                partial_index_expr(
                    self.context,
                    self.services,
                    scan.table,
                    predicate,
                    &mut PartialIndexOutput::Mask(&mut missing),
                )?;
                if !scan.source.join.intersects(OUTER_OPERAND)
                    && clause.single.is_none()
                    && std::ptr::eq(clause.clause, self.root)
                {
                    implied = Some(clause.clause);
                }
            }
        }
        if missing == 0 {
            let covered = scan.table.has_rowid() || self.inputs.select.is_some();
            return Ok((if covered { WHERE_IDX_ONLY } else { 0 }, missing));
        }
        if missing == TOPBIT
            || (index.has_expression && !index.has_virtual_column)
            || implied.is_some()
        {
            let flags = where_is_covering_index(
                self.inputs.select,
                index,
                scan.cursor,
                implied,
                self.occurrences,
            )?;
            if flags != 0 {
                return Ok((flags, 0));
            }
        }
        Ok((0, missing))
    }

    fn where_loop_add_btree(
        &mut self,
        scan: ScanTable<'_>,
        clause: Clauses<'_>,
        mut or_costs: Option<&mut WhereOrSet>,
        limit: &mut u32,
    ) -> DbResult<Search> {
        let mut indexes = Vec::new();
        indexes.try_reserve_exact(scan.table.indexes.len())?;
        for &id in &scan.table.indexes {
            let index = self.context.catalog_index_owned(scan.catalog_db()?, id)?;
            validate_index(&index)?;
            indexes.push((id, index));
        }
        let indexed_by = match scan.source.arguments {
            SourceArguments::IndexedBy { index, .. } => {
                Some(index.ok_or_else(|| internal("unresolved INDEXED BY"))?)
            }
            _ => None,
        };
        if or_costs.is_none()
            && !self
                .control
                .intersects(WhereFlags::RIGHT_JOIN.union(WhereFlags::OR_SUBCLAUSE))
            && self
                .context
                .connection()
                .flags
                .contains(ConnectionFlags::AUTO_INDEX)
            && indexed_by.is_none()
            && !scan.source.not_indexed
            && !scan.source.correlated
            && !scan.source.recursive
            && !scan.source.join.contains(JoinType::RIGHT)
        {
            let rows = scan.table.row_estimate;
            let log_rows = estimate_log(rows);
            for term in clause.indices() {
                let expr = &clause.clause.terms[term];
                if self.automatic_index_column(scan, &indexes, expr)? {
                    let mut candidate = where_loop_init();
                    candidate.plan = scan.plan(WHERE_AUTO_INDEX, scan.prereq | expr.prereq_right);
                    candidate.plan.detail = WhereLoopDetail::Btree(WhereBtreeLoop {
                        equalities: 1,
                        ..WhereBtreeLoop::default()
                    });
                    let factor =
                        if scan.table.is_view || scan.table.flags.contains(TableFlags::EPHEMERAL) {
                            -25
                        } else {
                            28
                        };
                    candidate.plan.setup_cost =
                        apply_cost_multiplier(log_rows.wrapping_add(rows).wrapping_add(factor))
                            .max(0);
                    candidate.plan.output_rows = 43;
                    candidate.plan.run_cost = log_est_add(log_rows, 43);
                    where_loop_resize(&mut candidate, 1)?;
                    candidate.terms.push(Some(WhereTermRef {
                        outer_depth: 0,
                        term,
                    }));
                    if self.insert(clause, None, limit, candidate)? == Search::Limit {
                        return Ok(Search::Limit);
                    }
                }
            }
        }

        let rowid = if indexed_by.is_none() && scan.table.has_rowid() {
            Some(rowid_index(scan)?)
        } else {
            None
        };
        if indexed_by.is_some_and(|id| !indexes.iter().any(|entry| entry.0 == id)) {
            return Err(internal("INDEXED BY index is not on its table"));
        }
        if scan.source.not_indexed
            && !scan.table.has_rowid()
            && !indexes.iter().any(|entry| entry.1.is_primary_key())
        {
            return Err(internal("WITHOUT ROWID table has no primary key"));
        }
        let probes = rowid.iter().map(|index| (None, index)).chain(
            indexes
                .iter()
                .filter(|(id, index)| match indexed_by {
                    Some(named) => *id == named,
                    None if scan.source.not_indexed => {
                        !scan.table.has_rowid() && index.is_primary_key()
                    }
                    None => true,
                })
                .map(|(id, index)| (Some(*id), index)),
        );
        for (sort, (index_id, index)) in probes.enumerate() {
            if let Some(predicate) = &index.predicate {
                if !where_usable_partial_index(
                    self.context,
                    scan.cursor,
                    scan.source.join,
                    clause,
                    predicate,
                )? {
                    continue;
                }
            }
            if index.no_query {
                continue;
            }
            let useful_order = index_might_help_with_order_by(
                self.context,
                self.inputs.order_by,
                index,
                scan.cursor,
            )?;
            let sort_index = if useful_order { (sort + 1) as u8 } else { 0 };
            let rows = index.row_estimates[0];
            let mut prefix = Prefix {
                rows,
                prereq: scan.prereq,
                ..Prefix::default()
            };
            let subquery_order = if index_id.is_none() {
                match &scan.source.binding {
                    SourceBinding::Subquery(subquery)
                        if !subquery.select.flags.contains(SelectFlags::RECURSIVE) =>
                    {
                        Some(&subquery.select.order_by).filter(|order| !order.0.is_empty())
                    }
                    _ => None,
                }
            } else {
                None
            };
            let costs = BtreeCosts::new(index, scan.table)?;
            let probe = BtreeProbe {
                index,
                index_id,
                sort_index,
                subquery_order,
                costs,
            };
            if index_id.is_none() {
                prefix.flags = WHERE_IPK;
                let mut candidate = self.btree_candidate(scan, probe, prefix, &[])?;
                candidate.plan.run_cost = apply_cost_multiplier(rows.wrapping_add(16));
                self.adjust(scan, clause, &mut candidate, rows)?;
                if matches!(scan.source.binding, SourceBinding::Subquery(_)) {
                    if scan.source.via_coroutine {
                        candidate.plan.flags |= WHERE_COROUTINE;
                    }
                } else if scan.source.from_exists {
                    candidate.plan.output_rows = 0;
                }
                prefix.flags = candidate.plan.flags;
                if self.insert(clause, or_costs.as_deref_mut(), limit, candidate)? == Search::Limit
                {
                    return Ok(Search::Limit);
                }
            } else {
                let (flags, missing) = self.covering_flags(scan, clause, index)?;
                prefix.flags = WHERE_INDEXED | flags;
                let covering_scan = || -> DbResult<bool> {
                    if missing != 0
                        || index.unordered
                        || index.row_size_estimate >= scan.table.row_size_estimate
                        || self.control.contains(WhereFlags::ONEPASS_DESIRED)
                        || !Optimization::CoverIdxScan
                            .enabled(self.context.connection().disabled_optimizations)
                    {
                        return Ok(false);
                    }
                    let config = SQLITE3_CONFIG
                        .read()
                        .map_err(|_| internal("SQLite configuration lock poisoned"))?;
                    Ok(config.covering_index_scan)
                };
                if useful_order
                    || !scan.table.has_rowid()
                    || index.predicate.is_some()
                    || indexed_by.is_some()
                    || covering_scan()?
                {
                    let mut candidate = self.btree_candidate(scan, probe, prefix, &[])?;
                    let mut cost = rows.wrapping_add(costs.rows_factor);
                    if missing != 0 {
                        let mut lookups = rows.wrapping_add(16);
                        for term in &self.root.terms {
                            if !expr_covered_by_index(Some(&term.expr), scan.cursor, index) {
                                break;
                            }
                            let adjustment = if term.truth_prob <= 0 {
                                term.truth_prob
                            } else if term.operator & (WO_EQ | WO_IS) != 0 {
                                -20
                            } else {
                                -1
                            };
                            lookups = lookups.wrapping_add(adjustment);
                        }
                        cost = log_est_add(cost, lookups);
                    }
                    candidate.plan.run_cost = apply_cost_multiplier(cost);
                    self.adjust(scan, clause, &mut candidate, rows)?;
                    prefix.flags = candidate.plan.flags;
                    if !scan.source.join.contains(JoinType::RIGHT) || index.expressions.0.is_empty()
                    {
                        if scan.source.from_exists {
                            candidate.plan.output_rows = 0;
                        }
                        if self.insert(clause, or_costs.as_deref_mut(), limit, candidate)?
                            == Search::Limit
                        {
                            return Ok(Search::Limit);
                        }
                    }
                }
            }
            let mut classifications = 0;
            let search = self.where_loop_add_btree_index(
                scan,
                clause,
                probe,
                prefix,
                (or_costs.as_deref_mut(), limit),
                &mut classifications,
            )?;
            if classifications == SQLITE_BLDF1_INDEXED {
                if let Some(db) = scan.db {
                    self.context.mark_table_for_reanalysis(db, scan.id)?;
                    self.context.validate_planning_catalog()?;
                }
            }
            if search == Search::Limit {
                return Ok(search);
            }
        }
        Ok(Search::Continue)
    }

    fn btree_candidate(
        &mut self,
        scan: ScanTable<'_>,
        probe: BtreeProbe<'_>,
        prefix: Prefix,
        terms: &[Option<WhereTermRef>],
    ) -> DbResult<WhereLoop> {
        let mut candidate = where_loop_init();
        candidate.plan = scan.plan(prefix.flags, prefix.prereq);
        candidate.plan.output_rows = prefix.rows;
        candidate.plan.sort_index = probe.sort_index;
        candidate.plan.skipped = prefix.skipped;
        candidate.plan.detail = WhereLoopDetail::Btree(WhereBtreeLoop {
            equalities: prefix.equalities,
            bottom_width: prefix.bottom,
            top_width: prefix.top,
            distinct_columns: 0,
            index: probe.index_id,
            order_by: probe
                .subquery_order
                .map(|order| self.copy_order_by(order))
                .transpose()?,
        });
        where_loop_resize(&mut candidate, terms.len())?;
        candidate.terms.extend_from_slice(terms);
        Ok(candidate)
    }

    fn copy_order_by(&mut self, order: &ExprList) -> DbResult<ExprList> {
        let mut items = Vec::new();
        items.try_reserve_exact(order.0.len())?;
        for item in &order.0 {
            items.push(core::sqliteint::ExprListItem {
                expr: self.services.duplicate_expr(&item.expr)?,
                name: item.name.as_deref().map(copy_bytes).transpose()?,
                name_kind: item.name_kind,
                sort_flags: item.sort_flags,
                done: item.done,
                reusable: item.reusable,
                sorter_ref: item.sorter_ref,
                explicit_nulls_order: item.explicit_nulls_order,
                used: item.used,
                using_term: item.using_term,
                star_name: item.star_name,
                no_expand: item.no_expand,
                reference: item.reference,
            });
        }
        Ok(ExprList(items))
    }
}

impl ScanTable<'_> {
    fn plan(self, flags: u32, prereq: Bitmask) -> WhereLoopPlan {
        WhereLoopPlan {
            table: self.ordinal,
            mask_self: self.mask,
            prereq,
            flags,
            ..WhereLoopPlan::default()
        }
    }
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy.into_boxed_slice())
}

fn rowid_index(scan: ScanTable<'_>) -> DbResult<Index> {
    Ok(Index {
        name: Box::default(),
        columns: singleton(IndexedColumn::Rowid)?,
        row_estimates: {
            let mut rows = Vec::new();
            rows.try_reserve_exact(2)?;
            rows.extend([scan.table.row_estimate, 0]);
            rows
        },
        table: scan.id,
        affinities: Vec::new(),
        schema: scan.table.schema,
        sort_orders: Vec::new(),
        collations: Vec::new(),
        predicate: None,
        expressions: ExprList::default(),
        root: scan.table.root,
        row_size_estimate: 3,
        key_columns: 1,
        on_error: ConflictAction::Replace,
        kind: IndexKind::IntegerPrimaryKey,
        unordered: false,
        unique_not_null: false,
        resized: false,
        covering: false,
        no_skip_scan: false,
        has_stat1: false,
        no_query: false,
        ascending_key_bug: false,
        has_virtual_column: false,
        has_expression: false,
        not_indexed_columns: 0,
    })
}

fn singleton<T>(value: T) -> DbResult<Vec<T>> {
    let mut values = Vec::new();
    values.try_reserve_exact(1)?;
    values.push(value);
    Ok(values)
}

fn validate_index(index: &Index) -> DbResult<()> {
    let key = usize::from(index.key_columns);
    if key == 0 || key > index.columns.len() || index.row_estimates.len() <= key {
        return Err(internal("invalid index planning descriptor"));
    }
    Ok(())
}

#[derive(Clone, Copy, Default)]
struct Prefix {
    equalities: u16,
    skipped: u16,
    bottom: u16,
    top: u16,
    rows: LogEst,
    flags: u32,
    prereq: Bitmask,
    iterations: LogEst,
}

#[derive(Clone, Copy)]
struct BtreeCosts {
    log_size: LogEst,
    rows_factor: LogEst,
}

impl BtreeCosts {
    fn new(index: &Index, table: &PlanningTable) -> DbResult<Self> {
        let factor = if index.kind == IndexKind::IntegerPrimaryKey {
            16
        } else {
            if table.row_size_estimate <= 0 {
                return Err(internal("invalid table row-size estimate"));
            }
            1 + 15 * i32::from(index.row_size_estimate) / i32::from(table.row_size_estimate)
        };
        Ok(Self {
            log_size: estimate_log(index.row_estimates[0]),
            rows_factor: factor as LogEst,
        })
    }

    fn range(self, prefix: Prefix) -> LogEst {
        let mut run_cost = log_est_add(self.log_size, prefix.rows.wrapping_add(self.rows_factor));
        if prefix.flags & (WHERE_IDX_ONLY | WHERE_IPK | WHERE_EXPRIDX) == 0 {
            run_cost = log_est_add(run_cost, prefix.rows.wrapping_add(16));
        }
        apply_cost_multiplier(run_cost).wrapping_add(prefix.iterations)
    }
}

#[derive(Clone, Copy)]
struct BtreeProbe<'a> {
    index: &'a Index,
    index_id: Option<IndexId>,
    sort_index: u8,
    subquery_order: Option<&'a ExprList>,
    costs: BtreeCosts,
}

impl BtreeProbe<'_> {
    fn can_extend(self, prefix: Prefix) -> bool {
        let equalities = usize::from(prefix.equalities);
        prefix.flags & WHERE_TOP_LIMIT == 0
            && equalities < self.index.columns.len()
            && (equalities < usize::from(self.index.key_columns) || !self.index.is_primary_key())
    }

    fn estimate(self, field: usize) -> LogEst {
        // STAT1 describes the key prefix; appended primary-key columns
        // have zero-initialized estimates unless explicitly populated.
        self.index.row_estimates.get(field).copied().unwrap_or(0)
    }
}

struct IndexTermSearch<'a> {
    operator: u16,
    indexed_expression: Option<&'a Expr>,
    index_collation: Option<&'a [u8]>,
    affinity: Affinity,
    equivalent: [(CursorId, i16); 11],
    current: usize,
    count: usize,
    depth: usize,
    next: usize,
}

impl<'a> IndexTermSearch<'a> {
    fn new(
        enumeration: &mut Enumeration<'_, '_, '_, '_, '_>,
        scan: ScanTable<'_>,
        index: &'a Index,
        prefix: Prefix,
    ) -> DbResult<Self> {
        let field = usize::from(prefix.equalities);
        let mut col = index_column(index.columns[field])?;
        if scan
            .table
            .integer_primary_key_column
            .and_then(|col| i16::try_from(col).ok())
            == Some(col)
        {
            col = XN_ROWID;
        }
        let indexed_expression = if col == XN_EXPR {
            Some(index_expression(index, field)?)
        } else {
            None
        };
        let (index_collation, affinity) = if col == XN_ROWID {
            (None, Affinity::None)
        } else {
            (
                Some(key_collation(index, field)?),
                match indexed_expression {
                    Some(expr) => enumeration.affinity(expr)?,
                    None => table_affinity(scan.table, col)?,
                },
            )
        };
        let mut operator = if prefix.flags & WHERE_BTM_LIMIT != 0 {
            WO_LT | WO_LE
        } else {
            WO_EQ | WO_IN | RANGE_OPS | WO_ISNULL | WO_IS
        };
        if index.unordered {
            operator &= !RANGE_OPS;
        }
        let mut equivalent = [(CursorId(0), 0); 11];
        equivalent[0] = (scan.cursor, col);
        Ok(Self {
            operator,
            indexed_expression,
            index_collation,
            affinity,
            equivalent,
            current: 0,
            count: 1,
            depth: 0,
            next: 0,
        })
    }

    fn next(
        &mut self,
        enumeration: &mut Enumeration<'_, '_, '_, '_, '_>,
        clauses: Clauses<'_>,
    ) -> DbResult<Option<(WhereTermRef, bool)>> {
        while self.current < self.count {
            let (cursor, col) = self.equivalent[self.current];
            let mut view = clauses;
            for _ in 0..self.depth {
                view = *view.outer.expect("WHERE scan depth is valid");
            }
            let indices = view.indices();
            for (i, term) in view
                .clause
                .terms
                .iter()
                .enumerate()
                .take(indices.end)
                .skip(indices.start.max(self.next))
            {
                if term.left_cursor != Some(cursor)
                    || term.left_column() != Some(col)
                    || self.current > 0 && term.expr.flags.contains(ExprFlags::OUTER_ON)
                {
                    continue;
                }
                if col == XN_EXPR
                    && expr_compare_skip(
                        term.expr.left.as_deref(),
                        self.indexed_expression,
                        Some(cursor),
                    )? != ExprComparison::Equal
                {
                    continue;
                }
                if term.operator & WO_EQUIV != 0 && self.count < self.equivalent.len() {
                    let rhs = term
                        .expr
                        .right
                        .as_deref()
                        .map(|rhs| {
                            enumeration.context.with_collations(|_, collations| {
                                Ok(collations.expr_skip_collate_and_likely(rhs))
                            })
                        })
                        .transpose()?;
                    if let Some(pair) = rhs
                        .filter(|rhs| {
                            opcode(rhs) == TK_COLUMN && !rhs.flags.contains(ExprFlags::FIXED_COL)
                        })
                        .and_then(column)
                        .filter(|pair| !self.equivalent[..self.count].contains(pair))
                    {
                        let compatible = where_scan_equiv_coll_ok(
                            enumeration.context,
                            term,
                            self.index_collation,
                        )?;
                        if compatible {
                            self.equivalent[self.count] = pair;
                            self.count += 1;
                        }
                    }
                }
                if term.operator & self.operator == 0 {
                    continue;
                }
                if let Some(collation) = self
                    .index_collation
                    .filter(|_| term.operator & WO_ISNULL == 0)
                {
                    if !affinity_compatible(enumeration.comparison_affinity(term)?, self.affinity)
                        || !enumeration.index_term_collation_matches(term, collation)?
                    {
                        continue;
                    }
                }
                if term.operator & (WO_EQ | WO_IS) != 0
                    && term
                        .expr
                        .right
                        .as_deref()
                        .filter(|right| opcode(right) == TK_COLUMN)
                        .and_then(column)
                        == Some(self.equivalent[0])
                {
                    continue;
                }
                self.next = i + 1;
                return Ok(Some((
                    WhereTermRef {
                        outer_depth: self.depth,
                        term: i,
                    },
                    self.current > 0,
                )));
            }
            if view.outer.is_some() {
                self.depth += 1;
            } else {
                self.depth = 0;
                self.current += 1;
            }
            self.next = 0;
        }
        Ok(None)
    }
}

struct PrefixFrame<'a> {
    prefix: Prefix,
    terms_len: usize,
    scan: Option<IndexTermSearch<'a>>,
    insertion: Search,
    tried_skip: bool,
}

impl Enumeration<'_, '_, '_, '_, '_> {
    fn where_loop_add_btree_index(
        &mut self,
        scan: ScanTable<'_>,
        clauses: Clauses<'_>,
        probe: BtreeProbe<'_>,
        prefix: Prefix,
        (mut or_costs, limit): (Option<&mut WhereOrSet>, &mut u32),
        classifications: &mut u8,
    ) -> DbResult<Search> {
        let mut frames = singleton(PrefixFrame {
            prefix,
            terms_len: 0,
            scan: Some(IndexTermSearch::new(self, scan, probe.index, prefix)?),
            insertion: Search::Continue,
            tried_skip: false,
        })?;
        let mut terms: Vec<Option<WhereTermRef>> = Vec::new();
        while let Some(frame) = frames.last_mut() {
            let prefix = frame.prefix;
            let field = usize::from(prefix.equalities);
            terms.truncate(frame.terms_len);
            let next = match &mut frame.scan {
                Some(scan) => scan.next(self, clauses)?,
                None => None,
            };
            let Some((reference, transitive)) = next else {
                frame.scan = None;
                if !frame.tried_skip
                    && prefix.equalities == prefix.skipped
                    && field == terms.len()
                    && field + 1 < usize::from(probe.index.key_columns)
                    && probe.index.has_stat1
                    && !probe.index.no_skip_scan
                    && !scan.source.from_exists
                    && probe.estimate(field + 1) >= 42
                    && Optimization::SkipScan
                        .enabled(self.context.connection().disabled_optimizations)
                {
                    frame.tried_skip = true;
                    let steps = probe
                        .estimate(field)
                        .wrapping_sub(probe.estimate(field + 1));
                    let child = Prefix {
                        equalities: prefix.equalities + 1,
                        skipped: prefix.skipped + 1,
                        rows: prefix.rows.wrapping_sub(steps),
                        flags: prefix.flags | WHERE_SKIPSCAN,
                        iterations: prefix.iterations.wrapping_add(steps).wrapping_add(5),
                        ..prefix
                    };
                    terms.try_reserve(1)?;
                    terms.push(None);
                    frame.insertion = Search::Continue;
                    frames.try_reserve(1)?;
                    frames.push(PrefixFrame {
                        prefix: child,
                        terms_len: terms.len(),
                        scan: Some(IndexTermSearch::new(self, scan, probe.index, child)?),
                        insertion: Search::Continue,
                        tried_skip: false,
                    });
                } else {
                    let result = frame.insertion;
                    frames.pop();
                    if frames.is_empty() {
                        return Ok(result);
                    }
                }
                continue;
            };
            let term = clauses.term(reference);
            let op = term.operator & !WO_EQUIV;
            let col = index_column(probe.index.columns[field])?;
            let not_null = col == XN_ROWID
                || (col >= 0
                    && scan
                        .table
                        .columns
                        .get(col as usize)
                        .is_some_and(|column| column.not_null != ConflictAction::None));
            if (op == WO_ISNULL || term.flags & TERM_VNULL != 0) && not_null
                || term.prereq_right & scan.mask != 0
                || term.flags & TERM_LIKEOPT != 0 && op == WO_LT
                || !constraint_compatible_with_outer_join(term, scan.source)
            {
                continue;
            }
            *classifications |=
                if probe.index.is_unique() && field + 1 == usize::from(probe.index.key_columns) {
                    SQLITE_BLDF1_UNIQUE
                } else {
                    SQLITE_BLDF1_INDEXED
                };
            let mut child = Prefix {
                prereq: (prefix.prereq | term.prereq_right) & !scan.mask,
                ..prefix
            };
            let mut in_multiplier = 0;
            if op & WO_IN != 0 {
                match &term.expr.arguments {
                    ExprArguments::Select(_) => {
                        in_multiplier = 46;
                        let mut redundant = false;
                        for existing in terms.iter().flatten().map(|term| clauses.term(*term)) {
                            if Rc::ptr_eq(&existing.expr, &term.expr) {
                                in_multiplier = 0;
                                redundant |= existing.vector_field() == term.vector_field();
                            }
                        }
                        if redundant {
                            continue;
                        }
                    }
                    ExprArguments::List(list) => in_multiplier = log_est(list.0.len() as u64),
                    ExprArguments::None => {}
                }
                if probe.index.has_stat1 && probe.costs.log_size >= 10 {
                    let normal_scan = i32::from(probe.estimate(field))
                        + i32::from(estimate_log(in_multiplier))
                        + 10
                        < i32::from(in_multiplier) + i32::from(probe.costs.log_size);
                    if normal_scan {
                        if prefix.iterations < 2
                            && Optimization::SeekScan
                                .enabled(self.context.connection().disabled_optimizations)
                        {
                            child.flags |= WHERE_IN_SEEKSCAN;
                        } else {
                            continue;
                        }
                    }
                }
                child.flags |= WHERE_COLUMN_IN;
            } else if op & (WO_EQ | WO_IS) != 0 {
                child.flags |= WHERE_COLUMN_EQ;
                if col == XN_ROWID
                    || (col >= 0
                        && prefix.iterations == 0
                        && field + 1 == usize::from(probe.index.key_columns))
                {
                    if col == XN_ROWID
                        || probe.index.unique_not_null
                        || probe.index.key_columns == 1
                            && probe.index.is_unique()
                            && op & WO_EQ != 0
                    {
                        child.flags |= WHERE_ONEROW;
                    } else {
                        child.flags |= WHERE_UNQ_WANTED;
                    }
                }
                if transitive {
                    child.flags |= WHERE_TRANSCONS;
                }
            } else if op & WO_ISNULL != 0 {
                child.flags |= WHERE_COLUMN_NULL;
            }
            terms.try_reserve(2)?;
            terms.push(Some(reference));
            if op & RANGE_OPS != 0 {
                let width = where_range_vector_len(
                    self.context,
                    self.services,
                    scan.table,
                    scan.cursor,
                    probe.index,
                    field,
                    term,
                )?;
                let (lower, upper) = if op & (WO_GT | WO_GE) != 0 {
                    child.flags |= WHERE_COLUMN_RANGE | WHERE_BTM_LIMIT;
                    child.bottom = width;
                    let upper = if term.flags & TERM_LIKEOPT != 0 {
                        let next = WhereTermRef {
                            term: reference.term + 1,
                            ..reference
                        };
                        let paired = clauses
                            .at_depth(next.outer_depth)
                            .clause
                            .terms
                            .get(next.term)
                            .filter(|term| term.flags & TERM_LIKEOPT != 0 && term.operator == WO_LT)
                            .ok_or_else(|| internal("missing upper LIKE range term"))?;
                        terms.push(Some(next));
                        child.flags |= WHERE_TOP_LIMIT;
                        child.top = 1;
                        Some(paired)
                    } else {
                        None
                    };
                    (Some(term), upper)
                } else {
                    child.flags |= WHERE_COLUMN_RANGE | WHERE_TOP_LIMIT;
                    child.top = width;
                    let lower = if prefix.flags & WHERE_BTM_LIMIT != 0 {
                        terms[terms.len() - 2].map(|key| clauses.term(key))
                    } else {
                        None
                    };
                    (lower, Some(term))
                };
                child.rows = where_range_scan_est(prefix.rows, lower, upper);
            } else {
                child.equalities += 1;
                child.rows = if term.truth_prob <= 0 && col >= 0 {
                    prefix
                        .rows
                        .wrapping_add(term.truth_prob)
                        .wrapping_sub(in_multiplier)
                } else {
                    let rows = prefix.rows.wrapping_add(
                        probe
                            .estimate(field + 1)
                            .wrapping_sub(probe.estimate(field)),
                    );
                    if op & WO_ISNULL != 0 {
                        rows.wrapping_add(10)
                    } else {
                        rows
                    }
                };
            }
            child.iterations = child.iterations.wrapping_add(in_multiplier);
            let mut candidate = self.btree_candidate(scan, probe, child, &terms)?;
            candidate.plan.run_cost = probe.costs.range(child);
            candidate.plan.output_rows = candidate.plan.output_rows.wrapping_add(child.iterations);
            self.adjust(scan, clauses, &mut candidate, probe.estimate(0))?;
            if scan.source.from_exists {
                candidate.plan.output_rows = 0;
            }
            child.flags = candidate.plan.flags;
            frame.insertion = self.insert(clauses, or_costs.as_deref_mut(), limit, candidate)?;
            if frame.insertion == Search::Limit {
                // Stop siblings, but still extend this candidate and visit the skip-scan tail.
                frame.scan = None;
            }
            if probe.can_extend(child) {
                if child.equalities > 3 {
                    self.context.check_progress()?;
                }
                if op & RANGE_OPS != 0 {
                    child.rows = prefix.rows;
                }
                frames.try_reserve(1)?;
                frames.push(PrefixFrame {
                    prefix: child,
                    terms_len: terms.len(),
                    scan: Some(IndexTermSearch::new(self, scan, probe.index, child)?),
                    insertion: Search::Continue,
                    tried_skip: false,
                });
            }
        }
        Ok(Search::Continue)
    }
}

fn is_limit_term(term: &WhereTerm) -> bool {
    matches!(
        term.match_op,
        INDEX_CONSTRAINT_LIMIT | INDEX_CONSTRAINT_OFFSET
    )
}

fn all_constraints_used(usage: &[VtabConstraintUse]) -> bool {
    usage.iter().all(|entry| entry.argument.is_some())
}

struct VirtualConstraint<'a> {
    reference: WhereTermRef,
    term: &'a WhereTerm,
    column: i32,
    op: u8,
    no_omit: bool,
    supports_in: bool,
}

struct VirtualInput<'a> {
    constraints: Vec<VirtualConstraint<'a>>,
    order: Vec<VtabOrderTerm>,
    distinct: VtabDistinct,
    columns_used: Bitmask,
    instance: VirtualTableId,
    db: DbId,
}

#[derive(Clone, Copy)]
struct VirtualAttempt {
    available: Bitmask,
    exclude_in: bool,
    limit_terms: bool,
}

#[derive(Debug)]
enum VirtualReply {
    Rejected,
    RetryWithoutLimit,
    Candidate {
        candidate: WhereLoop,
        scalar_in: bool,
    },
}

fn virtual_plan(
    scan: ScanTable<'_>,
    input: &VirtualInput<'_>,
    request: &[VtabConstraint<'_>],
    mut plan: VtabPlan,
) -> DbResult<VirtualReply> {
    let malfunction = || {
        DbError::new(
            ResultCode::ERROR,
            format!(
                "{}.xBestIndex malfunction",
                String::from_utf8_lossy(&scan.table.name),
            ),
        )
    };
    if plan.usage.len() != input.constraints.len() {
        return Err(malfunction());
    }
    let mut candidate = where_loop_init();
    candidate.plan = scan.plan(WHERE_VIRTUALTABLE, scan.prereq);
    where_loop_resize(&mut candidate, input.constraints.len())?;
    candidate.terms.resize(input.constraints.len(), None);
    let mut detail = WhereVtabLoop::default();
    let mut scalar_in = false;
    let mut length = 0;
    for (i, (entry, usage)) in input.constraints.iter().zip(&plan.usage).enumerate() {
        let Some(arg) = usage.argument else { continue };
        let slot = (arg.get() - 1) as usize;
        if slot >= candidate.terms.len() || candidate.terms[slot].is_some() || !request[i].usable {
            return Err(malfunction());
        }
        candidate.plan.prereq |= entry.term.prereq_right;
        candidate.terms[slot] = Some(entry.reference);
        length = length.max(slot + 1);
        if usage.omit {
            if i < u16::BITS as usize && slot < u16::BITS as usize && !entry.no_omit {
                detail.omit_mask |= 1 << slot;
            }
            if entry.term.match_op == INDEX_CONSTRAINT_OFFSET {
                detail.omit_offset = true;
            }
        }
        if usage.all_in && entry.supports_in && slot < u32::BITS as usize {
            detail.handle_in |= 1 << slot;
        } else if entry.term.operator & WO_IN != 0 {
            scalar_in = true;
            plan.order_consumed = false;
            plan.unique = false;
        }
        if is_limit_term(entry.term) && (scalar_in || !all_constraints_used(&plan.usage[..i])) {
            return Ok(VirtualReply::RetryWithoutLimit);
        }
    }
    candidate.terms.truncate(length);
    if candidate.terms.iter().any(Option::is_none) {
        return Err(malfunction());
    }
    detail.index_number = plan.index_number;
    detail.index_string = plan.index_string;
    detail.hex_index_number = plan.explain_index_hex;
    detail.ordered = if plan.order_consumed {
        input.order.len() as i8
    } else {
        0
    };
    if plan.unique {
        candidate.plan.flags |= WHERE_ONEROW;
    }
    candidate.plan.run_cost = log_est_from_double(plan.estimated_cost);
    candidate.plan.output_rows = log_est(plan.estimated_rows as u64);
    candidate.plan.detail = WhereLoopDetail::Virtual(detail);
    Ok(VirtualReply::Candidate {
        candidate,
        scalar_in,
    })
}

impl Enumeration<'_, '_, '_, '_, '_> {
    fn virtual_constraints<'a>(
        scan: ScanTable<'_>,
        clauses: Clauses<'a>,
    ) -> DbResult<Vec<VirtualConstraint<'a>>> {
        let mut constraints = Vec::new();
        for (reference, term) in clauses.terms() {
            if term.left_cursor != Some(scan.cursor)
                || term.prereq_right & scan.unusable != 0
                || term.flags & TERM_VNULL != 0
                || !constraint_compatible_with_outer_join(term, scan.source)
            {
                continue;
            }
            let Some(col) = term.left_column() else {
                continue;
            };
            let operator = term.operator & !WO_EQUIV;
            let vector_range = match term.expr.right.as_deref() {
                Some(rhs) if operator & RANGE_OPS != 0 => expr_vector_size(rhs)? > 1,
                _ => false,
            };
            let op = match operator {
                WO_EQ | WO_IN => WO_EQ as u8,
                WO_LT if vector_range => WO_LE as u8,
                WO_GT if vector_range => WO_GE as u8,
                WO_LT | WO_LE | WO_GT | WO_GE => operator as u8,
                WO_AUX => term.match_op,
                WO_IS => INDEX_CONSTRAINT_IS,
                WO_ISNULL => INDEX_CONSTRAINT_ISNULL,
                0 => continue,
                _ => return Err(internal("invalid virtual-table constraint operator")),
            };
            let supports_in = constraints.len() < u32::BITS as usize
                && operator == WO_IN
                && term.flags & TERM_SLICE == 0;
            constraints.try_reserve(1)?;
            constraints.push(VirtualConstraint {
                reference,
                term,
                column: i32::from(col),
                op,
                no_omit: vector_range,
                supports_in,
            });
        }
        Ok(constraints)
    }

    fn virtual_input<'q>(
        &mut self,
        scan: ScanTable<'_>,
        clauses: Clauses<'q>,
    ) -> DbResult<VirtualInput<'q>> {
        let constraints = Self::virtual_constraints(scan, clauses)?;
        let (order, distinct) = Self::virtual_order(scan, self.inputs.order_by, self.control)?;
        let mut columns_used = scan.source.col_used;
        if !scan.table.has_rowid() {
            let mut found = false;
            for &id in &scan.table.indexes {
                let index = self.context.catalog_index(scan.catalog_db()?, id)?;
                if index.is_primary_key() {
                    for col in &index.columns[..usize::from(index.key_columns)] {
                        let IndexedColumn::Column(col) = *col else {
                            return Err(internal("invalid virtual-table primary key column"));
                        };
                        columns_used |= 1 << col.min(63);
                    }
                    found = true;
                    break;
                }
            }
            if !found {
                return Err(internal("WITHOUT ROWID virtual table has no primary key"));
            }
        }
        Ok(VirtualInput {
            constraints,
            order,
            distinct,
            columns_used,
            db: scan.catalog_db()?,
            instance: scan
                .virtual_instance
                .ok_or_else(|| internal("missing connected virtual table"))?,
        })
    }

    fn virtual_order(
        scan: ScanTable<'_>,
        order_by: Option<&ExprList>,
        control: WhereFlags,
    ) -> DbResult<(Vec<VtabOrderTerm>, VtabDistinct)> {
        let mut order = Vec::new();
        let Some(order_by) = order_by else {
            return Ok((order, VtabDistinct::Ordered));
        };
        for item in &order_by.0 {
            let expr = &item.expr;
            if constant_expression(expr)? {
                continue;
            }
            if item.sort_flags.contains(SortFlags::BIG_NULL) {
                return Ok((Vec::new(), VtabDistinct::Ordered));
            }
            let collate = opcode(expr) == TK_COLLATE;
            let key = if collate {
                expr.left
                    .as_deref()
                    .ok_or_else(|| internal("ORDER BY COLLATE has no operand"))?
            } else {
                expr
            };
            let Some((_, col)) = column(key)
                .filter(|&(cursor, _)| cursor == scan.cursor && opcode(key) == TK_COLUMN)
            else {
                return Ok((Vec::new(), VtabDistinct::Ordered));
            };
            if collate && col >= 0 {
                let coll = scan
                    .table
                    .columns
                    .get(col as usize)
                    .ok_or_else(|| internal("virtual ORDER BY column out of range"))?
                    .collation
                    .as_deref()
                    .unwrap_or(BINARY);
                let requested =
                    token(expr).ok_or_else(|| internal("ORDER BY COLLATE has no name"))?;
                if !requested.eq_ignore_ascii_case(coll) {
                    return Ok((Vec::new(), VtabDistinct::Ordered));
                }
            }
            order.try_reserve(1)?;
            order.push(VtabOrderTerm {
                column: i32::from(col),
                descending: item.sort_flags.contains(SortFlags::DESC),
            });
        }
        let sort_by_group = control.contains(WhereFlags::SORT_BY_GROUP);
        let distinct = if control.contains(WhereFlags::DISTINCT_BY) && !scan.source.rowid_used {
            if sort_by_group {
                VtabDistinct::OrderedDistinct
            } else {
                VtabDistinct::Distinct
            }
        } else if control.contains(WhereFlags::GROUP_BY) {
            if sort_by_group {
                VtabDistinct::Ordered
            } else {
                VtabDistinct::Grouped
            }
        } else if control.contains(WhereFlags::WANT_DISTINCT) {
            VtabDistinct::OrderedDistinct
        } else {
            VtabDistinct::Ordered
        };
        Ok((order, distinct))
    }

    fn where_loop_add_virtual_one(
        &mut self,
        scan: ScanTable<'_>,
        input: &VirtualInput<'_>,
        constraints: &mut Vec<VtabConstraint<'_>>,
        attempt: VirtualAttempt,
        or_costs: Option<&mut WhereOrSet>,
        limit: &mut u32,
    ) -> DbResult<(Search, Bitmask, bool, bool)> {
        for (entry, constraint) in input.constraints.iter().zip(constraints.iter_mut()) {
            constraint.usable = is_subset(entry.term.prereq_right, attempt.available)
                && !(attempt.exclude_in && entry.term.operator & WO_IN != 0
                    || !attempt.limit_terms && is_limit_term(entry.term));
        }
        let request = VtabPlanRequest {
            constraints,
            order_by: &input.order,
            columns_used: input.columns_used,
            distinct: input.distinct,
        };
        let expr = |index| virtual_constraint_term(&input.constraints, index).map(|term| &*term.expr);
        let plan = self.context.best_index_scoped(
            input.db,
            input.instance,
            request,
            |index| Ok(expr(index)?.right.as_deref()),
            |index, parse, host| resolve_term_collation(parse, host, expr(index)?, copy_bytes),
        );
        let reply = match plan {
            Ok(plan) => virtual_plan(scan, input, constraints, plan)?,
            Err(error) if error.code == ResultCode::CONSTRAINT => VirtualReply::Rejected,
            Err(error) => return Err(error),
        };
        match reply {
            VirtualReply::Rejected => Ok((Search::Continue, 0, false, false)),
            VirtualReply::RetryWithoutLimit => Ok((Search::Continue, 0, false, true)),
            VirtualReply::Candidate {
                candidate,
                scalar_in,
            } => {
                let extra = candidate.plan.prereq & !scan.prereq;
                let search =
                    where_loop_insert(self.loops, or_costs, limit, candidate, |_, _| false)?;
                Ok((search, extra, scalar_in, false))
            }
        }
    }

    fn where_loop_add_virtual(
        &mut self,
        scan: ScanTable<'_>,
        clauses: Clauses<'_>,
        mut or_costs: Option<&mut WhereOrSet>,
        limit: &mut u32,
    ) -> DbResult<Search> {
        let input = self.virtual_input(scan, clauses)?;
        let mut constraints = Vec::new();
        constraints.try_reserve_exact(input.constraints.len())?;
        constraints.extend(input.constraints.iter().map(|entry| VtabConstraint {
            column: entry.column,
            op: entry.op,
            usable: false,
            rhs: None,
            supports_in: entry.supports_in,
        }));
        let mut run = |available, exclude_in, limit_terms| {
            self.where_loop_add_virtual_one(
                scan,
                &input,
                &mut constraints,
                VirtualAttempt {
                    available,
                    exclude_in,
                    limit_terms,
                },
                or_costs.as_deref_mut(),
                limit,
            )
        };
        let (mut search, mut best, mut scalar_in, retry) = run(Bitmask::MAX, false, true)?;
        if retry {
            (search, best, scalar_in, _) = run(Bitmask::MAX, false, false)?;
        }
        if search == Search::Limit || best == 0 && !scalar_in {
            return Ok(search);
        }
        let mut seen_zero = false;
        let mut seen_zero_no_in = false;
        let mut best_no_in = 0;
        if scalar_in {
            (search, best_no_in, _, _) = run(Bitmask::MAX, true, false)?;
            seen_zero = best_no_in == 0;
            seen_zero_no_in = seen_zero;
        }
        let mut previous = 0;
        while search == Search::Continue {
            let Some(next) = input
                .constraints
                .iter()
                .map(|entry| entry.term.prereq_right & !scan.prereq)
                .filter(|&prereq| prereq > previous && prereq < Bitmask::MAX)
                .min()
            else {
                break;
            };
            previous = next;
            if next != best && next != best_no_in {
                let (outcome, extra, uses_in, _) = run(next | scan.prereq, false, false)?;
                search = outcome;
                if extra == 0 {
                    seen_zero = true;
                    seen_zero_no_in |= !uses_in;
                }
            }
        }
        if search == Search::Continue && !seen_zero {
            let uses_in;
            (search, _, uses_in, _) = run(scan.prereq, false, false)?;
            seen_zero_no_in |= !uses_in;
        }
        if search == Search::Continue && !seen_zero_no_in {
            (search, _, _, _) = run(scan.prereq, true, false)?;
        }
        Ok(search)
    }

    fn where_loop_add_or(
        &mut self,
        scan: ScanTable<'_>,
        clauses: Clauses<'_>,
        mut or_costs: Option<&mut WhereOrSet>,
        limit: &mut u32,
    ) -> DbResult<Search> {
        if scan.source.join.contains(JoinType::RIGHT) {
            return Ok(Search::Continue);
        }
        for term in clauses.indices() {
            let where_term = &clauses.clause.terms[term];
            let WhereTermDetail::Or(or) = &where_term.detail else {
                continue;
            };
            if where_term.operator & WO_OR == 0
                || or.indexable & scan.mask == 0
                || !correct_outer_on(&where_term.expr, scan.cursor)
            {
                continue;
            }
            let mut sum = None;
            let mut arm_limit = *limit;
            for (position, arm) in or.clause.terms.iter().enumerate() {
                let child = match &arm.detail {
                    WhereTermDetail::And(and) if arm.operator & WO_AND != 0 => Clauses {
                        clause: &and.clause,
                        outer: and.clause.uses_outer.then_some(&clauses),
                        single: None,
                    },
                    _ if arm.left_cursor == Some(scan.cursor) => Clauses {
                        clause: &or.clause,
                        outer: Some(&clauses),
                        single: Some(position),
                    },
                    _ => continue,
                };
                let mut costs = WhereOrSet::default();
                let search = self.table_loops(scan, child, Some(&mut costs), &mut arm_limit)?;
                if search == Search::Limit {
                    return Ok(search);
                }
                if costs.len == 0 {
                    sum = None;
                    break;
                }
                sum = Some(match sum {
                    None => costs,
                    Some(previous) => combine_or_costs(&previous, &costs),
                });
            }
            if let Some(sum) = sum {
                for cost in &sum.entries[..sum.len] {
                    let mut candidate = where_loop_init();
                    candidate.plan = scan.plan(WHERE_MULTI_OR, cost.prereq);
                    candidate.plan.run_cost = cost.run_cost.wrapping_add(1);
                    candidate.plan.output_rows = cost.output_rows;
                    where_loop_resize(&mut candidate, 1)?;
                    candidate.terms.push(Some(WhereTermRef {
                        outer_depth: 0,
                        term,
                    }));
                    if self.insert(clauses, or_costs.as_deref_mut(), limit, candidate)?
                        == Search::Limit
                    {
                        return Ok(Search::Limit);
                    }
                }
            }
        }
        Ok(Search::Continue)
    }

    fn table_loops(
        &mut self,
        scan: ScanTable<'_>,
        clauses: Clauses<'_>,
        mut or_costs: Option<&mut WhereOrSet>,
        limit: &mut u32,
    ) -> DbResult<Search> {
        let search = if scan.table.is_virtual {
            self.where_loop_add_virtual(scan, clauses, or_costs.as_deref_mut(), limit)?
        } else {
            self.where_loop_add_btree(scan, clauses, or_costs.as_deref_mut(), limit)?
        };
        if search == Search::Continue
            && (clauses.single.is_none() && (clauses.clause.has_or || or_costs.is_some()))
        {
            return self.where_loop_add_or(scan, clauses, or_costs, limit);
        }
        Ok(search)
    }

    fn all(&mut self, sources: &[SrcItem], masks: &WhereMaskSet) -> DbResult<()> {
        let mut prereq = 0;
        let mut prior = 0;
        let mut past_right = false;
        let mut has_right_or_cross = false;
        let clauses = Clauses {
            clause: self.root,
            outer: None,
            single: None,
        };
        let mut limit = SQLITE_QUERY_PLANNER_LIMIT;
        for (ordinal, source) in sources.iter().enumerate() {
            limit += SQLITE_QUERY_PLANNER_LIMIT_INCR;
            let cursor = source_cursor(source)?;
            let mask = masks.bit_for(cursor);
            if mask == 0 {
                return Err(internal("WHERE source missing from planner mask"));
            }
            if past_right
                || source
                    .join
                    .intersects(OUTER_OR_CROSS.union(JoinType::LEFT_OF_RIGHT_JOIN))
            {
                has_right_or_cross |= source
                    .join
                    .intersects(JoinType::LEFT_OF_RIGHT_JOIN.union(JoinType::CROSS));
                prereq |= prior;
                past_right = source.join.contains(JoinType::RIGHT);
            } else if source.from_exists {
                for term in &self.root.terms[..self.root.base_terms] {
                    if mask & term.prereq_all != 0 {
                        prereq |= term.prereq_all & (mask - 1);
                    }
                }
            } else if !has_right_or_cross {
                prereq = 0;
            }
            let id = source
                .table
                .ok_or_else(|| internal("unresolved WHERE source table"))?;
            let (db, instance, table) = if CompileContext::is_transient_table_id(id) {
                (None, None, self.context.transient_table_owned(id)?)
            } else {
                let db = self.services.database_for_table(self.context, id)?;
                let instance = if self.context.catalog_table(db, id)?.is_virtual() {
                    Some(self.context.connect_vtab(db, id)?)
                } else {
                    None
                };
                self.context.validate_planning_catalog()?;
                (Some(db), instance, self.context.catalog_table_owned(db, id)?)
            };
            let mut unusable = 0;
            if table.is_virtual {
                for rhs in &sources[ordinal + 1..] {
                    if rhs.join.intersects(OUTER_OR_CROSS) {
                        unusable |= masks.bit_for(source_cursor(rhs)?);
                    }
                }
            }
            let scan = ScanTable {
                source,
                table: &table,
                id,
                db,
                cursor,
                ordinal: ordinal as u8,
                mask,
                prereq,
                unusable,
                virtual_instance: instance,
            };
            if self.table_loops(scan, clauses, None, &mut limit)? == Search::Limit {
                self.context.log_planner_search_limit()?;
            }
            prior |= mask;
        }
        Ok(())
    }
}

fn virtual_constraint_term<'a>(
    constraints: &[VirtualConstraint<'a>],
    ordinal: usize,
) -> DbResult<&'a WhereTerm> {
    constraints
        .get(ordinal)
        .map(|entry| entry.term)
        .ok_or_else(|| internal("virtual-table constraint ordinal out of range"))
}

fn combine_or_costs(left: &WhereOrSet, right: &WhereOrSet) -> WhereOrSet {
    let mut sum = WhereOrSet::default();
    for a in &left.entries[..left.len] {
        for b in &right.entries[..right.len] {
            where_or_insert(
                &mut sum,
                WhereOrCost {
                    prereq: a.prereq | b.prereq,
                    run_cost: log_est_add(a.run_cost, b.run_cost),
                    output_rows: log_est_add(a.output_rows, b.output_rows),
                },
            );
        }
    }
    sum
}

/// Enumerate loops before any level retains a loop ID. OR-subclause planning
/// can request fewer levels than there are FROM entries.
pub(crate) fn where_loop_add_all(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut dyn ExprEmitServices,
    inputs: &WhereInputs<'_>,
    occurrences: Option<&WherePredicateOccurrences<'_>>,
    info: &mut WhereInfo,
    level_count: usize,
) -> DbResult<()> {
    let sources = inputs
        .source
        .0
        .get(..level_count)
        .ok_or_else(|| internal("WHERE level count exceeds source count"))?;
    let mut heuristic_terms = Vec::new();
    let mut enumeration = Enumeration {
        context,
        services,
        inputs,
        root: &info.clause,
        occurrences,
        loops: &mut info.loops,
        heuristic_terms: &mut heuristic_terms,
        control: info.control,
    };
    let result = enumeration.all(sources, &info.masks);
    for index in heuristic_terms {
        info.clause.terms[index].flags |= TERM_HEURTRUTH;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::super::emit::tests::{column as test_column, prepare, Host, Services};
    use super::*;
    use core::sqliteint::{ExprListItem, ExprListRef, SchemaId, SchemaRoot, SrcList};

    fn reference(term: usize) -> WhereTermRef {
        WhereTermRef {
            outer_depth: 0,
            term,
        }
    }

    fn term(operator: u16, prob: LogEst, prerequisites: Bitmask) -> WhereTerm {
        WhereTerm {
            expr: Rc::new(Expr::new(ExprOp::Token(TK_EQ), ExprOrigin::Offset(0))),
            predicate_id: None,
            truth_prob: prob,
            flags: 0,
            operator,
            children: 0,
            match_op: 0,
            parent: None,
            left_cursor: Some(CursorId(9)),
            detail: WhereTermDetail::Column {
                column: 0,
                field: 0,
            },
            prereq_right: prerequisites,
            prereq_all: prerequisites | 1,
        }
    }

    fn table() -> PlanningTable {
        PlanningTable {
            name: Box::from(&b"data"[..]),
            columns: Vec::new(),
            indexes: Vec::new(),
            root: SchemaRoot::Page(2),
            schema: SchemaId(1),
            flags: TableFlags::default(),
            integer_primary_key_column: None,
            non_virtual_columns: 0,
            row_estimate: 100,
            row_size_estimate: 20,
            is_view: false,
            is_virtual: false,
        }
    }

    fn scan<'a>(source: &'a SrcItem, table: &'a PlanningTable) -> ScanTable<'a> {
        ScanTable {
            source,
            table,
            id: TableId(8),
            db: Some(DbId::MAIN),
            cursor: CursorId(9),
            ordinal: 0,
            mask: 1,
            prereq: 0,
            unusable: 0,
            virtual_instance: None,
        }
    }

    fn candidate(flags: u32, prereq: Bitmask, run_cost: LogEst, output_rows: LogEst) -> WhereLoop {
        WhereLoop {
            plan: WhereLoopPlan {
                flags,
                prereq,
                run_cost,
                output_rows,
                ..WhereLoopPlan::default()
            },
            terms: vec![Some(reference(0))],
        }
    }

    #[test]
    fn real_index_replaces_an_auto_index_and_other_dominated_loops() {
        let mut automatic = candidate(WHERE_AUTO_INDEX, 0b110, 20, 20);
        automatic.plan.setup_cost = 100;
        let expensive = candidate(WHERE_IPK, 0b100, 100, 70);
        let mut ordered = candidate(WHERE_INDEXED, 0b100, 100, 70);
        ordered.plan.sort_index = 2;
        let mut loops = vec![automatic, expensive, ordered];
        let mut remaining = 2;
        let permanent = candidate(WHERE_INDEXED | WHERE_COLUMN_EQ, 0, 40, 30);
        assert_eq!(
            where_loop_insert(&mut loops, None, &mut remaining, permanent, |a, b| a == b).unwrap(),
            Search::Continue
        );
        assert_eq!(loops.len(), 2);
        assert_eq!(loops[0].plan.flags, WHERE_INDEXED | WHERE_COLUMN_EQ);
        assert_eq!(loops[1].plan.sort_index, 2);
        let inferior = candidate(WHERE_IPK, 0b100, 70, 50);
        where_loop_insert(&mut loops, None, &mut remaining, inferior, |a, b| a == b).unwrap();
        assert_eq!(loops.len(), 2);
    }

    #[test]
    fn better_index_prefix_cannot_be_costed_worse_than_its_subset() {
        let mut old = candidate(WHERE_INDEXED, 0b10, 40, 50);
        let mut new = candidate(WHERE_INDEXED, 0b10, 70, 45);
        old.plan.detail = WhereLoopDetail::Btree(WhereBtreeLoop {
            index: Some(IndexId(5)),
            equalities: 1,
            ..WhereBtreeLoop::default()
        });
        new.plan.detail = WhereLoopDetail::Btree(WhereBtreeLoop {
            index: Some(IndexId(5)),
            equalities: 2,
            ..WhereBtreeLoop::default()
        });
        new.terms.push(Some(reference(1)));
        where_loop_adjust_cost(&[old], &mut new, |a, b| a == b);
        assert_eq!((new.plan.run_cost, new.plan.output_rows), (40, 45));
    }

    #[test]
    fn or_costs_union_dependencies_and_drop_partial_results_at_search_limit() {
        let mut left = WhereOrSet::default();
        for (prereq, run_cost) in [(0b10, 30), (0b100, 20), (0b110, 40)] {
            where_or_insert(
                &mut left,
                WhereOrCost {
                    prereq,
                    run_cost,
                    output_rows: 10,
                },
            );
        }
        let mut right = WhereOrSet::default();
        where_or_insert(
            &mut right,
            WhereOrCost {
                prereq: 0b1000,
                run_cost: 20,
                output_rows: 10,
            },
        );
        let mut total = combine_or_costs(&left, &right);
        assert_eq!(total.len, 2);
        assert_eq!(
            (total.entries[0].prereq, total.entries[0].run_cost),
            (0b1010, 36)
        );
        assert_eq!(
            (total.entries[1].prereq, total.entries[1].output_rows),
            (0b1100, 20)
        );
        let mut loops = Vec::new();
        assert_eq!(
            where_loop_insert(
                &mut loops,
                Some(&mut total),
                &mut 0,
                candidate(WHERE_MULTI_OR, 0, 30, 30),
                |a, b| a == b,
            )
            .unwrap(),
            Search::Limit
        );
        assert_eq!(total.len, 0);
        assert!(loops.is_empty());
    }

    #[test]
    fn range_and_pattern_estimates_preserve_sqlite_boundaries() {
        let lower = term(WO_GT, 1, 0);
        let upper = term(WO_LE, 1, 0);
        let hinted = term(WO_GT, -6, 0);
        let mut synthetic_null = term(WO_GT, 1, 0);
        synthetic_null.flags = TERM_VNULL;
        assert_eq!(where_range_scan_est(100, Some(&lower), None), 80);
        assert_eq!(where_range_scan_est(100, Some(&lower), Some(&upper)), 40);
        assert_eq!(where_range_scan_est(100, Some(&hinted), Some(&upper)), 74);
        assert_eq!(where_range_scan_est(100, Some(&synthetic_null), None), 99);
        assert_eq!(where_range_scan_est(10, Some(&lower), Some(&upper)), 8);
        assert_eq!(
            expr_node_pattern_length_est(b"ab*?[x-z]cd\0ignored", false),
            5
        );
        assert_eq!(expr_node_pattern_length_est(b"a%_bc", true), 3);
    }

    fn int_expression(value: u32) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
        expr.literal = ExprLiteral::Integer(value);
        expr
    }

    fn col_expression(cursor: i32, index: i16) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.table_or_register = cursor;
        expr.column_or_variable = index;
        expr
    }

    fn partial_predicate(cursor: i32) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(TK_EQ), ExprOrigin::Offset(0));
        expr.left = Some(Box::new(col_expression(cursor, 1)));
        expr.right = Some(Box::new(int_expression(7)));
        expr
    }

    fn order_item(expr: Expr) -> ExprListItem {
        ExprListItem {
            expr,
            name: None,
            name_kind: Default::default(),
            sort_flags: SortFlags::default(),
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

    #[test]
    fn index_affinity_and_fields_follow_register_backed_rows() {
        let mut host = Host::new();
        prepare(&mut host, |context| {
            let mut selected = int_expression(7);
            selected.affinity = Affinity::Integer;
            let mut scalar = Expr::new(ExprOp::Register, ExprOrigin::Offset(0));
            scalar.op2 = TK_SELECT;
            scalar.arguments = ExprArguments::Select(Box::new(Select {
                result: ExprList(vec![order_item(selected)]),
                ..Select::default()
            }));
            let mut comparison = term(WO_EQ, 1, 0);
            let mut eq = partial_predicate(9);
            eq.right = Some(Box::new(scalar));
            comparison.expr = Rc::new(eq);
            let source = SrcList::default();
            let clause = WhereClause::default();
            let mut enumeration = Enumeration {
                context,
                services: &mut Services,
                inputs: &WhereInputs {
                    source: &source,
                    order_by: None,
                    result: None,
                    select: None,
                },
                root: &clause,
                occurrences: None,
                loops: &mut Vec::new(),
                heuristic_terms: &mut Vec::new(),
                control: WhereFlags::default(),
            };
            let affinity = enumeration.comparison_affinity(&comparison)?;
            assert!(affinity_compatible(affinity, Affinity::Integer));
            assert!(!affinity_compatible(affinity, Affinity::Text));

            let mut row = Expr::new(ExprOp::Register, ExprOrigin::Offset(0));
            row.op2 = TK_VECTOR;
            row.arguments = ExprArguments::List(ExprList(vec![
                order_item(int_expression(3)),
                order_item(int_expression(9)),
            ]));
            assert_eq!(expr_vector_size(&row)?, 2);
            assert!(matches!(
                vector_field(&row, 1).unwrap().literal,
                ExprLiteral::Integer(9)
            ));
            let mut select_row = row;
            select_row.op2 = TK_SELECT;
            let ExprArguments::List(result) = select_row.arguments else {
                unreachable!()
            };
            select_row.arguments = ExprArguments::Select(Box::new(Select {
                result,
                ..Select::default()
            }));
            assert_eq!(expr_vector_size(&select_row)?, 2);
            assert!(matches!(
                vector_field(&select_row, 1).unwrap().literal,
                ExprLiteral::Integer(9)
            ));
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn exhausted_prefix_still_checks_progress_in_extensions_and_skip_scans() {
        check_exhausted_prefix_progress(false);
        check_exhausted_prefix_progress(true);
    }

    fn check_exhausted_prefix_progress(skip_scan: bool) {
        let error = DbError::new(ResultCode::INTERRUPT, "planner progress interrupted");
        let mut host = Host::new();
        host.progress_error = Some(error.clone());
        let result = prepare(&mut host, |context| {
            let source = SrcList(vec![SrcItem::default()]);
            let mut table = table();
            table.columns = vec![test_column(core::sqliteint::ColumnFlags::default()); 5];
            let scan = scan(&source.0[0], &table);
            let mut index = rowid_index(scan)?;
            index.columns = (0..5).map(IndexedColumn::Column).collect();
            index.collations = (0..5).map(|_| KeyCollation::IntrinsicBinary).collect();
            index.key_columns = 5;
            index.row_estimates = vec![100, 80, 60, 40, 20, 0];
            index.has_stat1 = skip_scan;
            let probe = BtreeProbe {
                index: &index,
                index_id: None,
                sort_index: 0,
                subquery_order: None,
                costs: BtreeCosts::new(&index, &table)?,
            };
            let mut clause = WhereClause::default();
            for col in 0..4 {
                let upper_bound = skip_scan && col == 0;
                let mut constraint = term(if upper_bound { WO_LT } else { WO_EQ }, 1, 0);
                constraint.detail = WhereTermDetail::Column { column: col, field: 0 };
                let mut expr = partial_predicate(9);
                if upper_bound {
                    expr.op = ExprOp::Token(syntax::parse::TK_LT);
                }
                expr.left = Some(Box::new(col_expression(9, col)));
                constraint.expr = Rc::new(expr);
                clause.terms.push(constraint);
            }
            let mut enumeration = Enumeration {
                context,
                services: &mut Services,
                inputs: &WhereInputs {
                    source: &source,
                    order_by: None,
                    result: None,
                    select: None,
                },
                root: &clause,
                occurrences: None,
                loops: &mut Vec::new(),
                heuristic_terms: &mut Vec::new(),
                control: WhereFlags::default(),
            };
            // In the skip-scan case the rejected upper bound cannot extend.
            let mut budget = if skip_scan { 0 } else { 3 };
            let outcome = enumeration.where_loop_add_btree_index(
                scan,
                Clauses {
                    clause: &clause,
                    single: None,
                    outer: None,
                },
                probe,
                Prefix {
                    rows: 100,
                    flags: WHERE_INDEXED,
                    ..Prefix::default()
                },
                (None, &mut budget),
                &mut 0,
            );
            assert_eq!(budget, 0);
            outcome.map(drop)
        });
        assert_eq!(result.err(), Some(error));
    }

    #[test]
    fn only_the_original_predicate_occurrence_can_be_ignored_for_covering() {
        let source = SrcItem::default();
        let table = table();
        let mut index = rowid_index(scan(&source, &table)).unwrap();
        index.columns = vec![IndexedColumn::Column(0)];
        index.predicate = Some(partial_predicate(-1));
        let mut select = Select {
            result: ExprList(vec![order_item(col_expression(9, 0))]),
            predicate: Some(partial_predicate(9)),
            ..Select::default()
        };
        let mut clause = WhereClause::default();
        {
            let occurrences = crate::whereexpr::where_split_with_occurrences(
                &mut clause,
                select.predicate.as_ref(),
                TK_AND,
                &mut |_| Ok(partial_predicate(9)),
            )
            .unwrap();
            assert_eq!(
                where_is_covering_index(
                    Some(&select),
                    &index,
                    CursorId(9),
                    Some(&clause),
                    Some(&occurrences)
                )
                .unwrap(),
                WHERE_IDX_ONLY
            );
        }
        select.result.0.push(order_item(partial_predicate(9)));
        let occurrences = crate::whereexpr::where_split_with_occurrences(
            &mut clause,
            select.predicate.as_ref(),
            TK_AND,
            &mut |_| Ok(partial_predicate(9)),
        )
        .unwrap();
        assert_eq!(
            where_is_covering_index(
                Some(&select),
                &index,
                CursorId(9),
                Some(&clause),
                Some(&occurrences)
            )
            .unwrap(),
            0
        );
    }

    fn usage(argument: u32, all_in: bool) -> VtabConstraintUse {
        VtabConstraintUse {
            argument: NonZeroU32::new(argument),
            omit: true,
            all_in,
        }
    }

    fn plan(usage: Vec<VtabConstraintUse>) -> VtabPlan {
        VtabPlan {
            usage,
            index_number: 14,
            index_string: Some(Box::from(&b"idx"[..])),
            order_consumed: true,
            estimated_cost: 20.0,
            estimated_rows: 5,
            unique: true,
            explain_index_hex: true,
        }
    }

    #[test]
    fn virtual_constraints_preserve_term_references_for_an_or_arm() {
        let source = SrcItem {
            cursor: Some(CursorId(9)),
            ..SrcItem::default()
        };
        let table = table();
        let scan = ScanTable {
            unusable: 4,
            ..scan(&source, &table)
        };
        let mut range = term(WO_LT, 1, 0);
        let mut rhs = Expr::new(ExprOp::Token(TK_VECTOR), ExprOrigin::Offset(0));
        rhs.arguments = ExprArguments::List(ExprList(vec![
            order_item(int_expression(1)),
            order_item(int_expression(2)),
        ]));
        Rc::get_mut(&mut range.expr).unwrap().right = Some(Box::new(rhs));
        let mut slice = term(WO_IN, 1, 0);
        slice.flags = TERM_SLICE;
        let clause = WhereClause {
            terms: vec![term(WO_EQ, 1, 0), range, term(WO_EQ, 1, 0)],
            ..WhereClause::default()
        };
        let outer_clause = WhereClause {
            terms: [term(WO_EQ, 1, 4), slice]
                .into_iter()
                .chain((0..32).map(|_| term(WO_IN, 1, 0)))
                .collect(),
            ..WhereClause::default()
        };
        let outer = Clauses {
            clause: &outer_clause,
            outer: None,
            single: None,
        };
        let constraints = Enumeration::virtual_constraints(
            scan,
            Clauses {
                clause: &clause,
                outer: Some(&outer),
                single: Some(1),
            },
        )
        .unwrap();

        assert_eq!(constraints.len(), 34);
        assert_eq!(constraints[0].op, WO_LE as u8);
        assert!(constraints[0].no_omit);
        assert!(constraints[1..].iter().all(|entry| !entry.no_omit));
        assert!(!constraints[1].supports_in);
        assert!(constraints[31].supports_in);
        assert!(!constraints[32].supports_in);
        assert!(constraints
            .iter()
            .take(3)
            .map(|entry| (entry.reference.outer_depth, entry.reference.term))
            .eq([(0, 1), (1, 1), (1, 2)]));
        assert_eq!(virtual_constraint_term(&constraints, 2).unwrap().operator, WO_IN);
        assert_eq!(
            virtual_constraint_term(&constraints, 34).unwrap_err().code,
            ResultCode::INTERNAL
        );
    }

    #[test]
    fn virtual_order_rejects_mismatched_collation_and_nondefault_null_order() {
        let source = SrcItem {
            cursor: Some(CursorId(9)),
            ..SrcItem::default()
        };
        let mut table = table();
        let mut column = crate::delete::tests::column(b"x", Affinity::Blob);
        column.collation = Some(Box::from(&b"NOCASE"[..]));
        table.columns.push(column);
        let scan = scan(&source, &table);
        let mut collate = Expr::new(ExprOp::Token(TK_COLLATE), ExprOrigin::Offset(0));
        collate.literal = ExprLiteral::Token(Box::from(&b"nocase"[..]));
        collate.left = Some(Box::new(col_expression(9, 0)));
        let mut order = ExprList(vec![order_item(int_expression(0)), order_item(collate)]);
        order.0[1].sort_flags = SortFlags::DESC;
        let control = WhereFlags::GROUP_BY;
        let (terms, distinct) = Enumeration::virtual_order(scan, Some(&order), control).unwrap();
        assert_eq!(terms.len(), 1);
        assert_eq!(terms[0].column, 0);
        assert!(terms[0].descending);
        assert_eq!(distinct, VtabDistinct::Grouped);

        order.0[1].sort_flags.insert(SortFlags::BIG_NULL);
        let (terms, distinct) = Enumeration::virtual_order(scan, Some(&order), control).unwrap();
        assert!(terms.is_empty());
        assert_eq!(distinct, VtabDistinct::Ordered);

        order.0[1].sort_flags = SortFlags::DESC;
        order.0[1].expr.literal = ExprLiteral::Token(Box::from(BINARY));
        assert!(Enumeration::virtual_order(scan, Some(&order), control)
            .unwrap()
            .0
            .is_empty());
    }

    #[test]
    fn virtual_in_keeps_order_only_when_handled_together_and_retries_limit() {
        let source = SrcItem::default();
        let table = table();
        let scan = ScanTable {
            prereq: 0b100,
            ..scan(&source, &table)
        };
        let in_term = term(WO_IN, 1, 0b10);
        let mut offset = term(WO_AUX, 1, 0);
        offset.match_op = INDEX_CONSTRAINT_OFFSET;
        let mut input = VirtualInput {
            constraints: [(&in_term, WO_EQ as u8), (&offset, INDEX_CONSTRAINT_OFFSET)]
                .into_iter()
                .enumerate()
                .map(|(i, (term, op))| VirtualConstraint {
                    reference: reference(i),
                    term,
                    op,
                    column: 0,
                    no_omit: i == 0,
                    supports_in: i == 0,
                })
                .collect(),
            order: vec![VtabOrderTerm {
                column: 0,
                descending: false,
            }],
            distinct: VtabDistinct::Ordered,
            columns_used: 1,
            db: DbId::MAIN,
            instance: VirtualTableId(1),
        };
        let build_constraints = |count| {
            (0..count)
                .map(|i| VtabConstraint {
                    column: 0,
                    op: if i == 0 {
                        WO_EQ as u8
                    } else {
                        INDEX_CONSTRAINT_OFFSET
                    },
                    usable: true,
                    rhs: None,
                    supports_in: i == 0,
                })
                .collect::<Vec<_>>()
        };
        let mut request = build_constraints(2);
        assert!(matches!(
            virtual_plan(
                scan,
                &input,
                &request,
                plan(vec![usage(1, false), usage(2, false)])
            )
            .unwrap(),
            VirtualReply::RetryWithoutLimit
        ));
        let VirtualReply::Candidate {
            candidate,
            scalar_in: false,
        } = virtual_plan(
            scan,
            &input,
            &request,
            plan(vec![usage(2, true), usage(1, false)]),
        )
        .unwrap()
        else {
            panic!("all-at-once IN must preserve OFFSET pushdown")
        };
        let WhereLoopDetail::Virtual(detail) = candidate.plan.detail else {
            panic!("not a virtual loop")
        };
        assert_eq!(candidate.terms, [Some(reference(1)), Some(reference(0))]);
        assert_eq!(candidate.plan.prereq, 0b110);
        assert_ne!(candidate.plan.flags & WHERE_ONEROW, 0);
        assert_eq!(
            (
                detail.handle_in,
                detail.omit_mask,
                detail.ordered,
                detail.omit_offset
            ),
            (0b10, 1, 1, true)
        );

        assert!(
            matches!(virtual_plan(scan, &input, &request, plan(vec![usage(2, true), usage(2, false)])),
            Err(error) if error.code == ResultCode::ERROR)
        );
        assert!(
            matches!(virtual_plan(scan, &input, &request, plan(vec![usage(2, true), usage(0, false)])),
            Err(error) if error.code == ResultCode::ERROR)
        );
        request[0].usable = false;
        assert!(
            matches!(virtual_plan(scan, &input, &request, plan(vec![usage(1, true), usage(2, false)])),
            Err(error) if error.code == ResultCode::ERROR)
        );

        input.constraints.truncate(1);
        let VirtualReply::Candidate {
            candidate,
            scalar_in: true,
        } = virtual_plan(
            scan,
            &input,
            &build_constraints(1),
            plan(vec![usage(1, false)]),
        )
        .unwrap()
        else {
            panic!("single-value IN should still produce a scan")
        };
        let WhereLoopDetail::Virtual(detail) = candidate.plan.detail else {
            panic!("not a virtual loop")
        };
        assert_eq!(detail.ordered, 0);
        assert_eq!(candidate.plan.flags & WHERE_ONEROW, 0);
    }
}
