//! WHERE metadata, term selection, and preparation of transient lookup structures.

use std::{mem, num::NonZeroU32, sync::Arc};

use core::printf::{sqlite3_log, PrintfArg, PrintfContext};
use core::sqliteint::{
    Affinity, Bitmask, ColumnFlags, ConflictAction, CursorId, DbError, DbMask, DbResult,
    DistinctMode, Expr, ExprArguments, ExprFlags, ExprList, ExprOp, ExprOrigin, Index,
    IndexId, IndexKind, IndexedColumn, JoinType, KeyCollation, KeyField, KeyInfo, LogEst, OnePass,
    Optimization, Pc, Register, ResultCode, SchemaRoot, Select, SelectFlags, SortFlags,
    SourceBinding, SrcItem, SrcList, BMS, OPFLAG_USESEEKRESULT, TOPBIT, XN_EXPR,
    XN_ROWID,
};
use core::util::{log_est, log_est_to_int};
use syntax::parse::{TK_AGG_COLUMN, TK_COLUMN, TK_IN, TK_RAISE, TK_REGISTER, TK_SELECT, TK_VECTOR};
use vm::{Instruction, Opcode, Operand, ProgramBuilder, P4};

use crate::expr::ast_affinity::{compare_affinity, index_affinity_ok};
use crate::expr::emit::ExprEmitter;
use crate::expr::matching_aggregates::{
    expr_compare_skip, get_temp_range, get_temp_reg, release_temp_range, release_temp_reg,
    ExprComparison,
};
use crate::host::CompileHost;
use crate::spine::CompileContext;
use crate::wherecode::{WhereCodeServices, WhereLowerer};
use crate::whereint::*;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const BINARY: &[u8] = b"BINARY";
const OUTER: JoinType = JoinType::LEFT
    .union(JoinType::RIGHT)
    .union(JoinType::LEFT_OF_RIGHT_JOIN);
const ON: ExprFlags = ExprFlags::INNER_ON.union(ExprFlags::OUTER_ON);
const ZERO: Operand = Operand::Int(0);

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy.into_boxed_slice())
}

pub(crate) fn where_output_row_count(info: &WhereInfo) -> LogEst {
    info.output_rows
}

pub(crate) fn where_is_distinct(info: &WhereInfo) -> DistinctMode {
    info.distinct
}

pub(crate) fn where_might_rerun_after_write(
    select: Option<&Select>,
    top_level_write_mask: DbMask,
) -> bool {
    !top_level_write_mask.is_empty()
        && select.is_some_and(|select| select.flags.contains(SelectFlags::CORRELATED))
}

pub(crate) fn where_is_ordered(info: &WhereInfo) -> i8 {
    info.order_satisfied.max(0)
}

pub(crate) fn where_order_by_limit_opt_label(info: &WhereInfo) -> DbResult<Operand> {
    if info.ordered_inner_loop {
        let inner = info
            .levels
            .last()
            .ok_or_else(|| internal("missing inner WHERE level"))?;
        if inner.right_join.is_none() {
            return inner
                .next_in
                .ok_or_else(|| internal("missing inner WHERE next target"));
        }
    }
    Ok(info.continue_target)
}

pub(crate) fn where_min_max_opt_early_out(
    context: &mut Context<'_, '_, '_>,
    info: &WhereInfo,
) -> DbResult<()> {
    if !info.ordered_inner_loop || info.order_satisfied == 0 {
        return Ok(());
    }
    let mut target = info.break_target;
    for level in info.levels.iter().rev() {
        if selected_loop(info, level)?.plan.flags & WHERE_COLUMN_IN != 0 {
            target = level
                .next_in
                .ok_or_else(|| internal("missing min/max IN target"))?;
            break;
        }
    }
    context.with_vdbe(|vdbe| vdbe.code().emit_goto(target))?;
    Ok(())
}

pub(crate) fn where_continue_label(info: &WhereInfo) -> Operand {
    info.continue_target
}

pub(crate) fn where_break_label(info: &WhereInfo) -> Operand {
    info.break_target
}

pub(crate) fn where_ok_one_pass(info: &WhereInfo) -> (OnePass, [Option<CursorId>; 2]) {
    (info.one_pass, info.one_pass_cursors)
}

pub(crate) fn where_uses_deferred_seek(info: &WhereInfo) -> bool {
    info.deferred_seek
}

pub(crate) fn where_or_insert(set: &mut WhereOrSet, mut new: WhereOrCost) -> bool {
    for entry in &mut set.entries[..set.len] {
        if new.run_cost <= entry.run_cost && new.prereq & entry.prereq == new.prereq {
            new.output_rows = new.output_rows.min(entry.output_rows);
            *entry = new;
            return true;
        }
        if entry.run_cost <= new.run_cost && entry.prereq & new.prereq == entry.prereq {
            return false;
        }
    }
    if set.len < N_OR_COST {
        set.entries[set.len] = new;
        set.len += 1;
        return true;
    }
    let (mut worst, rest) = set
        .entries
        .split_first_mut()
        .expect("nonempty WHERE OR set");
    for entry in rest {
        if entry.run_cost > worst.run_cost {
            worst = entry;
        }
    }
    if new.run_cost >= worst.run_cost {
        return false;
    }
    *worst = new;
    true
}

fn opcode(expr: &Expr) -> u8 {
    match expr.op {
        ExprOp::Token(op) => op,
        ExprOp::Column => TK_COLUMN,
        ExprOp::Register => TK_REGISTER,
        ExprOp::Raise(_) => TK_RAISE,
    }
}

fn cursor(expr: &Expr) -> Option<CursorId> {
    u32::try_from(expr.table_or_register).ok().map(CursorId)
}

fn column(expr: &Expr) -> Option<(CursorId, i16)> {
    Some((cursor(expr)?, expr.column_or_variable))
}

fn index_column(column: IndexedColumn) -> DbResult<i16> {
    match column {
        IndexedColumn::Column(column) => {
            i16::try_from(column).map_err(|_| internal("invalid index column"))
        }
        IndexedColumn::Rowid => Ok(XN_ROWID),
        IndexedColumn::Expression => Ok(XN_EXPR),
    }
}

fn key_collation(index: &Index, slot: usize) -> DbResult<&[u8]> {
    match index.collations.get(slot) {
        Some(KeyCollation::Named(name)) => Ok(name),
        Some(KeyCollation::IntrinsicBinary) => Ok(BINARY),
        None => Err(internal("missing index collation")),
    }
}

fn vector_field(expr: &Expr, field: usize) -> DbResult<&Expr> {
    match (&expr.arguments, opcode(expr)) {
        (ExprArguments::List(list), TK_VECTOR) => list.0.get(field),
        (ExprArguments::Select(select), TK_SELECT) => select.result.0.get(field),
        _ if field == 0 => return Ok(expr),
        _ => None,
    }
    .map(|item| &item.expr)
    .ok_or_else(|| internal("missing WHERE vector field"))
}

fn is_vector(expr: &Expr) -> bool {
    match (&expr.arguments, opcode(expr)) {
        (_, TK_VECTOR) => true,
        (ExprArguments::Select(select), TK_SELECT) => select.result.0.len() > 1,
        _ => false,
    }
}

fn term_affinity(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    lhs: &Expr,
    rhs: Option<&Expr>,
) -> DbResult<Affinity> {
    let left = services.expr_affinity(context, lhs)?;
    Ok(match rhs {
        Some(rhs) => compare_affinity(left, services.expr_affinity(context, rhs)?),
        None => left,
    })
}

fn where_right_subexpr_is_column(
    context: &mut Context<'_, '_, '_>,
    expr: &Expr,
) -> DbResult<Option<(CursorId, i16)>> {
    let Some(rhs) = expr.right.as_deref() else {
        return Ok(None);
    };
    context.with_collations(|_, collations| {
        let rhs = collations.expr_skip_collate_and_likely(rhs);
        Ok(
            (opcode(rhs) == TK_COLUMN && !rhs.flags.contains(ExprFlags::FIXED_COL))
                .then(|| column(rhs))
                .flatten(),
        )
    })
}

fn index_in_affinity_ok<T>(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    term: &WhereTerm,
    affinity: Affinity,
    use_name: impl FnOnce(&[u8]) -> T,
) -> DbResult<Option<T>> {
    let expr = term.expr.as_ref();
    let lhs = expr
        .left
        .as_deref()
        .ok_or_else(|| internal("missing IN left operand"))?;
    if let ExprArguments::Select(select) = &expr.arguments {
        let field = if is_vector(lhs) {
            usize::from(
                term.vector_field()
                    .checked_sub(1)
                    .ok_or_else(|| internal("missing IN vector field"))?,
            )
        } else {
            0
        };
        let lhs = vector_field(lhs, field)?;
        let rhs = &select
            .result
            .0
            .get(field)
            .ok_or_else(|| internal("missing IN result column"))?
            .expr;
        if !index_affinity_ok(term_affinity(context, services, lhs, Some(rhs))?, affinity) {
            return Ok(None);
        }
        return context.with_collations(|parse, collations| {
            Ok(Some(use_name(
                collations.binary_compare_coll_seq(parse, lhs, rhs)?.name,
            )))
        });
    }
    if !index_affinity_ok(
        term_affinity(context, services, lhs, expr.right.as_deref())?,
        affinity,
    ) {
        return Ok(None);
    }
    context.with_comparison_collation(expr, |collation| Ok(Some(use_name(collation.name))))
}

fn where_vector_term_coll_seq<T>(
    parse: &mut core::sqliteint::Parse<'_>,
    host: &mut dyn CompileHost,
    expr: &Expr,
    use_name: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    if opcode(expr) == TK_IN {
        return use_name(host.comparison_collation(parse, expr)?.name);
    }
    fn first(expr: Option<&Expr>) -> DbResult<&Expr> {
        let expr = expr.ok_or_else(|| internal("missing WHERE vector operand"))?;
        if opcode(expr) == TK_SELECT {
            Ok(expr)
        } else {
            vector_field(expr, 0)
        }
    }
    let (mut lhs, mut rhs) = (first(expr.left.as_deref())?, first(expr.right.as_deref())?);
    if expr.flags.contains(ExprFlags::COMMUTED) {
        mem::swap(&mut lhs, &mut rhs);
    }
    use_name(
        host.collations()
            .binary_compare_coll_seq(parse, lhs, rhs)?
            .name,
    )
}

fn term_collation<T>(
    parse: &mut core::sqliteint::Parse<'_>,
    host: &mut dyn CompileHost,
    expr: &Expr,
    use_name: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    match expr.left.as_deref() {
        None => use_name(BINARY),
        Some(left) if opcode(left) == TK_VECTOR => {
            where_vector_term_coll_seq(parse, host, expr, use_name)
        }
        Some(_) => use_name(host.comparison_collation(parse, expr)?.name),
    }
}

pub(super) fn where_scan_equiv_coll_ok(
    context: &mut Context<'_, '_, '_>,
    term: &WhereTerm,
    index_name: Option<&[u8]>,
) -> DbResult<bool> {
    context.with_comparison_collation(&term.expr, |collation| {
        Ok(collation.is_builtin_binary
            || index_name.is_some_and(|name| collation.name.eq_ignore_ascii_case(name)))
    })
}

pub(crate) struct WhereTermScan<'a, 'outer> {
    scan: WhereScan<'a, 'outer>,
    outer_depth: usize,
}

pub(crate) fn where_scan_init<'a, 'outer>(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    clause: &'a WhereClause,
    outer: &'outer [&'a WhereClause],
    (cursor, column): (CursorId, i16),
    operators: u32,
    index: Option<&'a Index>,
) -> DbResult<WhereTermScan<'a, 'outer>> {
    let mut scan = WhereScan {
        original: clause,
        current: Some(clause),
        outer,
        collation: None,
        index_expr: None,
        next_term: 0,
        operators,
        index_affinity: Affinity::None,
        equiv_index: 0,
        equiv_len: 1,
        equiv: [(cursor, column); 11],
    };
    if let Some(index) = index {
        let slot = usize::try_from(column).map_err(|_| internal("negative WHERE index slot"))?;
        let indexed = *index
            .columns
            .get(slot)
            .ok_or_else(|| internal("WHERE index slot out of range"))?;
        scan.equiv[0].1 = index_column(indexed)?;
        match indexed {
            IndexedColumn::Column(col) => {
                let table = if Context::is_transient_table_id(index.table) {
                    context.transient_table(index.table)?
                } else {
                    let db = services.database_for_table(context, index.table)?;
                    context.catalog_table(db, index.table)?
                };
                if table.integer_primary_key_column == Some(col) {
                    scan.equiv[0].1 = XN_ROWID;
                } else {
                    scan.collation = Some(key_collation(index, slot)?);
                    scan.index_affinity = table
                        .columns
                        .get(usize::from(col))
                        .ok_or_else(|| internal("index column out of range"))?
                        .affinity;
                }
            }
            IndexedColumn::Expression => {
                scan.collation = Some(key_collation(index, slot)?);
                scan.index_affinity =
                    where_scan_init_index_expr(context, services, &mut scan, index, slot)?;
            }
            IndexedColumn::Rowid => {}
        }
    } else if column == XN_EXPR {
        scan.current = None;
    }
    Ok(WhereTermScan {
        scan,
        outer_depth: 0,
    })
}

fn where_scan_init_index_expr<'a>(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    scan: &mut WhereScan<'a, '_>,
    index: &'a Index,
    slot: usize,
) -> DbResult<Affinity> {
    let expr = &index
        .expressions
        .0
        .get(slot)
        .ok_or_else(|| internal("missing indexed expression"))?
        .expr;
    scan.index_expr = Some(expr);
    services.expr_affinity(context, expr)
}

impl WhereTermScan<'_, '_> {
    pub(crate) fn where_scan_next(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        services: &mut impl WhereCodeServices,
    ) -> DbResult<Option<WhereTermRef>> {
        self.next(
            &mut (context, services),
            |(context, _), term, name| {
                let pair = where_right_subexpr_is_column(context, &term.expr)?;
                if pair.is_some() && where_scan_equiv_coll_ok(context, term, name)? {
                    Ok(pair)
                } else {
                    Ok(None)
                }
            },
            |(context, services), term, affinity, name| {
                if term.operator & WO_IN != 0 {
                    return Ok(index_in_affinity_ok(
                        context,
                        *services,
                        term,
                        affinity,
                        |collation| collation.eq_ignore_ascii_case(name),
                    )? == Some(true));
                }
                let expr = term.expr.as_ref();
                let lhs = expr
                    .left
                    .as_deref()
                    .ok_or_else(|| internal("missing comparison left operand"))?;
                if !index_affinity_ok(
                    term_affinity(context, *services, lhs, expr.right.as_deref())?,
                    affinity,
                ) {
                    return Ok(false);
                }
                context.edit_parse(|parse, host| {
                    term_collation(parse, host, expr, |collation| {
                        Ok(collation.eq_ignore_ascii_case(name))
                    })
                })
            },
        )
    }

    fn next<T>(
        &mut self,
        state: &mut T,
        mut equivalent: impl FnMut(
            &mut T,
            &WhereTerm,
            Option<&[u8]>,
        ) -> DbResult<Option<(CursorId, i16)>>,
        mut matches_index: impl FnMut(&mut T, &WhereTerm, Affinity, &[u8]) -> DbResult<bool>,
    ) -> DbResult<Option<WhereTermRef>> {
        let scan = &mut self.scan;
        while let Some(clause) = scan.current {
            let original = scan.equiv[0];
            let (cursor, col) = scan.equiv[usize::from(scan.equiv_index)];
            for (slot, term) in clause.terms.iter().enumerate().skip(scan.next_term) {
                if term.left_cursor != Some(cursor)
                    || term.left_column() != Some(col)
                    || (scan.equiv_index != 0 && term.expr.flags.contains(ExprFlags::OUTER_ON))
                {
                    continue;
                }
                if col == XN_EXPR
                    && expr_compare_skip(term.expr.left.as_deref(), scan.index_expr, Some(cursor))?
                        != ExprComparison::Equal
                {
                    continue;
                }
                let equiv_len = usize::from(scan.equiv_len);
                if term.operator & WO_EQUIV != 0 && equiv_len < scan.equiv.len() {
                    if let Some(pair) = equivalent(state, term, scan.collation)? {
                        if !scan.equiv[..equiv_len].contains(&pair) {
                            scan.equiv[equiv_len] = pair;
                            scan.equiv_len += 1;
                        }
                    }
                }
                if u32::from(term.operator) & scan.operators == 0 {
                    continue;
                }
                if let Some(name) = scan.collation.filter(|_| term.operator & WO_ISNULL == 0) {
                    if !matches_index(state, term, scan.index_affinity, name)? {
                        continue;
                    }
                }
                if term.operator & (WO_EQ | WO_IS) != 0
                    && term
                        .expr
                        .right
                        .as_deref()
                        .filter(|expr| opcode(expr) == TK_COLUMN)
                        .and_then(column)
                        == Some(original)
                {
                    continue;
                }
                scan.next_term = slot + 1;
                return Ok(Some(WhereTermRef {
                    outer_depth: self.outer_depth,
                    term: slot,
                }));
            }
            scan.next_term = 0;
            if let Some(&next) = scan.outer.get(self.outer_depth) {
                self.outer_depth += 1;
                scan.current = Some(next);
            } else {
                self.outer_depth = 0;
                scan.equiv_index += 1;
                scan.current = (scan.equiv_index < scan.equiv_len).then_some(scan.original);
            }
        }
        Ok(None)
    }
}

pub(crate) fn where_find_term<'a>(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    (clause, outer): (&'a WhereClause, &[&'a WhereClause]),
    column: (CursorId, i16),
    not_ready: Bitmask,
    operators: u32,
    index: Option<&Index>,
) -> DbResult<Option<&'a WhereTerm>> {
    let mut scan = where_scan_init(
        context, services, clause, outer, column, operators, index,
    )?;
    let mut first = None;
    while let Some(found) = scan.where_scan_next(context, services)? {
        let owner = if found.outer_depth == 0 {
            clause
        } else {
            outer[found.outer_depth - 1]
        };
        let term = &owner.terms[found.term];
        if term.prereq_right & not_ready == 0 {
            if term.prereq_right == 0 && u32::from(term.operator & (WO_EQ | WO_IS)) & operators != 0
            {
                return Ok(Some(term));
            }
            first.get_or_insert(term);
        }
    }
    Ok(first)
}

fn find_index_col(
    context: &mut Context<'_, '_, '_>,
    list: &ExprList,
    cursor: CursorId,
    index: &Index,
    slot: usize,
) -> DbResult<Option<usize>> {
    let name = key_collation(index, slot)?;
    let key = index_column(
        *index
            .columns
            .get(slot)
            .ok_or_else(|| internal("missing DISTINCT index column"))?,
    )?;
    context.with_collations(|parse, collations| {
        for (i, item) in list.0.iter().enumerate() {
            let expr = collations.expr_skip_collate_and_likely(&item.expr);
            if matches!(opcode(expr), TK_COLUMN | TK_AGG_COLUMN)
                && column(expr) == Some((cursor, key))
                && collations
                    .expr_nn_coll_seq(parse, &item.expr)?
                    .name
                    .eq_ignore_ascii_case(name)
            {
                return Ok(Some(i));
            }
        }
        Ok(None)
    })
}

fn index_column_not_null(table: &PlanningTable, column: IndexedColumn) -> DbResult<bool> {
    Ok(match column {
        IndexedColumn::Rowid => true,
        IndexedColumn::Expression => false,
        IndexedColumn::Column(col) => {
            table
                .columns
                .get(usize::from(col))
                .ok_or_else(|| internal("missing DISTINCT table column"))?
                .not_null
                != ConflictAction::None
        }
    })
}

pub(crate) fn is_distinct_redundant(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    source: &SrcList,
    clause: &WhereClause,
    distinct: &ExprList,
) -> DbResult<bool> {
    let [item] = source.0.as_slice() else {
        return Ok(false);
    };
    let cursor = item
        .cursor
        .ok_or_else(|| internal("missing DISTINCT table cursor"))?;
    if context.with_collations(|_, colls| {
        Ok(distinct.0.iter().any(|entry| {
            let expr = colls.expr_skip_collate_and_likely(&entry.expr);
            matches!(opcode(expr), TK_COLUMN | TK_AGG_COLUMN)
                && column(expr).is_some_and(|(cur, col)| cur == cursor && col < 0)
        }))
    })? {
        return Ok(true);
    }
    let id = item
        .table
        .ok_or_else(|| internal("missing DISTINCT table"))?;
    if CompileContext::is_transient_table_id(id) {
        return Ok(false);
    }
    let db = services.database_for_table(context, id)?;
    let table = context.catalog_table_owned(db, id)?;
    'indexes: for &id in &table.indexes {
        let index = context.catalog_index_owned(db, id)?;
        if !index.is_unique() || index.predicate.is_some() {
            continue;
        }
        for slot in 0..index.key_columns {
            if where_find_term(
                context,
                services,
                (clause, &[]),
                (cursor, slot as i16),
                !0,
                u32::from(WO_EQ),
                Some(&index),
            )?
            .is_none()
            {
                let slot = usize::from(slot);
                if find_index_col(context, distinct, cursor, &index, slot)?.is_none()
                    || !index_column_not_null(&table, index.columns[slot])?
                {
                    continue 'indexes;
                }
            }
        }
        return Ok(true);
    }
    Ok(false)
}

pub(crate) fn est_log(rows: LogEst) -> LogEst {
    if rows <= 10 {
        0
    } else {
        log_est(rows as u64) - 33
    }
}

fn where_range_adjust(term: Option<&WhereTerm>, rows: LogEst) -> LogEst {
    match term {
        Some(term) if term.truth_prob <= 0 => rows.wrapping_add(term.truth_prob),
        Some(term) if term.flags & TERM_VNULL == 0 => rows.wrapping_sub(20),
        _ => rows,
    }
}

/// STAT1-only estimation: the active profile does not compile STAT4 samples.
pub(crate) fn where_range_scan_est(
    rows: LogEst,
    lower: Option<&WhereTerm>,
    upper: Option<&WhereTerm>,
) -> LogEst {
    let mut adjusted = where_range_adjust(upper, where_range_adjust(lower, rows));
    if lower.is_some_and(|term| term.truth_prob > 0)
        && upper.is_some_and(|term| term.truth_prob > 0)
    {
        adjusted = adjusted.wrapping_sub(20);
    }
    rows.wrapping_sub(i16::from(lower.is_some()) + i16::from(upper.is_some()))
        .min(adjusted.max(10))
}

pub(crate) fn constraint_compatible_with_outer_join(term: &WhereTerm, source: &SrcItem) -> bool {
    !source.join.intersects(OUTER)
        || (term.expr.flags.intersects(ON)
            && matches!(term.expr.origin, ExprOrigin::Join(cursor) if Some(cursor) == source.cursor)
            && !(source
                .join
                .intersects(JoinType::LEFT.union(JoinType::RIGHT))
                && term.expr.flags.contains(ExprFlags::INNER_ON)))
}

fn column_is_good_index_candidate(indexes: &[Index], column: u16) -> DbResult<bool> {
    for index in indexes {
        let keys = index
            .columns
            .get(..usize::from(index.key_columns))
            .ok_or_else(|| internal("missing index key columns"))?;
        if let Some(slot) = keys
            .iter()
            .position(|&key| key == IndexedColumn::Column(column))
        {
            if slot == 0
                || (index.has_stat1
                    && *index
                        .row_estimates
                        .get(slot + 1)
                        .ok_or_else(|| internal("missing STAT1 index estimate"))?
                        > 20)
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub(crate) fn term_can_drive_index(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    term: &WhereTerm,
    source: &SrcItem,
    table: &PlanningTable,
    indexes: &[Index],
    not_ready: Bitmask,
) -> DbResult<bool> {
    if source.cursor.is_none()
        || term.left_cursor != source.cursor
        || term.operator & (WO_EQ | WO_IS) == 0
        || source.join.contains(JoinType::RIGHT)
        || !constraint_compatible_with_outer_join(term, source)
        || term.prereq_right & not_ready != 0
    {
        return Ok(false);
    }
    let Some(col) = term.left_column().and_then(|col| u16::try_from(col).ok()) else {
        return Ok(false);
    };
    let affinity = table
        .columns
        .get(usize::from(col))
        .ok_or_else(|| internal("invalid automatic index column"))?
        .affinity;
    let lhs = term
        .expr
        .left
        .as_deref()
        .ok_or_else(|| internal("missing automatic index left operand"))?;
    Ok(index_affinity_ok(
        term_affinity(context, services, lhs, term.expr.right.as_deref())?,
        affinity,
    ) && column_is_good_index_candidate(indexes, col)?)
}

pub(crate) fn translate_column_to_copy(
    code: &mut ProgramBuilder,
    start: Pc,
    table: CursorId,
    result: Register,
    automatic_index: Option<CursorId>,
) -> DbResult<()> {
    let end = code.next_pc();
    if start.0 > end.0 {
        return Err(internal("invalid coroutine rewrite range"));
    }
    for pc in start.0..end.0 {
        let op = code.instruction_mut(Pc(pc))?;
        if !matches!(op.opcode, Opcode::Column | Opcode::Rowid) || op.p1.as_cursor()? != table {
            continue;
        }
        if op.opcode == Opcode::Column {
            let offset =
                u32::try_from(op.p2.as_i32()?).map_err(|_| internal("invalid coroutine column"))?;
            op.p1 = Operand::Register(register_offset(result, offset)?);
            op.p2 = Operand::Register(op.p3.as_register()?);
            op.p3 = ZERO;
            op.p5 = 2; // OP_Copy clears the source value's subtype in the destination.
            op.opcode = Opcode::Copy;
        } else {
            op.opcode = Opcode::Sequence;
            op.p1 = Operand::Cursor(automatic_index.unwrap_or(CursorId(0)));
        }
    }
    Ok(())
}

fn register_offset(base: Register, offset: u32) -> DbResult<Register> {
    base.0
        .checked_add(offset)
        .filter(|&reg| reg <= i32::MAX as u32 && reg != 0)
        .map(Register)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "WHERE register range is too large"))
}

fn emit(
    context: &mut Context<'_, '_, '_>,
    opcode: Opcode,
    [p1, p2, p3]: [Operand; 3],
    p4: P4,
    p5: u16,
) -> DbResult<Pc> {
    context.with_vdbe(|vdbe| {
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

fn selected_loop<'a>(info: &'a WhereInfo, level: &WhereLevel) -> DbResult<&'a WhereLoop> {
    level
        .selected_loop
        .and_then(|id| info.loops.get(id))
        .ok_or_else(|| internal("missing selected WHERE loop"))
}

fn single_table_constraint(
    services: &mut impl WhereCodeServices,
    source: &SrcList,
    from: usize,
    expr: &Expr,
) -> DbResult<bool> {
    let item = &source.0[from];
    let outer_on = expr.flags.contains(ExprFlags::OUTER_ON);
    if item.join.contains(JoinType::LEFT_OF_RIGHT_JOIN) {
        return Ok(false);
    }
    if item.join.contains(JoinType::LEFT) {
        if !outer_on
            || !matches!(expr.origin, ExprOrigin::Join(cursor) if Some(cursor) == item.cursor)
        {
            return Ok(false);
        }
    } else if outer_on {
        return Ok(false);
    }
    if expr.flags.intersects(ON) && source.0[0].join.contains(JoinType::LEFT_OF_RIGHT_JOIN) {
        if let ExprOrigin::Join(cursor) = expr.origin {
            if source.0[..from]
                .iter()
                .find(|src| src.cursor == Some(cursor))
                .is_some_and(|src| src.join.contains(JoinType::LEFT_OF_RIGHT_JOIN))
            {
                return Ok(false);
            }
        }
    }
    let cursor = item
        .cursor
        .ok_or_else(|| internal("missing filter table cursor"))?;
    services.expr_is_table_constant(expr, cursor)
}

fn load_index_columns(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl WhereCodeServices,
    index: &Index,
    cursor: CursorId,
    base: Register,
    count: u32,
) -> DbResult<()> {
    for slot in 0..count {
        let target = register_offset(base, slot)?;
        ExprEmitter::new(context, services).expr_code_load_index_column(
            index,
            cursor,
            slot as usize,
            target,
        )?;
    }
    Ok(())
}

fn emit_filter_add(
    context: &mut Context<'_, '_, '_>,
    filter: Register,
    base: Register,
    count: u16,
) -> DbResult<()> {
    emit(
        context,
        Opcode::FilterAdd,
        [Operand::Register(filter), ZERO, Operand::Register(base)],
        P4::Int32(i32::from(count)),
        0,
    )?;
    Ok(())
}

fn init_filter(context: &mut Context<'_, '_, '_>, bytes: i32) -> DbResult<Register> {
    let register = context.alloc_registers(NonZeroU32::MIN)?;
    emit(
        context,
        Opcode::Blob,
        [Operand::Int(bytes), Operand::Register(register), ZERO],
        P4::None,
        0,
    )?;
    Ok(register)
}

fn auto_index_column_mask(column: u16) -> Bitmask {
    1 << u32::from(column).min(BMS - 1)
}

fn primary_key(indexes: &[Index]) -> DbResult<&Index> {
    indexes
        .iter()
        .find(|index| index.is_primary_key())
        .ok_or_else(|| internal("WITHOUT ROWID table has no primary index"))
}

fn primary_key_covers(
    index: &Index,
    column: u16,
    collation: ComparisonCollation<'_>,
) -> DbResult<bool> {
    if collation.is_builtin_binary {
        return Ok(true);
    }
    let keys = index
        .columns
        .get(..usize::from(index.key_columns))
        .ok_or_else(|| internal("missing primary key columns"))?;
    for (slot, &key) in keys.iter().enumerate() {
        if key == IndexedColumn::Column(column)
            && !key_collation(index, slot)?.eq_ignore_ascii_case(collation.name)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn auto_index_covering_columns(
    source: &SrcItem,
    table: &PlanningTable,
    indexed: Bitmask,
    primary_key_covered: Bitmask,
) -> impl Iterator<Item = u16> {
    let mut extra = if table.is_view {
        !indexed
    } else {
        source.col_used & (!indexed | TOPBIT)
    };
    let mut include_high = source.col_used & TOPBIT != 0;
    if !table.has_rowid() {
        for (i, col) in table.columns.iter().enumerate() {
            if !col.flags.contains(ColumnFlags::PRIMARY_KEY) {
                continue;
            }
            if i >= (BMS - 1) as usize {
                include_high = true;
                break;
            }
            let bit = 1 << i;
            if primary_key_covered & bit == 0 {
                extra |= bit;
            }
        }
    }
    (0..table.columns.len())
        .filter(move |&i| {
            if i >= (BMS - 1) as usize {
                include_high
            } else {
                extra & (1 << i) != 0
            }
        })
        .map(|col| col as u16)
}

fn auto_index_key_info(
    index: &Index,
    encoding: core::sqliteint::Encoding,
) -> DbResult<Arc<KeyInfo>> {
    let mut fields = Vec::new();
    fields.try_reserve_exact(index.collations.len())?;
    for collation in &index.collations {
        let collation = match collation {
            KeyCollation::IntrinsicBinary => KeyCollation::IntrinsicBinary,
            KeyCollation::Named(name) => KeyCollation::Named(copy_bytes(name)?),
        };
        fields.push(KeyField {
            collation,
            sort: SortFlags::default(),
        });
    }
    let key_fields =
        u16::try_from(fields.len()).map_err(|_| internal("too many automatic index key fields"))?;
    Ok(Arc::new(KeyInfo::Index {
        encoding,
        key_fields,
        fields,
    }))
}

fn resolve_jump(context: &mut Context<'_, '_, '_>, op: Pc) -> DbResult<()> {
    context.with_vdbe(|vdbe| vdbe.code().jump_here(op))
}

/// `install_index` moves the descriptor into the caller's statement-local
/// index store, which must also back `WhereCodeServices::transient_index`.
pub(crate) fn construct_automatic_index<S: WhereCodeServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    source: &mut SrcList,
    info: &mut WhereInfo,
    level_no: usize,
    not_ready: Bitmask,
    install_index: impl FnOnce(&mut S, Index) -> DbResult<IndexId>,
) -> DbResult<()> {
    let level = info
        .levels
        .get(level_no)
        .ok_or_else(|| internal("missing automatic index level"))?;
    let from = usize::from(level.from);
    let loop_id = level
        .selected_loop
        .ok_or_else(|| internal("missing automatic index loop"))?;
    let cursor = level
        .table_cursor
        .ok_or_else(|| internal("missing automatic index table cursor"))?;
    let halt = level.halt_target;
    let item = source
        .0
        .get(from)
        .ok_or_else(|| internal("missing automatic index source"))?;
    let table_id = item
        .table
        .ok_or_else(|| internal("missing automatic index table"))?;
    let (db, table) = if Context::is_transient_table_id(table_id) {
        (None, context.transient_table_owned(table_id)?)
    } else {
        let db = lowerer.0.database_for_table(context, table_id)?;
        (Some(db), context.catalog_table_owned(db, table_id)?)
    };
    if table.columns.len() > usize::from(u16::MAX) {
        return Err(internal("too many automatic index table columns"));
    }
    let mut indexes = Vec::new();
    indexes.try_reserve_exact(table.indexes.len())?;
    for &id in &table.indexes {
        let db = db.ok_or_else(|| internal("automatic index source has a catalog index but no database"))?;
        indexes.push(context.catalog_index_owned(db, id)?);
    }
    let mut partial = Vec::new();
    let mut terms = Vec::new();
    let mut columns = Vec::new();
    let mut collations = Vec::new();
    let mut indexed = 0;
    let mut pk_covered = 0;
    let mut all_builtin_binary = true;

    let once = emit(context, Opcode::Once, [ZERO; 3], P4::None, 0)?;
    for (slot, term) in info.clause.terms.iter().enumerate() {
        if term.flags & TERM_VIRTUAL == 0
            && single_table_constraint(&mut lowerer.0, source, from, &term.expr)?
        {
            partial.try_reserve(1)?;
            partial.push(slot);
        }
        if !term_can_drive_index(
            context,
            &mut lowerer.0,
            term,
            item,
            &table,
            &indexes,
            not_ready,
        )? {
            continue;
        }
        let col = term
            .left_column()
            .and_then(|col| u16::try_from(col).ok())
            .ok_or_else(|| internal("missing automatic index column"))?;
        let column = &table.columns[usize::from(col)];
        if terms.is_empty() {
            const WARNING_AUTOINDEX: ResultCode = ResultCode(ResultCode::WARNING.0 | (1 << 8));
            sqlite3_log(
                WARNING_AUTOINDEX,
                b"automatic index on %s(%s)",
                &[
                    PrintfArg::Text(Some(&table.name)),
                    PrintfArg::Text(Some(&column.name)),
                ],
                &mut PrintfContext::default(),
            )?;
        }
        let bit = auto_index_column_mask(col);
        if indexed & bit != 0 {
            continue;
        }
        let collation = context.with_comparison_collation(&term.expr, |collation| {
            all_builtin_binary &= collation.is_builtin_binary;
            if !table.has_rowid()
                && bit != TOPBIT
                && column.flags.contains(ColumnFlags::PRIMARY_KEY)
                && primary_key_covers(primary_key(&indexes)?, col, collation)?
            {
                pk_covered |= bit;
            }
            Ok(if collation.is_builtin_binary {
                KeyCollation::IntrinsicBinary
            } else {
                KeyCollation::Named(copy_bytes(collation.name)?)
            })
        })?;
        indexed |= bit;
        terms.try_reserve(1)?;
        columns.try_reserve(1)?;
        collations.try_reserve(1)?;
        terms.push(Some(WhereTermRef {
            outer_depth: 0,
            term: slot,
        }));
        columns.push(IndexedColumn::Column(col));
        collations.push(collation);
    }
    let equalities = u16::try_from(terms.len())
        .ok()
        .filter(|&n| n != 0)
        .ok_or_else(|| internal("automatic index has no equality keys"))?;
    for col in auto_index_covering_columns(item, &table, indexed, pk_covered) {
        columns.try_reserve(1)?;
        collations.try_reserve(1)?;
        columns.push(IndexedColumn::Column(col));
        collations.push(KeyCollation::IntrinsicBinary);
    }
    let key_columns =
        u16::try_from(columns.len()).map_err(|_| internal("too many automatic index columns"))?;
    if table.has_rowid() {
        columns.try_reserve(1)?;
        collations.try_reserve(1)?;
        columns.push(IndexedColumn::Rowid);
        collations.push(KeyCollation::IntrinsicBinary);
    }
    let count =
        u32::try_from(columns.len()).map_err(|_| internal("too many automatic index fields"))?;
    let mut sort_orders = Vec::new();
    sort_orders.try_reserve_exact(columns.len())?;
    sort_orders.resize(columns.len(), SortFlags::default());
    let mut affinities = Vec::new();
    affinities.try_reserve_exact(columns.len())?;
    for &column in &columns {
        affinities.push(match column {
            IndexedColumn::Column(col) => table.columns[usize::from(col)].affinity,
            IndexedColumn::Rowid => Affinity::Integer,
            IndexedColumn::Expression => return Err(internal("expression in automatic index")),
        });
    }
    let index = Index {
        name: copy_bytes(b"auto-index")?,
        columns,
        row_estimates: Vec::new(),
        table: table_id,
        affinities,
        schema: table.schema,
        sort_orders,
        collations,
        predicate: None,
        expressions: ExprList::default(),
        root: SchemaRoot::Unassigned,
        row_size_estimate: 0,
        key_columns: (count - 1) as u16,
        on_error: ConflictAction::None,
        kind: IndexKind::Application,
        unordered: false,
        unique_not_null: false,
        resized: false,
        covering: true,
        no_skip_scan: false,
        has_stat1: false,
        no_query: false,
        ascending_key_bug: false,
        has_virtual_column: false,
        has_expression: false,
        not_indexed_columns: 0,
    };
    let key_info = auto_index_key_info(&index, context.connection().encoding)?;
    let index_id = install_index(&mut lowerer.0, index)?;
    let loop_ = info
        .loops
        .get_mut(loop_id)
        .ok_or_else(|| internal("missing automatic index loop"))?;
    let WhereLoopDetail::Btree(btree) = &mut loop_.plan.detail else {
        return Err(internal("automatic index needs a B-tree loop"));
    };
    btree.index = Some(index_id);
    btree.equalities = equalities;
    loop_.terms = terms;
    loop_.plan.flags = WHERE_COLUMN_EQ | WHERE_IDX_ONLY | WHERE_INDEXED | WHERE_AUTO_INDEX;
    if !partial.is_empty() {
        loop_.plan.flags |= WHERE_PARTIALIDX;
    }

    // The automatic-index creation EXPLAIN is scanstatus-only.
    let index_cursor = context.alloc_cursors(NonZeroU32::MIN)?;
    info.levels[level_no].index_cursor = Some(index_cursor);
    emit(
        context,
        Opcode::OpenAutoindex,
        [
            Operand::Cursor(index_cursor),
            Operand::Int(i32::from(key_columns) + 1),
            ZERO,
        ],
        P4::KeyInfo(key_info),
        0,
    )?;
    let filter = if Optimization::BloomFilter.enabled(context.connection().disabled_optimizations)
        && all_builtin_binary
    {
        lowerer.where_explain_bloom_filter(context, source, info, level_no)?;
        Some(init_filter(context, 10_000)?)
    } else {
        None
    };
    info.levels[level_no].filter = filter;

    let coroutine = if item.via_coroutine {
        let SourceBinding::Subquery(subquery) = &item.binding else {
            return Err(internal("missing automatic index coroutine"));
        };
        Some((
            subquery
                .return_register
                .ok_or_else(|| internal("missing coroutine return register"))?,
            subquery
                .materialize_entry
                .ok_or_else(|| internal("missing coroutine entry"))?,
            subquery
                .result_register
                .ok_or_else(|| internal("missing coroutine result register"))?,
        ))
    } else {
        None
    };
    let (top, counter) = if let Some((ret, entry, _)) = coroutine {
        let counter = emit(context, Opcode::Integer, [ZERO; 3], P4::None, 0)?;
        emit(
            context,
            Opcode::InitCoroutine,
            [Operand::Register(ret), ZERO, Operand::Address(entry)],
            P4::None,
            0,
        )?;
        (
            emit(
                context,
                Opcode::Yield,
                [Operand::Register(ret), ZERO, ZERO],
                P4::None,
                0,
            )?,
            Some(counter),
        )
    } else {
        let halt = halt.ok_or_else(|| internal("missing automatic index halt target"))?;
        (
            emit(
                context,
                Opcode::Rewind,
                [Operand::Cursor(cursor), halt, ZERO],
                P4::None,
                0,
            )?,
            None,
        )
    };
    let skip = if partial.is_empty() {
        None
    } else {
        let skip = context.with_vdbe(|vdbe| vdbe.new_label())?;
        for slot in partial {
            ExprEmitter::new(context, &mut lowerer.0).expr_if_false(
                &info.clause.terms[slot].expr,
                Operand::Label(skip),
                true,
            )?;
        }
        Some(skip)
    };
    let (record, base) =
        context.with_parse(|parse| Ok((get_temp_reg(parse)?, get_temp_range(parse, count)?)))?;
    // Only physical columns appear in automatic indexes. Load through the
    // expression emitter so generated columns and WITHOUT ROWID layouts work.
    for slot in 0..count {
        let col = lowerer
            .0
            .transient_index(index_id)
            .and_then(|idx| idx.columns.get(slot as usize).copied())
            .ok_or_else(|| internal("missing transient automatic index column"))?;
        let raw_column = i32::from(index_column(col)?);
        let target = register_offset(base, slot)?;
        ExprEmitter::new(context, &mut lowerer.0)
            .expr_code_get_column_of_table(table_id, cursor, raw_column, target)?;
        if let IndexedColumn::Column(col) = col {
            if !table.columns[usize::from(col)]
                .flags
                .contains(ColumnFlags::VIRTUAL)
            {
                context.with_vdbe(|vdbe| {
                    vdbe.code().delete_prior_opcode(Opcode::RealAffinity);
                    Ok(())
                })?;
            }
        }
    }
    emit(
        context,
        Opcode::MakeRecord,
        [
            Operand::Register(base),
            Operand::Int(count as i32),
            Operand::Register(record),
        ],
        P4::None,
        0,
    )?;
    if let Some(filter) = filter {
        emit_filter_add(context, filter, base, equalities)?;
    }
    emit(
        context,
        Opcode::IdxInsert,
        [
            Operand::Cursor(index_cursor),
            Operand::Register(record),
            ZERO,
        ],
        P4::None,
        u16::from(OPFLAG_USESEEKRESULT),
    )?;
    if let Some(skip) = skip {
        context.resolve_label(skip)?;
    }
    if let (Some((_, _, result)), Some(counter)) = (coroutine, counter) {
        let sequence = register_offset(base, u32::from(key_columns))?;
        context.with_vdbe(|vdbe| {
            let code = vdbe.code();
            code.change_p2(counter, Operand::Register(sequence))?;
            translate_column_to_copy(code, top, cursor, result, Some(index_cursor))?;
            code.emit_goto(Operand::Address(top))
        })?;
        source.0[from].via_coroutine = false;
        resolve_jump(context, top)?;
    } else {
        const STMTSTATUS_AUTOINDEX: u16 = 3;
        emit(
            context,
            Opcode::Next,
            [
                Operand::Cursor(cursor),
                Operand::Address(Pc(top.0 + 1)),
                ZERO,
            ],
            P4::None,
            STMTSTATUS_AUTOINDEX,
        )?;
        if item.join.contains(JoinType::LEFT) {
            resolve_jump(context, top)?;
        }
    }
    context.with_parse(|parse| {
        release_temp_range(parse, base, count);
        release_temp_reg(parse, record);
        Ok(())
    })?;
    resolve_jump(context, once)
}

pub(crate) fn construct_bloom_filter<S: WhereCodeServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    source: &SrcList,
    info: &mut WhereInfo,
    first_level: usize,
    not_ready: Bitmask,
) -> DbResult<()> {
    let (indexed, partial) = context.with_parse(|parse| {
        Ok((
            mem::take(&mut parse.indexed_exprs),
            mem::take(&mut parse.partial_index_exprs),
        ))
    })?;
    let result = emit_bloom_filters(context, lowerer, source, info, first_level, not_ready);
    context.with_parse(|parse| {
        parse.indexed_exprs = indexed;
        parse.partial_index_exprs = partial;
        Ok(())
    })?;
    result
}

fn bloom_size(rows: LogEst) -> i32 {
    log_est_to_int(rows).clamp(10_000, 10_000_000) as i32
}

fn emit_bloom_filters<S: WhereCodeServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    source: &SrcList,
    info: &mut WhereInfo,
    first_level: usize,
    not_ready: Bitmask,
) -> DbResult<()> {
    if first_level >= info.levels.len() {
        return Err(internal("missing Bloom filter level"));
    }
    let once = emit(context, Opcode::Once, [ZERO; 3], P4::None, 0)?;
    for level_no in first_level..info.levels.len() {
        let level = &info.levels[level_no];
        let from = usize::from(level.from);
        let item = source
            .0
            .get(from)
            .ok_or_else(|| internal("missing Bloom filter source"))?;
        if level_no != first_level
            && (item
                .join
                .intersects(JoinType::LEFT.union(JoinType::LEFT_OF_RIGHT_JOIN))
                || level.selected_loop.is_none())
        {
            continue;
        }
        let loop_ = selected_loop(info, level)?;
        let flags = loop_.plan.flags;
        if level_no != first_level
            && (loop_.plan.prereq & not_ready != 0
                || flags & (WHERE_BLOOMFILTER | WHERE_COLUMN_IN) != WHERE_BLOOMFILTER)
        {
            continue;
        }
        if flags & WHERE_BLOOMFILTER == 0 || flags & WHERE_IDX_ONLY != 0 {
            return Err(internal("invalid Bloom filter loop"));
        }
        let loop_id = level
            .selected_loop
            .ok_or_else(|| internal("missing Bloom filter loop"))?;
        let table_id = item
            .table
            .ok_or_else(|| internal("missing Bloom filter table"))?;
        let db = lowerer.0.database_for_table(context, table_id)?;
        let rows = context.catalog_table(db, table_id)?.row_estimate;
        let cursor = level
            .table_cursor
            .ok_or_else(|| internal("missing Bloom filter cursor"))?;
        let (key, width) = if flags & WHERE_IPK != 0 {
            (None, 1)
        } else {
            let WhereLoopDetail::Btree(btree) = &loop_.plan.detail else {
                return Err(internal("Bloom filter needs a B-tree loop"));
            };
            let index_id = btree
                .index
                .ok_or_else(|| internal("missing Bloom filter index"))?;
            let index = context.catalog_index_owned(db, index_id)?;
            if btree.equalities == 0
                || index.table != table_id
                || !crate::whereexpr::where_loop_bloomable(loop_, Some(&index))
            {
                return Err(internal("invalid Bloom filter key"));
            }
            (Some(index), btree.equalities)
        };

        lowerer.where_explain_bloom_filter(context, source, info, level_no)?;
        let skip = context.with_vdbe(|vdbe| vdbe.new_label())?;
        let filter = init_filter(context, bloom_size(rows))?;
        info.levels[level_no].filter = Some(filter);
        let top = emit(
            context,
            Opcode::Rewind,
            [Operand::Cursor(cursor), ZERO, ZERO],
            P4::None,
            0,
        )?;
        for term in &info.clause.terms {
            if term.flags & TERM_VIRTUAL == 0
                && single_table_constraint(&mut lowerer.0, source, from, &term.expr)?
            {
                ExprEmitter::new(context, &mut lowerer.0).expr_if_false(
                    &term.expr,
                    Operand::Label(skip),
                    true,
                )?;
            }
        }
        if let Some(index) = key {
            let count = u32::from(width);
            let base = context.with_parse(|parse| get_temp_range(parse, count))?;
            load_index_columns(context, &mut lowerer.0, &index, cursor, base, count)?;
            emit_filter_add(context, filter, base, width)?;
            context.with_parse(|parse| {
                release_temp_range(parse, base, count);
                Ok(())
            })?;
        } else {
            let reg = context.with_parse(get_temp_reg)?;
            emit(
                context,
                Opcode::Rowid,
                [Operand::Cursor(cursor), Operand::Register(reg), ZERO],
                P4::None,
                0,
            )?;
            emit_filter_add(context, filter, reg, width)?;
            context.with_parse(|parse| {
                release_temp_reg(parse, reg);
                Ok(())
            })?;
        }
        context.resolve_label(skip)?;
        emit(
            context,
            Opcode::Next,
            [
                Operand::Cursor(cursor),
                Operand::Address(Pc(top.0 + 1)),
                ZERO,
            ],
            P4::None,
            0,
        )?;
        resolve_jump(context, top)?;
        info.loops[loop_id].plan.flags &= !WHERE_BLOOMFILTER;
    }
    resolve_jump(context, once)
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use core::sqliteint::{
        Column, ColumnType, ExprDetail, ExprList, ExprLiteral, OnClauseKind, Parse, SchemaId,
        Select, TableFlags, TableKind,
    };
    use syntax::parse::{TK_CAST, TK_EQ, TK_INTEGER, TK_LT};
    use vm::ProgramLayout;

    use super::*;
    use crate::actions::CompilerActions;
    use crate::delete::tests::{column, Host};
    use crate::expr::ast_affinity::expr_list_append;
    use crate::select::rewrite::transient_table;
    use crate::spine::CompileState;

    fn token(op: u8) -> Expr {
        Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0))
    }

    fn column_expr(cursor: CursorId, number: i16) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.table_or_register = cursor.0 as i32;
        expr.column_or_variable = number;
        expr
    }

    fn term(left: CursorId, operator: u16, rhs: Expr) -> WhereTerm {
        let mut expr = token(if operator & WO_LT != 0 { TK_LT } else { TK_EQ });
        expr.left = Some(Box::new(column_expr(left, 0)));
        expr.right = Some(Box::new(rhs));
        WhereTerm {
            expr: Rc::new(expr),
            predicate_id: None,
            truth_prob: 1,
            flags: 0,
            operator,
            children: 0,
            match_op: 0,
            parent: None,
            left_cursor: Some(left),
            detail: WhereTermDetail::Column {
                column: 0,
                field: 0,
            },
            prereq_right: 0,
            prereq_all: 0,
        }
    }

    fn make_table(columns: usize) -> PlanningTable {
        let column = Column {
            name: Box::from(&b"x"[..]),
            declared_type: None,
            standard_type: ColumnType::Custom,
            collation: None,
            affinity: Affinity::Blob,
            not_null: ConflictAction::None,
            size_estimate: 1,
            name_hash: 0,
            default_index: None,
            flags: ColumnFlags::default(),
        };
        PlanningTable {
            name: Box::from(&b"v"[..]),
            columns: vec![column; columns],
            indexes: Vec::new(),
            root: SchemaRoot::Unassigned,
            schema: SchemaId(0),
            flags: TableFlags::default(),
            integer_primary_key_column: None,
            non_virtual_columns: columns as u16,
            row_estimate: 100,
            row_size_estimate: 1,
            is_view: false,
            is_virtual: true,
        }
    }

    #[test]
    fn selectivity_applies_hints_and_preserves_the_small_table_ceiling() {
        let lower = term(CursorId(1), WO_GT, token(TK_INTEGER));
        let upper = term(CursorId(1), WO_LT, token(TK_INTEGER));
        let mut hinted = term(CursorId(1), WO_GT, token(TK_INTEGER));
        hinted.truth_prob = -6;
        let mut null_bound = term(CursorId(1), WO_GT, token(TK_INTEGER));
        null_bound.flags = TERM_VNULL;

        assert_eq!(where_range_scan_est(100, Some(&lower), None), 80);
        assert_eq!(where_range_scan_est(100, Some(&lower), Some(&upper)), 40);
        assert_eq!(where_range_scan_est(100, Some(&hinted), Some(&upper)), 74);
        assert_eq!(where_range_scan_est(100, Some(&null_bound), None), 99);
        assert_eq!(where_range_scan_est(10, Some(&lower), Some(&upper)), 8);
    }

    #[test]
    fn or_costs_keep_the_output_minimum_only_for_dominance_replacements() {
        let entry = |prereq, run_cost, output_rows| WhereOrCost {
            prereq,
            run_cost,
            output_rows,
        };
        let mut costs = WhereOrSet::default();
        assert!(where_or_insert(&mut costs, entry(3, 10, 4)));
        assert!(where_or_insert(&mut costs, entry(1, 10, 8)));
        assert_eq!(costs.entries[0].output_rows, 4);
        assert!(!where_or_insert(&mut costs, entry(5, 11, 0)));
        assert!(where_or_insert(&mut costs, entry(2, 20, 1)));
        assert!(where_or_insert(&mut costs, entry(4, 15, 2)));
        assert!(!where_or_insert(&mut costs, entry(8, 20, 0)));
        assert!(where_or_insert(&mut costs, entry(8, 19, 9)));
        assert_eq!(costs.entries[1].prereq, 8);
        assert_eq!(costs.entries[1].output_rows, 9);
    }

    #[test]
    fn scan_resumes_across_enclosing_clauses_without_using_outer_on_transitively() {
        let a = CursorId(1);
        let b = CursorId(2);
        let c = CursorId(3);
        let mut outer_on = term(b, WO_EQ, token(TK_INTEGER));
        Rc::get_mut(&mut outer_on.expr)
            .unwrap()
            .mark_on_origin(b, OnClauseKind::Outer);
        let clause = WhereClause {
            terms: vec![term(a, WO_EQ | WO_EQUIV, column_expr(b, 0)), outer_on],
            ..WhereClause::default()
        };
        let outer = WhereClause {
            terms: vec![
                term(b, WO_EQ | WO_EQUIV, column_expr(a, 0)),
                term(b, WO_EQ | WO_EQUIV, column_expr(c, 0)),
                term(c, WO_EQ, token(TK_INTEGER)),
            ],
            ..WhereClause::default()
        };
        let mut host = Host::new();
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 1000);
        let mut context = Context::new(&mut state, Default::default(), Default::default(), 0);
        let mut services = CompilerActions::default();
        let enclosing = [&outer];
        let mut scan = where_scan_init(
            &mut context,
            &mut services,
            &clause,
            &enclosing,
            (a, 0),
            u32::from(WO_EQ),
            None,
        )
        .unwrap();
        let mut next = || {
            scan.where_scan_next(&mut context, &mut services)
                .unwrap()
                .map(|reference| (reference.outer_depth, reference.term))
        };
        assert_eq!(next(), Some((0, 0)));
        assert_eq!(next(), Some((1, 1)));
        assert_eq!(next(), Some((1, 2)));
        assert_eq!(next(), None);
        assert_eq!(next(), None);
    }

    #[test]
    fn scan_checks_each_vector_in_field_against_the_composite_index() {
        let cursor = CursorId(1);
        let error = DbError::new(ResultCode::ERROR_MISSING_COLLSEQ, "IN collation unavailable");
        for failed_collation in [false, true] {
            let mut host = Host::new();
            host.binary_collation_error = failed_collation.then(|| error.clone());
            let mut parse = Parse::default();
            let mut state = CompileState::new(&mut host, &mut parse, 1000);
            let mut context = Context::new(&mut state, Default::default(), Default::default(), 0);
            let table = context
                .store_transient_table(transient_table(
                    b"t".as_slice().into(),
                    [b"a", b"b", b"c"]
                        .map(|name| column(name, Affinity::Text))
                        .to_vec(),
                    TableKind::View { select: Box::default() },
                ))
                .unwrap();
            let mut index = crate::build::indexes::allocate_index_object(3).unwrap();
            index.table = table;
            index.key_columns = 3;
            index.columns = (0..3).map(IndexedColumn::Column).collect();
            index.collations = vec![
                KeyCollation::IntrinsicBinary,
                KeyCollation::IntrinsicBinary,
                KeyCollation::Named(b"NOCASE".as_slice().into()),
            ];
            let mut lhs = ExprList::default();
            let mut rhs = ExprList::default();
            for (slot, ty) in [b"TEXT".as_slice(), b"INTEGER", b"TEXT"].into_iter().enumerate() {
                let mut field = column_expr(cursor, slot as i16);
                field.detail = ExprDetail::Table(Some(table));
                expr_list_append(&mut lhs, field).unwrap();
                let mut cast = token(TK_CAST);
                cast.literal = ExprLiteral::Token(ty.into());
                cast.left = Some(Box::new(token(TK_INTEGER)));
                expr_list_append(&mut rhs, cast).unwrap();
            }
            let mut vector = token(TK_VECTOR);
            vector.arguments = ExprArguments::List(lhs);
            let mut predicate = token(TK_IN);
            predicate.left = Some(Box::new(vector));
            predicate.arguments = ExprArguments::Select(Box::new(Select {
                result: rhs,
                ..Select::default()
            }));
            let predicate = Rc::new(predicate);
            let clause = WhereClause {
                terms: (0..3)
                    .map(|slot| {
                        let mut entry = term(cursor, WO_IN, token(TK_INTEGER));
                        entry.expr = Rc::clone(&predicate);
                        entry.detail = WhereTermDetail::Column {
                            column: slot,
                            field: slot as u16 + 1,
                        };
                        entry
                    })
                    .collect(),
                ..WhereClause::default()
            };
            let mut services = CompilerActions::default();
            let mut scan = |slot, index: &Index| {
                where_scan_init(
                    &mut context,
                    &mut services,
                    &clause,
                    &[],
                    (cursor, slot),
                    u32::from(WO_IN),
                    Some(index),
                )?
                .where_scan_next(&mut context, &mut services)
                .map(|term| term.map(|term| term.term))
            };
            if failed_collation {
                assert_eq!(scan(0, &index), Err(error.clone()));
                assert_eq!(
                    scan(1, &index),
                    Ok(None),
                    "reject affinity before resolving collation"
                );
            } else {
                assert_eq!(scan(0, &index), Ok(Some(0)));
                assert_eq!(scan(1, &index), Ok(None));
                assert_eq!(scan(2, &index), Ok(None));
                index.collations[2] = KeyCollation::IntrinsicBinary;
                assert_eq!(scan(2, &index), Ok(Some(2)));
            }
        }
    }

    #[test]
    fn inner_on_cannot_drive_the_right_side_of_an_outer_join() {
        let cursor = CursorId(3);
        let mut source = SrcItem {
            cursor: Some(cursor),
            join: JoinType::LEFT,
            ..SrcItem::default()
        };
        let mut constraint = term(cursor, WO_EQ, token(TK_INTEGER));
        assert!(!constraint_compatible_with_outer_join(&constraint, &source));
        Rc::get_mut(&mut constraint.expr)
            .unwrap()
            .mark_on_origin(cursor, OnClauseKind::Inner);
        assert!(!constraint_compatible_with_outer_join(&constraint, &source));
        source.join = JoinType::LEFT_OF_RIGHT_JOIN;
        assert!(constraint_compatible_with_outer_join(&constraint, &source));
        source.cursor = Some(CursorId(4));
        assert!(!constraint_compatible_with_outer_join(&constraint, &source));
    }

    #[test]
    fn covering_index_keeps_high_columns_and_primary_key_fields() {
        let mut table = make_table(65);
        table.flags = TableFlags::WITHOUT_ROWID;
        table.columns[1].flags = ColumnFlags::PRIMARY_KEY;
        table.columns[64].flags = ColumnFlags::PRIMARY_KEY;
        let source = SrcItem {
            col_used: (1 << 2) | TOPBIT,
            ..SrcItem::default()
        };

        let indexed = auto_index_column_mask(1) | auto_index_column_mask(64);
        assert_eq!(
            auto_index_covering_columns(&source, &table, indexed, 0).collect::<Vec<_>>(),
            [1, 2, 63, 64]
        );
        assert_eq!(
            auto_index_covering_columns(&source, &table, indexed, 1 << 1).collect::<Vec<_>>(),
            [2, 63, 64]
        );
        assert_eq!(bloom_size(log_est(4)), 10_000);
        assert_eq!(bloom_size(log_est(100_000_000)), 10_000_000);
    }

    #[test]
    fn coroutine_rewrite_is_limited_to_the_cursor_and_span_and_clears_subtype() {
        let mut code = ProgramBuilder::new(ProgramLayout::default());
        let before = code
            .emit(Instruction::new(Opcode::Column, 3, 1, 9))
            .unwrap();
        let start = code
            .emit(Instruction::new(Opcode::Column, 3, 2, 10))
            .unwrap();
        let other = code
            .emit(Instruction::new(Opcode::Column, 4, 1, 9))
            .unwrap();
        let rowid = code
            .emit(Instruction::new(Opcode::Rowid, 3, 11, 0))
            .unwrap();
        translate_column_to_copy(
            &mut code,
            start,
            CursorId(3),
            Register(6),
            Some(CursorId(7)),
        )
        .unwrap();

        assert_eq!(code.instruction_mut(before).unwrap().opcode, Opcode::Column);
        assert_eq!(code.instruction_mut(other).unwrap().opcode, Opcode::Column);
        let copy = code.instruction_mut(start).unwrap();
        assert_eq!(copy.opcode, Opcode::Copy);
        assert_eq!(
            (copy.p1, copy.p2, copy.p3, copy.p5),
            (
                Operand::Register(Register(8)),
                Operand::Register(Register(10)),
                ZERO,
                2
            )
        );
        let sequence = code.instruction_mut(rowid).unwrap();
        assert_eq!(
            (sequence.opcode, sequence.p1, sequence.p2),
            (
                Opcode::Sequence,
                Operand::Cursor(CursorId(7)),
                Operand::Int(11)
            )
        );
        assert_eq!(
            translate_column_to_copy(&mut code, Pc(5), CursorId(3), Register(6), None)
                .unwrap_err()
                .code,
            ResultCode::INTERNAL
        );
    }
}
