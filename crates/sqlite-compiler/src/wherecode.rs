//! VDBE loop prologues for selected WHERE plans.

use std::{num::NonZeroU32, rc::Rc, sync::Arc};

use core::sqliteint::{
    Affinity, Bitmask, Column, ColumnFlags, ConflictAction, CursorId, DbError, DbResult, Expr,
    ExprArguments, ExprDetail, ExprFlags, ExprList, ExprListItem, ExprListRef, ExprLiteral, ExprOp,
    ExprOrigin, InIndex, Index, IndexId, IndexedColumn, JoinType, KeyInfo, OnePass, Optimization,
    Pc, Register, ResultCode, SelectFlags, SelectId, SortFlags, SourceArguments, SourceBinding,
    SrcItem, SrcList, Table, TableId, WhereFlags, OPFLAG_USESEEKRESULT, SQLITE_JUMPIFNULL,
    XN_ROWID,
};
use syntax::parse::{
    TK_AND, TK_COLUMN, TK_EQ, TK_GE, TK_GT, TK_IN, TK_INTEGER, TK_IS, TK_ISNULL, TK_LE, TK_LT,
    TK_REGISTER, TK_SELECT, TK_VECTOR,
};
use vm::{Instruction, Opcode, Operand, ProgramBuilder, P4};

use crate::expr::analysis_subqueries::expr_needs_no_affinity_change as needs_no_affinity_change;
use crate::expr::ast_affinity::compare_affinity;
use crate::expr::emit::{ExprEmitServices, ExprEmitter};
use crate::expr::matching_aggregates::{
    expr_compare, expr_covered_by_index, get_temp_range, get_temp_reg, release_temp_range,
    release_temp_reg, ExprComparison,
};
use crate::spine::CompileContext;
use crate::whereint::*;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;

const ZERO: Operand = Operand::Int(0);
const OUTER: JoinType = JoinType::LEFT
    .union(JoinType::RIGHT)
    .union(JoinType::LEFT_OF_RIGHT_JOIN);
const JOIN_ON: ExprFlags = ExprFlags::INNER_ON.union(ExprFlags::OUTER_ON);
const SUBSCAN: WhereFlags = WhereFlags::OR_SUBCLAUSE.union(WhereFlags::RIGHT_JOIN);
const FULLSCAN_STEP: u8 = 1;
const INDEX_CONSTRAINT_OFFSET: u8 = 74;
const EXPR_DEPTH_LIMIT: usize = 3;

pub(crate) struct InLoopIndex {
    pub kind: InIndex,
    pub cursor: CursorId,
    /// Maps the projected RHS fields to columns on this cursor.
    pub columns: Vec<usize>,
}

/// Ports owned by WHERE planning and expression/IN lowering, not by a connection.
pub(crate) trait WhereCodeServices: ExprEmitServices + WherePlanner {
    fn where_begin(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        source: &SrcList,
        predicate: Option<&Expr>,
        flags: WhereFlags,
        or_cursor: Option<CursorId>,
    ) -> DbResult<WhereInfo>;

    fn where_end(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        source: &SrcList,
        info: WhereInfo,
    ) -> DbResult<()>;

    /// Copy the resolved source, including its cursor and any coroutine state.
    fn duplicate_source(&mut self, source: &SrcItem) -> DbResult<SrcItem>;

    fn find_in_loop(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        expr: &Expr,
    ) -> DbResult<InLoopIndex>;

    fn code_rhs_of_in(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        expr: &Expr,
        cursor: CursorId,
    ) -> DbResult<()>;

    fn expr_affinity(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        expr: &Expr,
    ) -> DbResult<Affinity>;

    fn expr_can_be_null(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        expr: &Expr,
    ) -> DbResult<bool>;

    fn expr_is_table_constant(&mut self, expr: &Expr, cursor: CursorId) -> DbResult<bool>;

    fn primary_key_info(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        table: TableId,
    ) -> DbResult<Arc<KeyInfo>>;

    /// Automatic indexes belong to the planner, not to the catalog.
    fn transient_index(&self, _id: IndexId) -> Option<&Index> {
        None
    }
}

pub(crate) struct WhereLowerer<S>(pub S);

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn number(value: usize) -> DbResult<Operand> {
    i32::try_from(value)
        .map(Operand::Int)
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "WHERE operand is too large"))
}

fn int(value: usize) -> DbResult<i32> {
    number(value)?.as_i32()
}

fn reg_offset(base: Register, offset: usize) -> DbResult<Register> {
    let offset = int(offset)? as u32;
    base.0
        .checked_add(offset)
        .filter(|&value| i32::try_from(value).is_ok())
        .map(Register)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "WHERE register range is too large"))
}

fn registers(context: &mut Context<'_, '_, '_>, count: usize) -> DbResult<Register> {
    if let Some(count) = NonZeroU32::new(int(count)? as u32) {
        context.alloc_registers(count)
    } else {
        context.with_parse(|parse| reg_offset(Register(parse.registers), 1))
    }
}

fn temp_range(context: &mut Context<'_, '_, '_>, count: usize) -> DbResult<Register> {
    context.with_parse(|parse| get_temp_range(parse, int(count)? as u32))
}

fn cursor(context: &mut Context<'_, '_, '_>) -> DbResult<CursorId> {
    context.alloc_cursors(NonZeroU32::MIN)
}

fn emit(
    context: &mut Context<'_, '_, '_>,
    opcode: Opcode,
    p1: Operand,
    p2: Operand,
    p3: Operand,
) -> DbResult<Pc> {
    emit_full(context, opcode, [p1, p2, p3], P4::None, 0)
}

fn emit_full(
    context: &mut Context<'_, '_, '_>,
    opcode: Opcode,
    [p1, p2, p3]: [Operand; 3],
    p4: P4,
    p5: u16,
) -> DbResult<Pc> {
    context.with_vdbe(|draft| {
        draft.code().emit(Instruction {
            opcode,
            p1,
            p2,
            p3,
            p4,
            p5,
        })
    })
}

fn emit_key(
    context: &mut Context<'_, '_, '_>,
    op: Opcode,
    p1: Operand,
    p2: Operand,
    key: Register,
    width: usize,
) -> DbResult<Pc> {
    emit_full(
        context,
        op,
        [p1, p2, Operand::Register(key)],
        P4::Int32(int(width)?),
        0,
    )
}

fn next_pc(context: &mut Context<'_, '_, '_>) -> DbResult<Pc> {
    context.with_vdbe(|draft| Ok(draft.code().next_pc()))
}

fn label(context: &mut Context<'_, '_, '_>) -> DbResult<Operand> {
    context.with_vdbe(|draft| draft.new_label().map(Operand::Label))
}

fn resolve(context: &mut Context<'_, '_, '_>, target: Operand) -> DbResult<()> {
    let Operand::Label(target) = target else {
        return Err(internal("WHERE target is not a label"));
    };
    context.resolve_label(target)
}

fn jump_here(context: &mut Context<'_, '_, '_>, from: Pc) -> DbResult<()> {
    context.with_vdbe(|draft| draft.code().jump_here(from))
}

fn end(op: Opcode, p1: Operand, p2: Operand, p3: u8, p5: u8) -> WhereLoopEnd {
    WhereLoopEnd { op, p1, p2, p3, p5 }
}

fn selected(info: &WhereInfo, level: usize) -> DbResult<WhereLoopId> {
    info.levels
        .get(level)
        .and_then(|level| level.selected_loop)
        .filter(|&id| id < info.loops.len())
        .ok_or_else(|| internal("WHERE level has no selected loop"))
}

fn source_for(source: &SrcList, from: u8) -> DbResult<&SrcItem> {
    source
        .0
        .get(usize::from(from))
        .ok_or_else(|| internal("WHERE source out of range"))
}

fn table_id(source: &SrcItem) -> DbResult<TableId> {
    source
        .table
        .ok_or_else(|| internal("WHERE source has no table"))
}

fn btree(plan: &WhereLoopPlan) -> DbResult<&WhereBtreeLoop> {
    match &plan.detail {
        WhereLoopDetail::Btree(btree) => Ok(btree),
        WhereLoopDetail::Virtual(_) => Err(internal("expected WHERE B-tree loop")),
    }
}

fn index_id(plan: &WhereLoopPlan) -> DbResult<IndexId> {
    btree(plan)?
        .index
        .ok_or_else(|| internal("WHERE loop has no index"))
}

fn term_id(scan: &WhereLoop, slot: usize) -> DbResult<WhereTermId> {
    scan.terms
        .get(slot)
        .copied()
        .flatten()
        .filter(|term| term.outer_depth == 0)
        .map(|term| term.term)
        .ok_or_else(|| internal("WHERE loop term is not in its active clause"))
}

fn term_at(info: &WhereInfo, scan: WhereLoopId, slot: usize) -> DbResult<&WhereTerm> {
    info.clause
        .terms
        .get(term_id(&info.loops[scan], slot)?)
        .ok_or_else(|| internal("WHERE term out of range"))
}

fn rhs(expr: &Expr) -> DbResult<&Expr> {
    expr.right
        .as_deref()
        .ok_or_else(|| internal("WHERE comparison has no RHS"))
}

fn opcode(expr: &Expr) -> u8 {
    match expr.op {
        ExprOp::Token(op) => op,
        ExprOp::Register => TK_REGISTER,
        ExprOp::Column => TK_COLUMN,
        ExprOp::Raise(_) => syntax::parse::TK_RAISE,
    }
}

fn select_width(expr: &Expr) -> Option<usize> {
    match &expr.arguments {
        ExprArguments::Select(select) => Some(select.result.0.len()),
        _ => None,
    }
}

fn is_vector(expr: &Expr) -> bool {
    let op = if opcode(expr) == TK_REGISTER {
        expr.op2
    } else {
        opcode(expr)
    };
    op == TK_VECTOR || (op == TK_SELECT && select_width(expr).is_some_and(|n| n > 1))
}

fn vector_field(expr: &Expr, field: usize) -> DbResult<&Expr> {
    if !is_vector(expr) {
        return if field == 0 {
            Ok(expr)
        } else {
            Err(internal("WHERE scalar used as a row value"))
        };
    }
    let list = match &expr.arguments {
        ExprArguments::List(list) => list,
        ExprArguments::Select(select) => &select.result,
        _ => return Err(internal("WHERE vector has no backing expressions")),
    };
    list.0
        .get(field)
        .map(|item| &item.expr)
        .ok_or_else(|| internal("WHERE row value field out of range"))
}

fn append(text: &mut Vec<u8>, bytes: &[u8]) -> DbResult<()> {
    text.try_reserve(bytes.len())?;
    text.extend_from_slice(bytes);
    Ok(())
}

fn copy_slice<T: Copy>(values: &[T]) -> DbResult<Vec<T>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(values.len())?;
    copy.extend_from_slice(values);
    Ok(copy)
}

pub(crate) enum ExplainSourceName {
    AliasFirst,
    NameFirst,
}

pub(crate) fn append_source_name(
    text: &mut Vec<u8>,
    source: &SrcItem,
    preference: ExplainSourceName,
) -> DbResult<()> {
    if matches!(preference, ExplainSourceName::AliasFirst) {
        if let Some(alias) = &source.alias {
            return append(text, alias);
        }
    }
    if let Some(name) = &source.name {
        if let SourceBinding::Database(database) = &source.binding {
            append(text, database)?;
            append(text, b".")?;
        }
        return append(text, name);
    }
    if let Some(alias) = &source.alias {
        return append(text, alias);
    }
    let SourceBinding::Subquery(subquery) = &source.binding else {
        return Err(internal("unnamed WHERE source is not a subquery"));
    };
    let select = &subquery.select;
    let id = select.id.map_or(0, |id| id.0);
    let name = if select.flags.contains(SelectFlags::NESTED_FROM) {
        format!("(join-{id})")
    } else if select.flags.contains(SelectFlags::MULTI_VALUE) {
        let SourceArguments::ValuesRowCount(rows) = source.arguments else {
            return Err(internal("VALUES source has no row count"));
        };
        format!("{rows}-ROW VALUES CLAUSE")
    } else {
        format!("(subquery-{id})")
    };
    append(text, name.as_bytes())
}

fn explain_index_column_name(columns: &[Column], column: IndexedColumn) -> DbResult<&[u8]> {
    match column {
        IndexedColumn::Rowid => Ok(b"rowid"),
        IndexedColumn::Expression => Ok(b"<expr>"),
        IndexedColumn::Column(column) => columns
            .get(usize::from(column))
            .map(|column| column.name.as_ref())
            .ok_or_else(|| internal("index column out of range")),
    }
}

fn explain_append_term(
    text: &mut Vec<u8>,
    table: &[Column],
    columns: &[IndexedColumn],
    and: bool,
    op: u8,
) -> DbResult<()> {
    if columns.is_empty() {
        return Err(internal("empty EXPLAIN index constraint"));
    }
    if and {
        append(text, b" AND ")?;
    }
    let vector = columns.len() > 1;
    if vector {
        append(text, b"(")?;
    }
    for (i, &column) in columns.iter().enumerate() {
        if i != 0 {
            append(text, b",")?;
        }
        append(text, explain_index_column_name(table, column)?)?;
    }
    if vector {
        append(text, b")")?;
    }
    append(text, &[op])?;
    if vector {
        append(text, b"(")?;
    }
    for i in 0..columns.len() {
        append(text, if i == 0 { b"?" } else { b",?" })?;
    }
    if vector {
        append(text, b")")?;
    }
    Ok(())
}

fn explain_index_range(
    text: &mut Vec<u8>,
    table: &[Column],
    columns: &[IndexedColumn],
    plan: &WhereLoopPlan,
) -> DbResult<()> {
    let btree = btree(plan)?;
    let n_eq = usize::from(btree.equalities);
    if n_eq == 0 && plan.flags & WHERE_BOTH_LIMIT == 0 {
        return Ok(());
    }
    append(text, b" (")?;
    for (i, &column) in columns
        .get(..n_eq)
        .ok_or_else(|| internal("short EXPLAIN index key"))?
        .iter()
        .enumerate()
    {
        if i != 0 {
            append(text, b" AND ")?;
        }
        let skip = i < usize::from(plan.skipped);
        if skip {
            append(text, b"ANY(")?;
        }
        append(text, explain_index_column_name(table, column)?)?;
        append(text, if skip { b")" } else { b"=?" })?;
    }
    let mut and = n_eq != 0;
    for (flag, width, op) in [
        (WHERE_BTM_LIMIT, btree.bottom_width, b'>'),
        (WHERE_TOP_LIMIT, btree.top_width, b'<'),
    ] {
        if plan.flags & flag != 0 {
            let key = columns
                .get(n_eq..n_eq + usize::from(width))
                .ok_or_else(|| internal("short EXPLAIN range key"))?;
            explain_append_term(text, table, key, and, op)?;
            and = true;
        }
    }
    append(text, b")")
}

fn deferred_seek_map(
    columns: &[Column],
    non_virtual: u16,
    keys: &[IndexedColumn],
) -> DbResult<Vec<u32>> {
    let count = columns.len();
    let mut map = Vec::new();
    map.try_reserve_exact(count + 1)?;
    map.resize(count + 1, 0);
    map[0] = int(count)? as u32;
    let mut positions = Vec::new();
    if columns
        .iter()
        .any(|column| column.flags.contains(ColumnFlags::VIRTUAL))
    {
        positions.try_reserve_exact(count)?;
        let mut stored = 1;
        let mut generated = usize::from(non_virtual) + 1;
        for column in columns {
            let next = if column.flags.contains(ColumnFlags::VIRTUAL) {
                &mut generated
            } else {
                &mut stored
            };
            positions.push(*next);
            *next += 1;
        }
        if stored != usize::from(non_virtual) + 1 {
            return Err(internal("inconsistent table storage column count"));
        }
    }
    for (i, &column) in keys.iter().enumerate() {
        if let IndexedColumn::Column(column) = column {
            let column = usize::from(column);
            let slot = if positions.is_empty() {
                column + 1
            } else {
                *positions
                    .get(column)
                    .ok_or_else(|| internal("index column out of range"))?
            };
            *map.get_mut(slot)
                .ok_or_else(|| internal("index column out of range"))? = int(i + 1)? as u32;
        }
    }
    Ok(map)
}

fn disable_term(clause: &mut WhereClause, level: &WhereLevel, mut id: WhereTermId) -> DbResult<()> {
    let mut derived = false;
    loop {
        let term = clause
            .terms
            .get_mut(id)
            .ok_or_else(|| internal("WHERE term out of range"))?;
        if term.flags & TERM_CODED != 0
            || (level.left_join.is_some() && !term.expr.flags.contains(ExprFlags::OUTER_ON))
            || level.not_ready & term.prereq_all != 0
        {
            return Ok(());
        }
        term.flags |= if derived && term.flags & TERM_LIKE != 0 {
            TERM_LIKECOND
        } else {
            TERM_CODED
        };
        let Some(parent) = term.parent else {
            return Ok(());
        };
        let parent_term = clause
            .terms
            .get_mut(parent)
            .ok_or_else(|| internal("WHERE parent term out of range"))?;
        parent_term.children = parent_term
            .children
            .checked_sub(1)
            .ok_or_else(|| internal("invalid WHERE child count"))?;
        if parent_term.children != 0 {
            return Ok(());
        }
        id = parent;
        derived = true;
    }
}

fn code_apply_affinity(
    context: &mut Context<'_, '_, '_>,
    base: Register,
    affinities: &[Affinity],
) -> DbResult<()> {
    context.with_vdbe(|draft| emit_affinity(draft.code(), base, affinities))
}

fn emit_affinity(
    code: &mut ProgramBuilder,
    base: Register,
    affinities: &[Affinity],
) -> DbResult<()> {
    let active = |&affinity: &Affinity| affinity != Affinity::Blob && affinity != Affinity::None;
    if let Some(first) = affinities.iter().position(active) {
        let end = affinities.iter().rposition(active).unwrap() + 1;
        code.emit(Instruction {
            opcode: Opcode::Affinity,
            p1: Operand::Register(reg_offset(base, first)?),
            p2: number(end - first)?,
            p3: ZERO,
            p4: P4::Affinities(Arc::from(copy_slice(&affinities[first..end])?)),
            p5: 0,
        })?;
    }
    Ok(())
}

fn adjust_order_by_col(list: &mut ExprList, fields: &[usize]) -> DbResult<()> {
    for item in &mut list.0 {
        if let ExprListRef::OrderBy { result_column, .. } = &mut item.reference {
            if *result_column != 0 {
                let old = usize::from(*result_column) - 1;
                *result_column = fields
                    .iter()
                    .position(|&field| field == old)
                    .map_or(Ok(0), |i| {
                        u16::try_from(i + 1).map_err(|_| internal("too many IN fields"))
                    })?;
            }
        }
    }
    Ok(())
}

fn project_fields(list: &mut ExprList, fields: &[usize]) -> DbResult<()> {
    let mut old = Vec::new();
    old.try_reserve_exact(list.0.len())?;
    old.extend(list.0.drain(..).map(Some));
    for &field in fields {
        let item = old
            .get_mut(field)
            .and_then(Option::take)
            .ok_or_else(|| internal("invalid projected IN field"))?;
        list.0.push(ExprListItem {
            expr: item.expr,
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
        });
    }
    Ok(())
}

fn remove_unindexable_in_clause_terms(
    context: &mut Context<'_, '_, '_>,
    expr: Expr,
    fields: &[usize],
) -> DbResult<Expr> {
    project_in_fields(expr, fields, || {
        context.with_parse(|parse| {
            parse.next_select_id = parse
                .next_select_id
                .checked_add(1)
                .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many SELECTs"))?;
            Ok(SelectId(parse.next_select_id))
        })
    })
}

fn project_in_fields(
    mut expr: Expr,
    fields: &[usize],
    mut next_id: impl FnMut() -> DbResult<SelectId>,
) -> DbResult<Expr> {
    if fields.is_empty() {
        return Err(internal("IN projection has no fields"));
    }
    let ExprArguments::Select(select) = &mut expr.arguments else {
        return Err(internal("expected IN (SELECT ...)"));
    };
    if fields.len() != select.result.0.len() || fields.iter().copied().ne(0..fields.len()) {
        expr.flags.remove(ExprFlags::SUBROUTINE);
        if matches!(expr.detail, ExprDetail::Subroutine { .. }) {
            expr.detail = ExprDetail::None;
        }
    }
    let mut arm = Some(select.as_mut());
    while let Some(select) = arm {
        project_fields(&mut select.result, fields)?;
        adjust_order_by_col(&mut select.order_by, fields)?;
        adjust_order_by_col(&mut select.group_by, fields)?;
        select.id = Some(next_id()?);
        arm = select.prior.as_deref_mut();
    }
    let left = expr
        .left
        .as_deref_mut()
        .ok_or_else(|| internal("IN has no LHS"))?;
    let ExprArguments::List(list) = &mut left.arguments else {
        return Err(internal("projected IN has no left row value"));
    };
    project_fields(list, fields)?;
    if fields.len() == 1 {
        expr.left = Some(Box::new(list.0.remove(0).expr));
    }
    Ok(expr)
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{DistinctMode, Select};
    use vm::ProgramLayout;

    fn integer(value: u32) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
        expr.literal = ExprLiteral::Integer(value);
        expr.flags.insert(ExprFlags::INT_VALUE);
        expr
    }

    fn term(
        expr: Expr,
        flags: u16,
        parent: Option<usize>,
        children: u8,
        prereq: Bitmask,
    ) -> WhereTerm {
        WhereTerm {
            expr: Rc::new(expr),
            predicate_id: None,
            truth_prob: 0,
            flags,
            operator: WO_EQ,
            children,
            match_op: 0,
            parent,
            left_cursor: None,
            detail: WhereTermDetail::Column {
                column: 0,
                field: 0,
            },
            prereq_right: 0,
            prereq_all: prereq,
        }
    }

    #[test]
    fn derived_like_uses_conditional_check_only_after_both_children_succeed() {
        let mut clause = WhereClause {
            terms: vec![
                term(integer(0), TERM_LIKE, None, 2, 0),
                term(integer(1), TERM_VIRTUAL, Some(0), 0, 0),
                term(integer(2), TERM_VIRTUAL, Some(0), 0, 2),
            ],
            ..WhereClause::default()
        };
        let level = WhereLevel {
            not_ready: 2,
            ..WhereLevel::default()
        };
        disable_term(&mut clause, &level, 1).unwrap();
        disable_term(&mut clause, &level, 1).unwrap();
        disable_term(&mut clause, &level, 2).unwrap();
        assert_eq!(clause.terms[0].children, 1);
        assert_eq!(clause.terms[0].flags, TERM_LIKE);
        disable_term(&mut clause, &WhereLevel::default(), 2).unwrap();
        assert_eq!(clause.terms[0].flags, TERM_LIKE | TERM_LIKECOND);
        assert_eq!(clause.terms[0].children, 0);
    }

    #[test]
    fn left_join_can_disable_on_but_not_where_terms() {
        let mut outer_on = integer(2);
        outer_on.flags.insert(ExprFlags::OUTER_ON);
        let mut clause = WhereClause {
            terms: vec![
                term(integer(1), 0, None, 0, 0),
                term(outer_on, 0, None, 0, 0),
            ],
            ..WhereClause::default()
        };
        let level = WhereLevel {
            left_join: Some(Register(1)),
            ..WhereLevel::default()
        };
        disable_term(&mut clause, &level, 0).unwrap();
        disable_term(&mut clause, &level, 1).unwrap();
        assert_eq!(clause.terms[0].flags & TERM_CODED, 0);
        assert_eq!(clause.terms[1].flags & TERM_CODED, TERM_CODED);
    }

    #[test]
    fn index_affinity_trims_only_the_ends_and_owns_its_operand() {
        let mut builder = ProgramBuilder::new(ProgramLayout::default());
        let mut input = [
            Affinity::None,
            Affinity::Blob,
            Affinity::Text,
            Affinity::Blob,
            Affinity::Numeric,
            Affinity::None,
        ];
        emit_affinity(&mut builder, Register(4), &input).unwrap();
        input.fill(Affinity::Blob);
        emit_affinity(&mut builder, Register(4), &input).unwrap();
        assert_eq!(builder.next_pc(), Pc(1));
        let op = builder.last_instruction().unwrap();
        assert_eq!(
            (op.opcode, op.p1, op.p2),
            (
                Opcode::Affinity,
                Operand::Register(Register(6)),
                Operand::Int(3)
            )
        );
        assert!(matches!(&op.p4, P4::Affinities(affinity)
                if affinity.as_ref() == [Affinity::Text, Affinity::Blob, Affinity::Numeric]));
    }

    fn column(name: &[u8], flags: ColumnFlags) -> Column {
        Column {
            name: name.into(),
            declared_type: None,
            standard_type: core::sqliteint::ColumnType::Custom,
            collation: None,
            affinity: Affinity::Text,
            not_null: ConflictAction::None,
            size_estimate: 0,
            name_hash: 0,
            default_index: None,
            flags,
        }
    }

    #[test]
    fn eqp_index_range_renders_skip_scan_and_both_vector_bounds() {
        let columns = [column(b"first", ColumnFlags::default())];
        let plan = WhereLoopPlan {
            skipped: 1,
            flags: WHERE_INDEXED | WHERE_BOTH_LIMIT,
            detail: WhereLoopDetail::Btree(WhereBtreeLoop {
                equalities: 1,
                bottom_width: 2,
                top_width: 1,
                ..WhereBtreeLoop::default()
            }),
            ..WhereLoopPlan::default()
        };
        let mut text = Vec::new();
        explain_index_range(
            &mut text,
            &columns,
            &[
                IndexedColumn::Column(0),
                IndexedColumn::Expression,
                IndexedColumn::Rowid,
            ],
            &plan,
        )
        .unwrap();
        assert_eq!(text, b" (ANY(first) AND (<expr>,rowid)>(?,?) AND <expr><?)");
    }

    #[test]
    fn deferred_seek_maps_storage_positions_and_uses_last_index_occurrence() {
        use IndexedColumn::{Column as Key, Expression};
        let columns = [
            column(b"a", ColumnFlags::default()),
            column(b"v", ColumnFlags::VIRTUAL),
            column(b"b", ColumnFlags::default()),
            column(b"c", ColumnFlags::default()),
        ];
        let map = deferred_seek_map(&columns, 3, &[Key(2), Expression, Key(1), Key(2)]).unwrap();
        assert_eq!(map, [4, 0, 4, 0, 3]);
    }

    fn item(value: u32, result_column: u16) -> ExprListItem {
        ExprListItem {
            expr: integer(value),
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
                result_column,
                alias: 0,
            },
        }
    }

    fn list(values: &[u32]) -> ExprList {
        ExprList(values.iter().map(|&value| item(value, 0)).collect())
    }

    fn compound_in() -> Expr {
        let mut lhs = Expr::new(ExprOp::Token(TK_VECTOR), ExprOrigin::Offset(0));
        lhs.arguments = ExprArguments::List(list(&[10, 20, 30]));
        let select = Select {
            result: list(&[40, 50, 60]),
            order_by: ExprList(vec![item(1, 3), item(2, 2), item(3, 1)]),
            prior: Some(Box::new(Select {
                result: list(&[70, 80, 90]),
                ..Select::default()
            })),
            ..Select::default()
        };
        let mut expr = Expr::new(ExprOp::Token(TK_IN), ExprOrigin::Offset(0));
        expr.left = Some(Box::new(lhs));
        expr.arguments = ExprArguments::Select(Box::new(select));
        expr.set_in_rhs_materialization(CursorId(1), Some((Pc(5), Register(2))))
            .unwrap();
        expr
    }

    fn values(list: &ExprList) -> Vec<u32> {
        list.0
            .iter()
            .map(|item| match item.expr.literal {
                ExprLiteral::Integer(value) => value,
                _ => panic!("expected integer in projected list"),
            })
            .collect()
    }

    #[test]
    fn vector_in_projects_each_compound_arm_and_remaps_ordinals() {
        let mut id = 4;
        let expr = project_in_fields(compound_in(), &[2, 0], || {
            id += 1;
            Ok(SelectId(id))
        })
        .unwrap();
        assert!(expr.in_rhs_subroutine().is_none());
        let ExprArguments::List(lhs) = &expr.left.as_ref().unwrap().arguments else {
            panic!("expected projected vector")
        };
        let ExprArguments::Select(select) = &expr.arguments else {
            panic!("expected IN SELECT")
        };
        assert_eq!(values(lhs), [30, 10]);
        assert_eq!(values(&select.result), [60, 40]);
        let prior = select.prior.as_ref().unwrap();
        assert_eq!(values(&prior.result), [90, 70]);
        assert_eq!(
            (select.id, prior.id),
            (Some(SelectId(5)), Some(SelectId(6)))
        );
        let ordinals: Vec<_> = select
            .order_by
            .0
            .iter()
            .map(|item| match item.reference {
                ExprListRef::OrderBy { result_column, .. } => result_column,
                _ => panic!("expected ORDER BY reference"),
            })
            .collect();
        assert_eq!(ordinals, [1, 0, 2]);
    }

    #[test]
    fn reduced_in_with_one_field_becomes_scalar_and_bad_fields_fail() {
        let expr = project_in_fields(compound_in(), &[1], || Ok(SelectId(1))).unwrap();
        assert!(matches!(
            expr.left.unwrap().literal,
            ExprLiteral::Integer(20)
        ));
        let invalid = project_in_fields(compound_in(), &[3], || Ok(SelectId(1))).unwrap_err();
        assert_eq!(invalid.code, ResultCode::INTERNAL);
    }

    #[test]
    fn outer_join_defers_non_on_terms_and_terms_from_a_later_on_clause() {
        let mut info = WhereInfo {
            one_pass_cursors: [None; 2],
            continue_target: ZERO,
            break_target: ZERO,
            saved_query_loop: 0,
            control: WhereFlags::ORDER_BY_NORMAL,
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
            levels: Vec::new(),
        };
        info.masks.insert(CursorId(7)).unwrap();
        info.masks.insert(CursorId(11)).unwrap();
        let source = SrcItem {
            join: JoinType::LEFT,
            ..SrcItem::default()
        };
        let level = WhereLevel {
            not_ready: 2,
            ..WhereLevel::default()
        };
        let mut predicate = integer(1);
        assert!(!where_expr_is_ready(&info, &level, &source, &predicate));
        predicate.flags.insert(ExprFlags::OUTER_ON);
        predicate.origin = ExprOrigin::Join(CursorId(11));
        assert!(!where_expr_is_ready(&info, &level, &source, &predicate));
        predicate.origin = ExprOrigin::Join(CursorId(7));
        assert!(where_expr_is_ready(&info, &level, &source, &predicate));
    }
}

fn where_like_optimization_string_fixup(
    context: &mut Context<'_, '_, '_>,
    level: &WhereLevel,
    flags: u16,
) -> DbResult<()> {
    if flags & TERM_LIKEOPT != 0 {
        context.with_vdbe(|draft| {
            let op = draft.code().last_instruction()?;
            if op.opcode != Opcode::String8 || level.like_repeat_counter == 0 {
                return Err(internal(
                    "LIKE range did not emit a string literal and counter",
                ));
            }
            op.p3 = Operand::Register(Register(level.like_repeat_counter >> 1));
            op.p5 = (level.like_repeat_counter & 1) as u16;
            Ok(())
        })?;
    }
    Ok(())
}

// SQLITE_ENABLE_CURSOR_HINTS is not defined by the active profile.
fn code_cursor_hint() {}

fn where_apply_partial_index_constraints(
    truth: &Expr,
    cursor: CursorId,
    clause: &mut WhereClause,
) -> DbResult<()> {
    if opcode(truth) == TK_AND {
        let left = truth
            .left
            .as_deref()
            .ok_or_else(|| internal("partial index AND has no LHS"))?;
        where_apply_partial_index_constraints(left, cursor, clause)?;
        return where_apply_partial_index_constraints(rhs(truth)?, cursor, clause);
    }
    for term in &mut clause.terms {
        if term.flags & TERM_CODED == 0
            && expr_compare(None, Some(&term.expr), Some(truth), Some(cursor))?
                == ExprComparison::Equal
        {
            term.flags |= TERM_CODED;
        }
    }
    Ok(())
}

fn where_expr_is_ready(
    info: &WhereInfo,
    level: &WhereLevel,
    source: &SrcItem,
    expr: &Expr,
) -> bool {
    if !source.join.intersects(OUTER) {
        return true;
    }
    if !expr.flags.intersects(JOIN_ON)
        || (source.join.contains(JoinType::LEFT) && !expr.flags.contains(ExprFlags::OUTER_ON))
    {
        return false;
    }
    matches!(expr.origin, ExprOrigin::Join(cursor) if info.masks.bit_for(cursor) & level.not_ready == 0)
}

fn contains_subquery(expr: &Expr) -> bool {
    if opcode(expr) == syntax::parse::TK_TRUEFALSE {
        return false;
    }
    matches!(expr.arguments, ExprArguments::Select(_))
        || expr.left.as_deref().is_some_and(contains_subquery)
        || expr.right.as_deref().is_some_and(contains_subquery)
        || matches!(&expr.arguments, ExprArguments::List(list)
            if list.0.iter().any(|item| contains_subquery(&item.expr)))
}

impl<S: WhereCodeServices> WhereLowerer<S> {
    fn table<'a>(&self, context: &'a mut Context<'_, '_, '_>, id: TableId) -> DbResult<&'a Table> {
        if Context::is_transient_table_id(id) {
            return context.transient_table(id);
        }
        let db = self.0.database_for_table(context, id)?;
        context.catalog_table(db, id)
    }

    fn index<'a>(
        &'a self,
        context: &'a mut Context<'_, '_, '_>,
        table: TableId,
        id: IndexId,
    ) -> DbResult<&'a Index> {
        let index = match self.0.transient_index(id) {
            Some(index) => index,
            None => {
                let db = self.0.database_for_table(context, table)?;
                context.catalog_index(db, id)?
            }
        };
        if index.table != table {
            return Err(internal("WHERE index belongs to a different table"));
        }
        Ok(index)
    }

    fn explain_detail(
        &self,
        context: &mut Context<'_, '_, '_>,
        source: &SrcItem,
        plan: &WhereLoopPlan,
        control: WhereFlags,
    ) -> DbResult<Vec<u8>> {
        let flags = plan.flags;
        let search = flags & WHERE_BOTH_LIMIT != 0
            || matches!(&plan.detail, WhereLoopDetail::Btree(btree) if btree.equalities != 0)
            || control.intersects(WhereFlags::ORDER_BY_MIN.union(WhereFlags::ORDER_BY_MAX));
        let mut text = Vec::new();
        append(&mut text, if search { b"SEARCH " } else { b"SCAN " })?;
        append_source_name(&mut text, source, ExplainSourceName::AliasFirst)?;
        if source.from_exists {
            append(&mut text, b" EXISTS")?;
        }
        if let WhereLoopDetail::Virtual(vtab) = &plan.detail {
            append(&mut text, b" VIRTUAL TABLE INDEX ")?;
            let number = if vtab.hex_index_number {
                format!("0x{:x}", vtab.index_number)
            } else {
                vtab.index_number.to_string()
            };
            append(&mut text, number.as_bytes())?;
            append(&mut text, b":")?;
            if let Some(name) = &vtab.index_string {
                append(&mut text, name)?;
            }
        } else if flags & WHERE_IPK != 0 {
            if flags & WHERE_CONSTRAINT != 0 {
                append(&mut text, b" USING INTEGER PRIMARY KEY (rowid")?;
                let suffix: &[u8] = if flags & (WHERE_COLUMN_EQ | WHERE_COLUMN_IN) != 0 {
                    b"=?)"
                } else if flags & WHERE_BOTH_LIMIT == WHERE_BOTH_LIMIT {
                    b">? AND rowid<?)"
                } else if flags & WHERE_BTM_LIMIT != 0 {
                    b">?)"
                } else {
                    b"<?)"
                };
                append(&mut text, suffix)?;
            }
        } else {
            let id = table_id(source)?;
            let has_rowid = self.table(context, id)?.has_rowid();
            let index = self.index(context, id, index_id(plan)?)?;
            let using: &[u8] = if !has_rowid && index.is_primary_key() {
                if search {
                    b"PRIMARY KEY"
                } else {
                    b""
                }
            } else if flags & WHERE_PARTIALIDX != 0 {
                b"AUTOMATIC PARTIAL COVERING INDEX"
            } else if flags & WHERE_AUTO_INDEX != 0 {
                b"AUTOMATIC COVERING INDEX"
            } else if flags & (WHERE_IDX_ONLY | WHERE_EXPRIDX) != 0 {
                b"COVERING INDEX "
            } else {
                b"INDEX "
            };
            if !using.is_empty() {
                append(&mut text, b" USING ")?;
                append(&mut text, using)?;
                if using.ends_with(b" ") {
                    append(&mut text, &index.name)?;
                }
                let columns = copy_slice(&index.columns)?;
                let table = self.table(context, id)?;
                explain_index_range(&mut text, &table.columns, &columns, plan)?;
            }
        }
        if source.join.contains(JoinType::LEFT) {
            append(&mut text, b" LEFT-JOIN")?;
        }
        Ok(text)
    }

    fn update_range_affinity_str(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        right: &Expr,
        affinities: &mut [Affinity],
    ) -> DbResult<()> {
        for (i, affinity) in affinities.iter_mut().enumerate() {
            let field = vector_field(right, i)?;
            let other = self.0.expr_affinity(context, field)?;
            if compare_affinity(other, *affinity) == Affinity::Blob
                || needs_no_affinity_change(field, *affinity)?
            {
                *affinity = Affinity::Blob;
            }
        }
        Ok(())
    }

    fn code_expr_or_vector(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        expr: Option<&Expr>,
        base: Register,
        width: usize,
    ) -> DbResult<()> {
        if width == 0 {
            return Err(internal("empty WHERE vector"));
        }
        match expr {
            Some(expr) if is_vector(expr) && opcode(expr) == TK_SELECT => {
                if select_width(expr).is_none_or(|n| n < width) {
                    return Err(internal("short WHERE subquery row"));
                }
                let from = self.0.code_subselect(context, expr)?;
                emit(
                    context,
                    Opcode::Copy,
                    Operand::Register(from),
                    Operand::Register(base),
                    number(width - 1)?,
                )?;
            }
            Some(expr) if is_vector(expr) => {
                for i in 0..width {
                    let field = vector_field(expr, i)?;
                    ExprEmitter::new(context, &mut self.0)
                        .expr_code(Some(field), reg_offset(base, i)?)?;
                }
            }
            _ if width == 1 => ExprEmitter::new(context, &mut self.0).expr_code(expr, base)?,
            _ => return Err(internal("WHERE scalar cannot fill a register range")),
        }
        Ok(())
    }

    fn code_in_term(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        info: &mut WhereInfo,
        level: usize,
        source: &SrcItem,
        (eq, target): (usize, Register),
        mut reverse: bool,
    ) -> DbResult<()> {
        let scan = selected(info, level)?;
        let id = term_id(&info.loops[scan], eq)?;
        let expr = Rc::clone(&term_at(info, scan, eq)?.expr);
        if opcode(&expr) != TK_IN {
            return Err(internal("WHERE IN constraint has the wrong opcode"));
        }
        if let WhereLoopDetail::Btree(btree) = &info.loops[scan].plan.detail {
            if let Some(index) = btree.index {
                reverse ^= self
                    .index(context, table_id(source)?, index)?
                    .sort_orders
                    .get(eq)
                    .is_some_and(|sort| sort.contains(SortFlags::DESC));
            }
        }
        for slot in 0..eq {
            if info.loops[scan].terms[slot].is_some()
                && Rc::ptr_eq(&term_at(info, scan, slot)?.expr, &expr)
            {
                return disable_term(&mut info.clause, &info.levels[level], id);
            }
        }
        let mut slots = Vec::new();
        for slot in eq..info.loops[scan].terms.len() {
            if Rc::ptr_eq(&term_at(info, scan, slot)?.expr, &expr) {
                slots.try_reserve(1)?;
                slots.push(slot);
            }
        }
        let mut projected = Vec::new();
        let mut projection_map = Vec::new();
        let reduced;
        let rhs_expr = if select_width(&expr).is_some_and(|width| width > 1) {
            if slots.len() > 1 {
                info.loops[scan].plan.flags &= !WHERE_IN_SEEKSCAN;
            }
            projected.try_reserve_exact(slots.len())?;
            projection_map.try_reserve_exact(slots.len())?;
            for &slot in &slots {
                let field = usize::from(term_at(info, scan, slot)?.vector_field())
                    .checked_sub(1)
                    .ok_or_else(|| internal("row-value IN field number is zero"))?;
                let mapped = projected
                    .iter()
                    .position(|&old| old == field)
                    .unwrap_or(projected.len());
                if mapped == projected.len() {
                    projected.push(field);
                }
                projection_map.push(mapped);
            }
            reduced = remove_unindexable_in_clause_terms(
                context,
                self.0.duplicate_expr(&expr)?,
                &projected,
            )?;
            &reduced
        } else {
            expr.as_ref()
        };
        let lookup = self.0.find_in_loop(context, rhs_expr)?;
        if lookup.kind == InIndex::Noop {
            return Err(internal("IN loop requires a cursor"));
        }
        reverse ^= lookup.kind == InIndex::Descending;
        let input = Operand::Cursor(lookup.cursor);
        emit(
            context,
            if reverse {
                Opcode::Last
            } else {
                Opcode::Rewind
            },
            input,
            ZERO,
            ZERO,
        )?;
        let current = &mut info.levels[level];
        let loops = match &mut current.detail {
            WhereLevelDetail::None => {
                current.next_in = Some(label(context)?);
                current.detail = WhereLevelDetail::In(Vec::new());
                match &mut current.detail {
                    WhereLevelDetail::In(loops) => loops,
                    _ => unreachable!(),
                }
            }
            WhereLevelDetail::In(loops) => loops,
            WhereLevelDetail::CoveringIndex(_) => {
                return Err(internal("OR loop cannot own IN loops"))
            }
        };
        let flags = &mut info.loops[scan].plan.flags;
        *flags |= WHERE_IN_ABLE;
        if eq != 0 && *flags & WHERE_IN_SEEKSCAN == 0 {
            *flags |= WHERE_IN_EARLYOUT;
        }
        loops.try_reserve(slots.len())?;
        let null_jump = label(context)?;
        for (i, slot) in slots.into_iter().enumerate() {
            let output = Operand::Register(reg_offset(target, slot - eq)?);
            let top = if lookup.kind == InIndex::Rowid {
                emit(context, Opcode::Rowid, input, output, ZERO)?
            } else {
                let column = match projection_map.get(i) {
                    Some(&mapped) => *lookup
                        .columns
                        .get(mapped)
                        .ok_or_else(|| internal("missing IN cursor column mapping"))?,
                    None => 0,
                };
                emit(context, Opcode::Column, input, number(column)?, output)?
            };
            emit(context, Opcode::IsNull, output, null_jump, ZERO)?;
            loops.push(InLoop {
                cursor: lookup.cursor,
                top,
                key_base: Register(
                    target
                        .0
                        .checked_sub(int(eq)? as u32)
                        .ok_or_else(|| internal("invalid IN prefix register"))?,
                ),
                key_prefix: if i == 0 { eq } else { 0 },
                null_jump,
                end_op: if i != 0 {
                    Opcode::Noop
                } else if reverse {
                    Opcode::Prev
                } else {
                    Opcode::Next
                },
            });
        }
        if eq != 0 && *flags & (WHERE_IN_SEEKSCAN | WHERE_VIRTUALTABLE) == 0 {
            let idx = current
                .index_cursor
                .ok_or_else(|| internal("IN seek has no index cursor"))?;
            emit(
                context,
                Opcode::SeekHit,
                Operand::Cursor(idx),
                ZERO,
                number(eq)?,
            )?;
        }
        Ok(())
    }

    fn code_equality_term(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        info: &mut WhereInfo,
        level: usize,
        source: &SrcItem,
        (eq, target): (usize, Register),
        reverse: bool,
    ) -> DbResult<Register> {
        let scan = selected(info, level)?;
        let term = term_at(info, scan, eq)?;
        let expr = Rc::clone(&term.expr);
        let operator = term.operator;
        let register = match opcode(&expr) {
            TK_EQ | TK_IS => ExprEmitter::new(context, &mut self.0)
                .expr_code_target(Some(rhs(&expr)?), target)?,
            TK_ISNULL => {
                emit(context, Opcode::Null, ZERO, Operand::Register(target), ZERO)?;
                target
            }
            TK_IN => {
                self.code_in_term(context, info, level, source, (eq, target), reverse)?;
                target
            }
            _ => return Err(internal("invalid WHERE equality opcode")),
        };
        if info.loops[scan].plan.flags & WHERE_TRANSCONS == 0 || operator & WO_EQUIV == 0 {
            disable_term(
                &mut info.clause,
                &info.levels[level],
                term_id(&info.loops[scan], eq)?,
            )?;
        }
        Ok(register)
    }
}

#[derive(Clone, Copy)]
struct RangeTerm {
    slot: usize,
    width: usize,
}

fn bounds(plan: &WhereLoopPlan) -> DbResult<(Option<RangeTerm>, Option<RangeTerm>)> {
    let btree = btree(plan)?;
    let eq = usize::from(btree.equalities);
    let bottom = (plan.flags & WHERE_BTM_LIMIT != 0).then_some(RangeTerm {
        slot: eq,
        width: usize::from(btree.bottom_width),
    });
    let top = (plan.flags & WHERE_TOP_LIMIT != 0).then_some(RangeTerm {
        slot: eq + usize::from(bottom.is_some()),
        width: usize::from(btree.top_width),
    });
    Ok((bottom, top))
}

fn start_op(constrained: bool, inclusive: bool, reverse: bool) -> Opcode {
    match (constrained, inclusive, reverse) {
        (false, _, false) => Opcode::Rewind,
        (false, _, true) => Opcode::Last,
        (true, false, false) => Opcode::SeekGT,
        (true, false, true) => Opcode::SeekLT,
        (true, true, false) => Opcode::SeekGE,
        (true, true, true) => Opcode::SeekLE,
    }
}

fn end_op(inclusive: bool, reverse: bool) -> Opcode {
    match (inclusive, reverse) {
        (false, false) => Opcode::IdxGE,
        (true, false) => Opcode::IdxGT,
        (false, true) => Opcode::IdxLE,
        (true, true) => Opcode::IdxLT,
    }
}

fn step(reverse: bool) -> Opcode {
    if reverse {
        Opcode::Prev
    } else {
        Opcode::Next
    }
}

fn break_target(info: &WhereInfo, level: usize) -> DbResult<Operand> {
    info.levels[level]
        .break_target
        .ok_or_else(|| internal("WHERE break target missing"))
}

fn next_in(info: &WhereInfo, level: usize) -> DbResult<Operand> {
    info.levels[level]
        .next_in
        .ok_or_else(|| internal("WHERE IN exit missing"))
}

fn continue_target(info: &WhereInfo, level: usize) -> DbResult<Operand> {
    info.levels[level]
        .continue_target
        .ok_or_else(|| internal("WHERE continuation missing"))
}

fn halt_target(info: &WhereInfo, level: usize) -> DbResult<Operand> {
    info.levels[level]
        .halt_target
        .ok_or_else(|| internal("WHERE halt target missing"))
}

fn in_access(op: &Instruction, target: Operand) -> bool {
    (op.opcode == Opcode::Column && op.p3 == target)
        || (op.opcode == Opcode::Rowid && op.p2 == target)
}

fn with_explain<T>(
    context: &mut Context<'_, '_, '_>,
    text: Vec<u8>,
    emit: impl FnOnce(&mut Context<'_, '_, '_>) -> DbResult<T>,
) -> DbResult<T> {
    let parent = context.explain_parent();
    context.with_vdbe(|draft| draft.explain(true, false, text.into()))?;
    let result = emit(context);
    context.tail().explain_pc = parent;
    result
}

fn checked_and(
    context: &mut Context<'_, '_, '_>,
    left: Option<Expr>,
    right: Expr,
    fold_false: bool,
) -> DbResult<Expr> {
    let Some(left) = left else { return Ok(right) };
    let mask = JOIN_ON
        .union(ExprFlags::IS_FALSE)
        .union(ExprFlags::HAS_FUNC);
    if fold_false
        && !context.tail().mode.in_rename_object()
        && left.flags.union(right.flags).0 & mask.0 == ExprFlags::IS_FALSE.0
    {
        let mut zero = Expr::new(ExprOp::Token(TK_INTEGER), left.origin);
        zero.literal = ExprLiteral::Integer(0);
        zero.flags = ExprFlags::INT_VALUE
            .union(ExprFlags::LEAF)
            .union(ExprFlags::IS_FALSE);
        zero.op2 = 1;
        return Ok(zero);
    }
    let mut expr = Expr::new(ExprOp::Token(TK_AND), left.origin);
    expr.flags = ExprFlags(left.flags.union(right.flags).0 & ExprFlags::PROPAGATE.0);
    // The OR wrapper is checked before attaching the already-validated arm.
    let height = if fold_false {
        left.height.max(right.height)
    } else {
        right.height
    };
    expr.height = height.saturating_add(1);
    expr.left = Some(Box::new(left));
    expr.right = Some(Box::new(right));
    let limit = context.connection().limits[EXPR_DEPTH_LIMIT];
    if limit > 0 && expr.height > limit {
        return Err(DbError::new(
            ResultCode::ERROR,
            format!("Expression tree is too large (maximum depth {limit})"),
        ));
    }
    Ok(expr)
}

enum RowIdentity {
    Rowid,
    Key(Vec<IndexedColumn>),
}

impl RowIdentity {
    fn width(&self) -> usize {
        match self {
            Self::Rowid => 1,
            Self::Key(columns) => columns.len(),
        }
    }
}

struct RightMatch {
    cursor: CursorId,
    bloom: Register,
    ret: Register,
    body: Pc,
}

impl From<&WhereRightJoin> for RightMatch {
    fn from(join: &WhereRightJoin) -> Self {
        Self {
            cursor: join.match_cursor,
            bloom: join.bloom,
            ret: join.return_register,
            body: join.subroutine,
        }
    }
}

#[derive(Clone, Copy)]
struct ScanCursor<'a> {
    level: usize,
    source: &'a SrcItem,
    table_cursor: CursorId,
    reverse: bool,
}

impl<S: WhereCodeServices> WhereLowerer<S> {
    fn code_virtual(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        ScanCursor {
            level,
            source,
            table_cursor,
            reverse,
        }: ScanCursor<'_>,
    ) -> DbResult<()> {
        let scan = selected(info, level)?;
        let WhereLoopDetail::Virtual(plan) = &info.loops[scan].plan.detail else {
            return Err(internal("virtual table loop has no virtual plan"));
        };
        let (index_number, handle_in, omit_mask, omit_offset) = (
            plan.index_number,
            plan.handle_in,
            plan.omit_mask,
            plan.omit_offset,
        );
        let count = info.loops[scan].terms.len();
        context.with_parse(|parse| {
            parse.may_abort = true;
            Ok(())
        })?;
        let base = temp_range(context, count + 2)?;
        let mut no_match = break_target(info, level)?;
        for i in 0..count {
            if info.loops[scan].terms[i].is_none() {
                continue;
            }
            let term = term_at(info, scan, i)?;
            let target = reg_offset(base, i + 2)?;
            if term.operator & WO_IN != 0 {
                if i < u32::BITS as usize && handle_in & (1 << i) != 0 {
                    let input_cursor = cursor(context)?;
                    let cache = registers(context, 1)?;
                    self.0.code_rhs_of_in(context, &term.expr, input_cursor)?;
                    emit(
                        context,
                        Opcode::VInitIn,
                        Operand::Cursor(input_cursor),
                        Operand::Register(target),
                        Operand::Register(cache),
                    )?;
                } else {
                    self.code_equality_term(context, info, level, source, (i, target), reverse)?;
                    no_match = next_in(info, level)?;
                }
            } else {
                self.code_expr_or_vector(context, term.expr.right.as_deref(), target, 1)?;
                if term.match_op == INDEX_CONSTRAINT_OFFSET && omit_offset {
                    let offset = inputs
                        .select
                        .and_then(|select| select.offset_register)
                        .ok_or_else(|| internal("omitted virtual table OFFSET has no register"))?;
                    emit(
                        context,
                        Opcode::Integer,
                        ZERO,
                        Operand::Register(offset),
                        ZERO,
                    )?;
                }
            }
        }
        emit(
            context,
            Opcode::Integer,
            Operand::Int(index_number),
            Operand::Register(base),
            ZERO,
        )?;
        emit(
            context,
            Opcode::Integer,
            number(count)?,
            Operand::Register(reg_offset(base, 1)?),
            ZERO,
        )?;
        let WhereLoopDetail::Virtual(plan) = &mut info.loops[scan].plan.detail else {
            unreachable!()
        };
        let index_string = plan.index_string.as_deref().map(copy_slice).transpose()?;
        emit_full(
            context,
            Opcode::VFilter,
            [
                Operand::Cursor(table_cursor),
                no_match,
                Operand::Register(base),
            ],
            index_string.map_or(P4::None, |bytes| P4::Bytes(bytes.into())),
            0,
        )?;
        info.levels[level].end = Some(end(
            if info.one_pass == OnePass::Off {
                Opcode::VNext
            } else {
                Opcode::Noop
            },
            Operand::Cursor(table_cursor),
            Operand::Address(next_pc(context)?),
            0,
            0,
        ));

        for i in 0..count {
            if info.loops[scan].terms[i].is_none() {
                continue;
            }
            let id = term_id(&info.loops[scan], i)?;
            if i < u16::BITS as usize && omit_mask & (1 << i) != 0 {
                disable_term(&mut info.clause, &info.levels[level], id)?;
                continue;
            }
            let term = term_at(info, scan, i)?;
            if term.operator & WO_IN == 0 || (i < u32::BITS as usize && handle_in & (1 << i) != 0) {
                continue;
            }
            let target = reg_offset(base, i + 2)?;
            let WhereLevelDetail::In(loops) = &info.levels[level].detail else {
                return Err(internal("virtual table IN constraint has no loop"));
            };
            // xFilter may have coerced the argument register. Read the RHS again.
            context.with_vdbe(|draft| {
                for input in loops {
                    let op = draft.code().instruction_mut(input.top)?;
                    if in_access(op, Operand::Register(target)) {
                        let op = op.clone();
                        draft.code().emit(op)?;
                        return Ok(());
                    }
                }
                Err(internal(
                    "virtual table IN argument has no corresponding cursor read",
                ))
            })?;
            let left = term
                .expr
                .left
                .as_deref()
                .ok_or_else(|| internal("IN has no LHS"))?;
            let left = vector_field(left, usize::from(term.vector_field().saturating_sub(1)))?;
            let mut value = Expr::new(ExprOp::Register, left.origin);
            value.table_or_register = Operand::Register(target).as_i32()?;
            let mut compare = Expr::new(ExprOp::Token(TK_EQ), left.origin);
            compare.left = Some(Box::new(self.0.duplicate_expr(left)?));
            compare.right = Some(Box::new(value));
            ExprEmitter::new(context, &mut self.0).expr_if_false(
                &compare,
                continue_target(info, level)?,
                true,
            )?;
        }
        Ok(())
    }

    fn code_rowid_lookup(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        ScanCursor {
            level,
            source,
            table_cursor,
            reverse,
        }: ScanCursor<'_>,
        miss: Option<Operand>,
        not_ready: Bitmask,
    ) -> DbResult<()> {
        let temp = registers(context, 1)?;
        let key = self.code_equality_term(context, info, level, source, (0, temp), reverse)?;
        if key != temp {
            context.with_parse(|parse| {
                release_temp_reg(parse, temp);
                Ok(())
            })?;
        }
        let next = next_in(info, level)?;
        let no_match = miss.unwrap_or(next);
        if let Some(filter) = info.levels[level].filter {
            emit(
                context,
                Opcode::MustBeInt,
                Operand::Register(key),
                no_match,
                ZERO,
            )?;
            emit_key(
                context,
                Opcode::Filter,
                Operand::Register(filter),
                no_match,
                key,
                1,
            )?;
            self.filter_pull_down(context, inputs, info, level, next, not_ready)?;
        }
        emit(
            context,
            Opcode::SeekRowid,
            Operand::Cursor(table_cursor),
            no_match,
            Operand::Register(key),
        )?;
        info.levels[level].end = Some(end(Opcode::Noop, ZERO, ZERO, 0, 0));
        Ok(())
    }

    fn code_rowid_range(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        info: &mut WhereInfo,
        level: usize,
        table: CursorId,
        reverse: bool,
    ) -> DbResult<()> {
        let scan = selected(info, level)?;
        let (mut start, mut stop) = bounds(&info.loops[scan].plan)?;
        if reverse {
            std::mem::swap(&mut start, &mut stop);
        }
        let table = Operand::Cursor(table);
        let brk = break_target(info, level)?;
        code_cursor_hint();
        if let Some(bound) = start {
            let expr = Rc::clone(&term_at(info, scan, bound.slot)?.expr);
            let right = rhs(&expr)?;
            let (key, release) = if is_vector(right) {
                let temp = context.with_parse(get_temp_reg)?;
                self.code_expr_or_vector(context, Some(right), temp, 1)?;
                (temp, Some(temp))
            } else {
                let value = ExprEmitter::new(context, &mut self.0).expr_code_temp(right)?;
                disable_term(
                    &mut info.clause,
                    &info.levels[level],
                    term_id(&info.loops[scan], bound.slot)?,
                )?;
                value
            };
            let seek = match opcode(&expr) {
                TK_GT => {
                    if is_vector(right) {
                        Opcode::SeekGE
                    } else {
                        Opcode::SeekGT
                    }
                }
                TK_GE => Opcode::SeekGE,
                TK_LT => {
                    if is_vector(right) {
                        Opcode::SeekLE
                    } else {
                        Opcode::SeekLT
                    }
                }
                TK_LE => Opcode::SeekLE,
                _ => return Err(internal("invalid rowid start constraint")),
            };
            emit(context, seek, table, brk, Operand::Register(key))?;
            if let Some(release) = release {
                context.with_parse(|parse| {
                    release_temp_reg(parse, release);
                    Ok(())
                })?;
            }
        } else {
            emit(
                context,
                start_op(false, true, reverse),
                table,
                halt_target(info, level)?,
                ZERO,
            )?;
        }
        let mut test = None;
        if let Some(bound) = stop {
            let expr = Rc::clone(&term_at(info, scan, bound.slot)?.expr);
            let right = rhs(&expr)?;
            let key = registers(context, 1)?;
            self.code_expr_or_vector(context, Some(right), key, 1)?;
            let strict = !is_vector(right) && matches!(opcode(&expr), TK_LT | TK_GT);
            if !is_vector(right) {
                disable_term(
                    &mut info.clause,
                    &info.levels[level],
                    term_id(&info.loops[scan], bound.slot)?,
                )?;
            }
            test = Some((
                key,
                match (reverse, strict) {
                    (false, false) => Opcode::Gt,
                    (false, true) => Opcode::Ge,
                    (true, false) => Opcode::Lt,
                    (true, true) => Opcode::Le,
                },
            ));
        }
        let top = next_pc(context)?;
        info.levels[level].end = Some(end(step(reverse), table, Operand::Address(top), 0, 0));
        if let Some((key, opcode)) = test {
            let rowid = registers(context, 1)?;
            emit(
                context,
                Opcode::Rowid,
                table,
                Operand::Register(rowid),
                ZERO,
            )?;
            emit_full(
                context,
                opcode,
                [Operand::Register(key), brk, Operand::Register(rowid)],
                P4::None,
                u16::from(Affinity::Numeric as u8 | SQLITE_JUMPIFNULL),
            )?;
        }
        Ok(())
    }

    fn code_range_term(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        info: &mut WhereInfo,
        level: usize,
        bound: RangeTerm,
        (key, affinities): (Register, &mut [Affinity]),
        next: Operand,
    ) -> DbResult<bool> {
        let scan = selected(info, level)?;
        let term = term_at(info, scan, bound.slot)?;
        let expr = Rc::clone(&term.expr);
        let flags = term.flags;
        let inclusive = term.operator & (WO_LE | WO_GE) != 0;
        let right = rhs(&expr)?;
        self.code_expr_or_vector(context, Some(right), key, bound.width)?;
        where_like_optimization_string_fixup(context, &info.levels[level], flags)?;
        if flags & TERM_VNULL == 0 && self.0.expr_can_be_null(context, right)? {
            emit(context, Opcode::IsNull, Operand::Register(key), next, ZERO)?;
        }
        self.update_range_affinity_str(context, right, affinities)?;
        if !is_vector(right) {
            disable_term(
                &mut info.clause,
                &info.levels[level],
                term_id(&info.loops[scan], bound.slot)?,
            )?;
        }
        Ok(inclusive || is_vector(right))
    }

    fn primary_key_columns(
        &self,
        context: &mut Context<'_, '_, '_>,
        table: TableId,
    ) -> DbResult<Vec<IndexedColumn>> {
        let indices = copy_slice(&self.table(context, table)?.indexes)?;
        for id in indices {
            let index = self.index(context, table, id)?;
            if index.is_primary_key() {
                let columns = index
                    .columns
                    .get(..usize::from(index.key_columns))
                    .ok_or_else(|| internal("short primary key descriptor"))?;
                return copy_slice(columns);
            }
        }
        Err(internal("WITHOUT ROWID table has no primary key"))
    }

    fn code_index(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        ScanCursor {
            level,
            source,
            table_cursor,
            reverse,
        }: ScanCursor<'_>,
        miss: Option<Operand>,
        not_ready: Bitmask,
    ) -> DbResult<Option<IndexId>> {
        let scan = selected(info, level)?;
        let plan = &info.loops[scan].plan;
        let index = index_id(plan)?;
        let table = table_id(source)?;
        let eq = usize::from(btree(plan)?.equalities);
        let skipped = usize::from(plan.skipped);
        let (mut start, mut stop) = bounds(plan)?;
        let mut extra = start
            .map_or(0, |bound| bound.width)
            .max(stop.map_or(0, |bound| bound.width));
        let flags = plan.flags;
        let idx = info.levels[level]
            .index_cursor
            .ok_or_else(|| internal("WHERE index cursor missing"))?;
        let index_desc = self.index(context, table, index)?;
        let range_column = index_desc.columns.get(eq).copied();
        let desc = index_desc
            .sort_orders
            .get(eq)
            .is_some_and(|order| order.contains(SortFlags::DESC));
        let seek_steps = index_desc
            .row_estimates
            .first()
            .map(|estimate| (i32::from(*estimate) + 9) / 10);
        let mut seek_past_null = false;
        let mut stop_at_null = false;
        if let Some(top) = stop {
            if term_at(info, scan, top.slot)?.flags & TERM_LIKEOPT != 0 {
                let counter = registers(context, 1)?;
                info.levels[level].like_repeat_counter =
                    (counter.0 << 1) | u32::from(reverse ^ desc);
            }
            if start.is_none() {
                seek_past_null = match range_column {
                    Some(IndexedColumn::Column(column)) => {
                        self.table(context, table)?
                            .columns
                            .get(usize::from(column))
                            .ok_or_else(|| internal("WHERE index column out of range"))?
                            .not_null
                            == ConflictAction::None
                    }
                    Some(IndexedColumn::Expression) => true,
                    _ => false,
                };
            }
        }
        let big_null = if flags & (WHERE_BOTH_LIMIT | WHERE_IN_SEEKSCAN | WHERE_BIGNULL_SORT)
            == WHERE_BIGNULL_SORT
        {
            extra = 1;
            seek_past_null = true;
            let register = registers(context, 1)?;
            if info.levels[level].left_join.is_some() {
                emit(
                    context,
                    Opcode::Integer,
                    ZERO,
                    Operand::Register(register),
                    ZERO,
                )?;
            }
            info.levels[level].big_null_register = Some(register);
            info.levels[level].big_null_target = Some(label(context)?);
            Some(register)
        } else {
            None
        };
        if range_column.is_some() && (reverse ^ desc) {
            std::mem::swap(&mut start, &mut stop);
            std::mem::swap(&mut seek_past_null, &mut stop_at_null);
        }
        let index_cursor = Operand::Cursor(idx);
        if (level != 0 || info.control.contains(WhereFlags::OR_SUBCLAUSE))
            && flags & WHERE_IN_SEEKSCAN != 0
        {
            emit(context, Opcode::NullRow, index_cursor, ZERO, ZERO)?;
        }
        code_cursor_hint();
        let (base, mut affinity) =
            self.code_all_equality_terms(context, info, level, source, reverse, extra)?;
        let repeat = info.levels[level].like_repeat_counter >> 1;
        if repeat != 0 {
            if info.levels[level].next_in == info.levels[level].break_target {
                info.levels[level].next_in = Some(label(context)?);
            }
            emit(
                context,
                Opcode::Integer,
                Operand::Int(1),
                Operand::Register(Register(repeat)),
                ZERO,
            )?;
            info.levels[level].like_repeat = Some(next_pc(context)?);
        }
        let next = match info.levels[level].big_null_target {
            Some(dest) => dest,
            None => next_in(info, level)?,
        };
        let miss = miss.unwrap_or(next);
        let mut start_width = eq;
        let mut inclusive = true;
        let mut constrained = start.is_some() || eq != 0;
        let range_base = reg_offset(base, eq)?;
        let mut stop_affinity = match stop {
            Some(stop) => copy_slice(&affinity[eq..eq + stop.width])?,
            None => Vec::new(),
        };
        if let Some(start) = start {
            inclusive = self.code_range_term(
                context,
                info,
                level,
                start,
                (range_base, &mut affinity[eq..eq + start.width]),
                next,
            )?;
            start_width += start.width;
            seek_past_null = false;
        } else if seek_past_null || big_null.is_some() {
            inclusive = !seek_past_null;
            emit(
                context,
                Opcode::Null,
                ZERO,
                Operand::Register(range_base),
                ZERO,
            )?;
            constrained = true;
            start_width += 1;
        }
        code_apply_affinity(
            context,
            base,
            &affinity[..start_width - usize::from(seek_past_null)],
        )?;
        let mut seek_scan = None;
        if skipped == 0 || start_width != skipped {
            if let Some(flag) = big_null {
                emit(
                    context,
                    Opcode::Integer,
                    Operand::Int(1),
                    Operand::Register(flag),
                    ZERO,
                )?;
            }
            if let Some(filter) = info.levels[level].filter {
                emit_key(
                    context,
                    Opcode::Filter,
                    Operand::Register(filter),
                    miss,
                    base,
                    eq,
                )?;
                self.filter_pull_down(context, inputs, info, level, next, not_ready)?;
            }
            let op = start_op(constrained, inclusive, reverse);
            if info.loops[scan].plan.flags & WHERE_IN_SEEKSCAN != 0 && op == Opcode::SeekGE {
                let steps =
                    seek_steps.ok_or_else(|| internal("SeekScan has no index row estimate"))?;
                let range = start.is_some() || stop.is_some();
                let address = if range {
                    Operand::Address(Pc(next_pc(context)?.0 + 2))
                } else {
                    ZERO
                };
                let at = emit_full(
                    context,
                    Opcode::SeekScan,
                    [Operand::Int(steps), address, ZERO],
                    P4::None,
                    u16::from(range),
                )?;
                if !range {
                    seek_scan = Some(at);
                }
            }
            emit_key(context, op, index_cursor, miss, base, start_width)?;
            if big_null.is_some() {
                let bypass = label(context)?;
                emit(context, Opcode::Goto, ZERO, bypass, ZERO)?;
                let op = start_op(start_width > 1, true, reverse);
                emit_key(
                    context,
                    op,
                    index_cursor,
                    next,
                    base,
                    start_width - usize::from(inclusive),
                )?;
                resolve(context, bypass)?;
            }
        }

        let mut stop_width = eq;
        let mut inclusive = true;
        if let Some(stop) = stop {
            inclusive = self.code_range_term(
                context,
                info,
                level,
                stop,
                (range_base, &mut stop_affinity),
                next,
            )?;
            code_apply_affinity(context, range_base, &stop_affinity)?;
            stop_width += stop.width;
        } else if stop_at_null {
            if big_null.is_none() {
                emit(
                    context,
                    Opcode::Null,
                    ZERO,
                    Operand::Register(range_base),
                    ZERO,
                )?;
                inclusive = false;
            }
            stop_width += 1;
        }
        let top = next_pc(context)?;
        let mut second_pass = None;
        if stop_width != 0 {
            if let Some(flag) = big_null {
                let target = label(context)?;
                emit(
                    context,
                    Opcode::IfNot,
                    Operand::Register(flag),
                    target,
                    ZERO,
                )?;
                second_pass = Some(target);
            }
            emit_key(
                context,
                end_op(inclusive, reverse),
                index_cursor,
                next,
                base,
                stop_width,
            )?;
            if let Some(at) = seek_scan {
                jump_here(context, at)?;
            }
        }
        if let Some(flag) = big_null {
            let first_pass = label(context)?;
            emit(
                context,
                Opcode::If,
                Operand::Register(flag),
                first_pass,
                ZERO,
            )?;
            if let Some(second_pass) = second_pass {
                resolve(context, second_pass)?;
            }
            emit_key(
                context,
                end_op(seek_past_null, reverse),
                index_cursor,
                next,
                base,
                stop_width + usize::from(seek_past_null),
            )?;
            resolve(context, first_pass)?;
        }

        let flags = info.loops[scan].plan.flags;
        if flags & WHERE_IN_EARLYOUT != 0 {
            emit(
                context,
                Opcode::SeekHit,
                index_cursor,
                number(eq)?,
                number(eq)?,
            )?;
        }
        let omit = flags & WHERE_IDX_ONLY != 0 && !info.control.intersects(SUBSCAN);
        if !omit {
            if self.table(context, table)?.has_rowid() {
                self.code_deferred_seek(context, info, table, index, table_cursor, idx)?;
            } else if table_cursor != idx {
                let columns = self.primary_key_columns(context, table)?;
                let key = temp_range(context, columns.len())?;
                let index = self.index(context, table, index)?;
                let mut key_positions = Vec::new();
                key_positions.try_reserve_exact(columns.len())?;
                for column in &columns {
                    key_positions.push(
                        index
                            .columns
                            .iter()
                            .position(|candidate| candidate == column)
                            .ok_or_else(|| {
                                internal("secondary index omits a primary key column")
                            })?,
                    );
                }
                for (i, position) in key_positions.into_iter().enumerate() {
                    emit(
                        context,
                        Opcode::Column,
                        index_cursor,
                        number(position)?,
                        Operand::Register(reg_offset(key, i)?),
                    )?;
                }
                emit_key(
                    context,
                    Opcode::NotFound,
                    Operand::Cursor(table_cursor),
                    continue_target(info, level)?,
                    key,
                    columns.len(),
                )?;
            }
        }
        if info.levels[level].left_join.is_none() && info.levels[level].right_join.is_none() {
            if let Some(truth) = &self.index(context, table, index)?.predicate {
                where_apply_partial_index_constraints(truth, table_cursor, &mut info.clause)?;
            }
        }
        let single = flags & WHERE_ONEROW != 0
            || (big_null.is_none()
                && matches!(&info.levels[level].detail, WhereLevelDetail::In(loops) if !loops.is_empty())
                && self.where_loop_is_one_row(context, info, scan, table)?);
        info.levels[level].end = Some(end(
            if single { Opcode::Noop } else { step(reverse) },
            index_cursor,
            Operand::Address(top),
            u8::from(flags & WHERE_UNQ_WANTED != 0),
            if flags & WHERE_CONSTRAINT == 0 {
                FULLSCAN_STEP
            } else {
                0
            },
        ));
        Ok((!omit).then_some(index))
    }

    fn row_identity(
        &self,
        context: &mut Context<'_, '_, '_>,
        table: TableId,
    ) -> DbResult<RowIdentity> {
        if self.table(context, table)?.has_rowid() {
            Ok(RowIdentity::Rowid)
        } else {
            Ok(RowIdentity::Key(self.primary_key_columns(context, table)?))
        }
    }

    fn read_key(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        table: TableId,
        cursor: CursorId,
        identity: &RowIdentity,
        base: Register,
    ) -> DbResult<()> {
        let mut emitter = ExprEmitter::new(context, &mut self.0);
        match identity {
            RowIdentity::Rowid => {
                emitter.expr_code_get_column_of_table(table, cursor, i32::from(XN_ROWID), base)
            }
            RowIdentity::Key(columns) => {
                for (i, &column) in columns.iter().enumerate() {
                    let IndexedColumn::Column(column) = column else {
                        return Err(internal("invalid WITHOUT ROWID primary key column"));
                    };
                    emitter.expr_code_get_column_of_table(
                        table,
                        cursor,
                        i32::from(column),
                        reg_offset(base, i)?,
                    )?;
                }
                Ok(())
            }
        }
    }

    fn code_multi_or(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        level: usize,
        source: &SrcItem,
        table_cursor: CursorId,
    ) -> DbResult<()> {
        let scan = selected(info, level)?;
        let id = term_id(&info.loops[scan], 0)?;
        let term = term_at(info, scan, 0)?;
        let WhereTermDetail::Or(or) = &term.detail else {
            return Err(internal("multi-index OR plan has no OR terms"));
        };
        let table = table_id(source)?;
        let identity = self.row_identity(context, table)?;
        let index_cursor = cursor(context)?;
        let ret = registers(context, 1)?;
        let body = label(context)?;
        let short_source;
        let sources = if info.levels.len() > 1 || source.from_exists {
            let mut list = Vec::new();
            list.try_reserve_exact(info.levels.len() - level)?;
            let mut first = self.0.duplicate_source(source)?;
            first.from_exists = false;
            list.push(first);
            for inner in &info.levels[level + 1..] {
                list.push(
                    self.0
                        .duplicate_source(source_for(inputs.source, inner.from)?)?,
                );
            }
            short_source = SrcList(list);
            &short_source
        } else {
            inputs.source
        };

        let mut rowset = ZERO;
        let mut record = Register(0);
        let duplicates = !info.control.contains(WhereFlags::DUPLICATES_OK);
        if duplicates {
            rowset = match &identity {
                RowIdentity::Rowid => {
                    let rowset = Operand::Register(registers(context, 1)?);
                    emit(context, Opcode::Null, ZERO, rowset, ZERO)?;
                    rowset
                }
                RowIdentity::Key(columns) => {
                    let rowset = Operand::Cursor(cursor(context)?);
                    let key = self.0.primary_key_info(context, table)?;
                    emit_full(
                        context,
                        Opcode::OpenEphemeral,
                        [rowset, number(columns.len())?, ZERO],
                        P4::KeyInfo(key),
                        0,
                    )?;
                    rowset
                }
            };
            record = registers(context, 1)?;
        }
        let initialize = emit(context, Opcode::Integer, ZERO, Operand::Register(ret), ZERO)?;
        let mut terms = Vec::new();
        for (i, term) in info.clause.terms.iter().enumerate() {
            if i != id
                && term.flags & (TERM_VIRTUAL | TERM_CODED | TERM_SLICE) == 0
                && term.operator & WO_ALL != 0
                && !term.expr.flags.contains(ExprFlags::SUBQUERY)
                && where_expr_is_ready(info, &info.levels[level], source, &term.expr)
            {
                terms.try_reserve(1)?;
                terms.push(Rc::clone(&term.expr));
            }
        }
        let mut covering = None;
        let mut untested = false;
        let mut deferred = false;
        with_explain(context, copy_slice(b"MULTI-INDEX OR")?, |context| {
            for (i, arm) in or.clause.terms.iter().enumerate() {
                if arm.left_cursor != Some(table_cursor) && arm.operator & WO_AND == 0 {
                    continue;
                }
                let mut extra = None;
                for term in &terms {
                    extra = Some(checked_and(
                        context,
                        extra,
                        self.0.duplicate_expr(term)?,
                        true,
                    )?);
                }
                let arm = self.0.duplicate_expr(&arm.expr)?;
                let predicate = match extra {
                    Some(extra) => checked_and(context, Some(arm), extra, false)?,
                    None => arm,
                };
                with_explain(
                    context,
                    format!("INDEX {}", i + 1).into_bytes(),
                    |context| {
                        let sub = self.0.where_begin(
                            context,
                            sources,
                            Some(&predicate),
                            WhereFlags::OR_SUBCLAUSE,
                            Some(index_cursor),
                        )?;
                        self.explain_one_scan(
                            context,
                            sources,
                            &sub,
                            0,
                            WhereFlags::ORDER_BY_NORMAL,
                        )?;
                        let mut duplicate = None;
                        if duplicates {
                            let set = if i + 1 == or.clause.terms.len() {
                                -1
                            } else {
                                int(i)?
                            };
                            match &identity {
                                RowIdentity::Rowid => {
                                    self.read_key(context, table, table_cursor, &identity, record)?;
                                    duplicate = Some(emit_full(
                                        context,
                                        Opcode::RowSetTest,
                                        [rowset, ZERO, Operand::Register(record)],
                                        P4::Int32(set),
                                        0,
                                    )?);
                                }
                                RowIdentity::Key(columns) => {
                                    let width = columns.len();
                                    let base = temp_range(context, width)?;
                                    self.read_key(context, table, table_cursor, &identity, base)?;
                                    if set != 0 {
                                        duplicate = Some(emit_key(
                                            context,
                                            Opcode::Found,
                                            rowset,
                                            ZERO,
                                            base,
                                            width,
                                        )?);
                                    }
                                    if set >= 0 {
                                        emit(
                                            context,
                                            Opcode::MakeRecord,
                                            Operand::Register(base),
                                            number(width)?,
                                            Operand::Register(record),
                                        )?;
                                        emit_full(
                                            context,
                                            Opcode::IdxInsert,
                                            [
                                                rowset,
                                                Operand::Register(record),
                                                Operand::Register(base),
                                            ],
                                            P4::Int32(int(width)?),
                                            if set == 0 {
                                                0
                                            } else {
                                                u16::from(OPFLAG_USESEEKRESULT)
                                            },
                                        )?;
                                    }
                                    context.with_parse(|parse| {
                                        release_temp_range(parse, base, int(width)? as u32);
                                        Ok(())
                                    })?;
                                }
                            }
                        }
                        emit(context, Opcode::Gosub, Operand::Register(ret), body, ZERO)?;
                        if let Some(duplicate) = duplicate {
                            jump_here(context, duplicate)?;
                        }
                        untested |= sub.untested_terms;
                        deferred |= sub.deferred_seek;
                        let sub_scan = selected(&sub, 0)?;
                        let plan = &sub.loops[sub_scan].plan;
                        let candidate = if plan.flags & WHERE_INDEXED != 0 {
                            let index = index_id(plan)?;
                            if (i == 0 || covering == Some(index))
                                && (matches!(identity, RowIdentity::Rowid)
                                    || !self.index(context, table, index)?.is_primary_key())
                            {
                                if sub.levels[0].index_cursor != Some(index_cursor) {
                                    return Err(internal(
                                        "OR branch opened an unexpected covering cursor",
                                    ));
                                }
                                Some(index)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        covering = candidate;
                        self.0.where_end(context, sources, sub)
                    },
                )?;
            }
            Ok(())
        })?;
        info.deferred_seek |= deferred;
        if let Some(covering) = covering {
            info.levels[level].detail = WhereLevelDetail::CoveringIndex(covering);
            info.levels[level].index_cursor = Some(index_cursor);
        }
        let end_or = next_pc(context)?;
        context.with_vdbe(|draft| draft.code().change_p1(initialize, Operand::Address(end_or)))?;
        emit(
            context,
            Opcode::Goto,
            ZERO,
            break_target(info, level)?,
            ZERO,
        )?;
        resolve(context, body)?;
        info.levels[level].end = Some(end(
            Opcode::Return,
            Operand::Register(ret),
            Operand::Address(next_pc(context)?),
            0,
            0,
        ));
        if !untested {
            disable_term(&mut info.clause, &info.levels[level], id)?;
        }
        Ok(())
    }

    fn code_residual_terms(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        info: &mut WhereInfo,
        level: usize,
        source: &SrcItem,
        table_cursor: CursorId,
        index: Option<IndexId>,
    ) -> DbResult<()> {
        let dest = continue_target(info, level)?;
        let mut pass = if index.is_some() { 1 } else { 2 };
        while pass != 0 {
            let mut next_pass = 0;
            for i in 0..info.clause.terms.len() {
                let term = &info.clause.terms[i];
                if term.flags & (TERM_VIRTUAL | TERM_CODED) != 0 {
                    continue;
                }
                let current = &info.levels[level];
                if term.prereq_all & current.not_ready != 0 {
                    info.untested_terms = true;
                    continue;
                }
                if !where_expr_is_ready(info, current, source, &term.expr) {
                    continue;
                }
                if let Some(index) = index.filter(|_| pass == 1) {
                    let index = self.index(context, table_id(source)?, index)?;
                    if !expr_covered_by_index(Some(&term.expr), table_cursor, index) {
                        next_pass = 2;
                        continue;
                    }
                }
                if pass < 3 && term.flags & TERM_VARSELECT != 0 {
                    if next_pass == 0 {
                        next_pass = 3;
                    }
                    continue;
                }
                let repeat = current.like_repeat_counter;
                let skip = if term.flags & TERM_LIKECOND != 0 && repeat != 0 {
                    Some(emit(
                        context,
                        if repeat & 1 == 0 {
                            Opcode::If
                        } else {
                            Opcode::IfNot
                        },
                        Operand::Register(Register(repeat >> 1)),
                        ZERO,
                        ZERO,
                    )?)
                } else {
                    None
                };
                ExprEmitter::new(context, &mut self.0).expr_if_false(&term.expr, dest, true)?;
                if let Some(skip) = skip {
                    jump_here(context, skip)?;
                }
                info.clause.terms[i].flags |= TERM_CODED;
            }
            pass = next_pass;
        }
        if !source.join.intersects(OUTER) {
            for i in 0..info.clause.base_terms {
                let term = &info.clause.terms[i];
                if term.flags & (TERM_VIRTUAL | TERM_CODED) != 0
                    || term.operator & (WO_EQ | WO_IS) == 0
                    || term.operator & WO_EQUIV == 0
                    || term.left_cursor != Some(table_cursor)
                {
                    continue;
                }
                let lhs = term
                    .expr
                    .left
                    .as_deref()
                    .ok_or_else(|| internal("transitive term has no LHS"))?;
                // Include the current cursor in notReady when looking for an
                // equivalent RHS: it must be executable without this table.
                let not_ready = info.levels[level].not_ready | info.masks.bit_for(table_cursor);
                let column = term
                    .left_column()
                    .ok_or_else(|| internal("transitive term has no column"))?;
                let Some(alt) = self.0.where_find_term(
                    context,
                    (&info.clause, &[]),
                    (table_cursor, column),
                    not_ready,
                    u32::from(WO_EQ | WO_IN | WO_IS),
                    None,
                )?
                else {
                    continue;
                };
                if alt.flags & TERM_CODED != 0
                    || alt.expr.flags.contains(ExprFlags::COLLATE)
                    || (alt.operator & WO_IN != 0
                        && select_width(&alt.expr).is_some_and(|width| width > 1))
                {
                    continue;
                }
                let alt_id = info
                    .clause
                    .terms
                    .iter()
                    .position(|term| std::ptr::eq(term, alt))
                    .ok_or_else(|| {
                        internal("transitive constraint does not belong to this clause")
                    })?;
                let mut expr = self.0.duplicate_expr(&alt.expr)?;
                expr.left = Some(Box::new(self.0.duplicate_expr(lhs)?));
                ExprEmitter::new(context, &mut self.0).expr_if_false(&expr, dest, true)?;
                info.clause.terms[alt_id].flags |= TERM_CODED;
            }
        }
        Ok(())
    }

    fn emit_match_insert(
        context: &mut Context<'_, '_, '_>,
        join: &RightMatch,
        base: Register,
        width: usize,
        record: Register,
    ) -> DbResult<()> {
        emit(
            context,
            Opcode::MakeRecord,
            Operand::Register(base),
            number(width)?,
            Operand::Register(record),
        )?;
        emit_key(
            context,
            Opcode::IdxInsert,
            Operand::Cursor(join.cursor),
            Operand::Register(record),
            base,
            width,
        )?;
        if join.bloom.0 != 0 {
            emit_full(
                context,
                Opcode::FilterAdd,
                [Operand::Register(join.bloom), ZERO, Operand::Register(base)],
                P4::Int32(int(width)?),
                u16::from(OPFLAG_USESEEKRESULT),
            )?;
        }
        Ok(())
    }

    fn code_outer_join(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        info: &mut WhereInfo,
        level: usize,
        source: &SrcItem,
        table_cursor: CursorId,
    ) -> DbResult<()> {
        if let Some(join) = info.levels[level].right_join.as_deref() {
            let join = RightMatch::from(join);
            let table = table_id(source)?;
            let identity = self.row_identity(context, table)?;
            let width = identity.width();
            let record = temp_range(context, width + 1)?;
            let key = reg_offset(record, 1)?;
            self.read_key(context, table, table_cursor, &identity, key)?;
            let existing = emit_key(
                context,
                Opcode::Found,
                Operand::Cursor(join.cursor),
                ZERO,
                key,
                width,
            )?;
            Self::emit_match_insert(context, &join, key, width, record)?;
            jump_here(context, existing)?;
            context.with_parse(|parse| {
                release_temp_range(parse, record, int(width + 1)? as u32);
                Ok(())
            })?;
        }
        if let Some(left) = info.levels[level].left_join {
            info.levels[level].first = Some(next_pc(context)?);
            emit(
                context,
                Opcode::Integer,
                Operand::Int(1),
                Operand::Register(left),
                ZERO,
            )?;
        }
        if let Some(join) = info.levels[level].right_join.as_deref_mut() {
            emit(
                context,
                Opcode::BeginSubrtn,
                ZERO,
                Operand::Register(join.return_register),
                ZERO,
            )?;
            join.subroutine = next_pc(context)?;
            context.with_parse(|parse| {
                parse.within_right_join_subroutine = parse
                    .within_right_join_subroutine
                    .checked_add(1)
                    .ok_or_else(|| DbError::new(ResultCode::ERROR, "too many RIGHT JOINs"))?;
                Ok(())
            })?;
        } else if info.levels[level].left_join.is_none() {
            return Ok(());
        }
        if !source.join.contains(JoinType::LEFT_OF_RIGHT_JOIN) {
            let dest = continue_target(info, level)?;
            let not_ready = info.levels[level].not_ready;
            for term in &mut info.clause.terms[..info.clause.base_terms] {
                if term.flags & (TERM_VIRTUAL | TERM_CODED) == 0 && term.prereq_all & not_ready == 0
                {
                    ExprEmitter::new(context, &mut self.0).expr_if_false(&term.expr, dest, true)?;
                    term.flags |= TERM_CODED;
                }
            }
        }
        Ok(())
    }

    fn explain_one_scan(
        &self,
        context: &mut Context<'_, '_, '_>,
        source: &SrcList,
        info: &WhereInfo,
        level: usize,
        control: WhereFlags,
    ) -> DbResult<Option<Pc>> {
        if context.explain_mode() != 2 || control.contains(WhereFlags::OR_SUBCLAUSE) {
            return Ok(None);
        }
        let scan = selected(info, level)?;
        let plan = &info.loops[scan].plan;
        if plan.flags & WHERE_MULTI_OR != 0 {
            return Ok(None);
        }
        let source = source_for(source, info.levels[level].from)?;
        let detail = self.explain_detail(context, source, plan, control)?;
        context.with_vdbe(|draft| {
            let at = draft.explain(false, false, detail.into())?;
            if let Some(at) = at {
                draft
                    .code()
                    .change_p3(at, Operand::Int(i32::from(plan.run_cost)))?;
            }
            Ok(at)
        })
    }
}

impl<S: WhereCodeServices> WhereCode for WhereLowerer<S> {
    fn where_explain_one_scan(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        source: &SrcList,
        info: &WhereInfo,
        level: usize,
    ) -> DbResult<Option<Pc>> {
        self.explain_one_scan(context, source, info, level, info.control)
    }

    fn where_explain_bloom_filter(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        source: &SrcList,
        info: &WhereInfo,
        level: usize,
    ) -> DbResult<Option<Pc>> {
        // Unlike scan EXPLAIN, the source emits this instruction even in a
        // normal program when it has chosen to construct a Bloom filter.
        let scan = selected(info, level)?;
        let plan = &info.loops[scan].plan;
        let source = source_for(source, info.levels[level].from)?;
        let table = table_id(source)?;
        let mut text = copy_slice(b"BLOOM FILTER ON ")?;
        append_source_name(&mut text, source, ExplainSourceName::AliasFirst)?;
        append(&mut text, b" (")?;
        if plan.flags & WHERE_IPK != 0 {
            let table = self.table(context, table)?;
            let name = match table.integer_primary_key_column {
                Some(column) => {
                    explain_index_column_name(&table.columns, IndexedColumn::Column(column))?
                }
                None => b"rowid",
            };
            append(&mut text, name)?;
            append(&mut text, b"=?")?;
        } else {
            let index = self.index(context, table, index_id(plan)?)?;
            let columns = copy_slice(
                index
                    .columns
                    .get(usize::from(plan.skipped)..usize::from(btree(plan)?.equalities))
                    .ok_or_else(|| internal("invalid Bloom filter index prefix"))?,
            )?;
            let table = self.table(context, table)?;
            for (i, &column) in columns.iter().enumerate() {
                explain_append_term(&mut text, &table.columns, &[column], i != 0, b'=')?;
            }
        }
        append(&mut text, b")")?;
        let parent = context.explain_parent().unwrap_or(Pc(0));
        let at = next_pc(context)?;
        emit_full(
            context,
            Opcode::Explain,
            [Operand::Address(at), Operand::Address(parent), ZERO],
            P4::Bytes(text.into()),
            0,
        )
        .map(Some)
    }

    fn where_add_explain_text(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        addr: Pc,
        source: &SrcList,
        info: &WhereInfo,
        level: usize,
    ) -> DbResult<()> {
        if context.explain_mode() != 2 {
            return Ok(());
        }
        let scan = selected(info, level)?;
        let source = source_for(source, info.levels[level].from)?;
        let detail = self.explain_detail(context, source, &info.loops[scan].plan, info.control)?;
        context.with_vdbe(|draft| {
            let op = draft.code().instruction_mut(addr)?;
            if op.opcode != Opcode::Explain {
                return Err(internal("cannot replace EXPLAIN text on another opcode"));
            }
            op.p4 = P4::Bytes(detail.into());
            Ok(())
        })
    }

    fn where_code_one_loop_start(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        level: usize,
        not_ready: Bitmask,
    ) -> DbResult<Bitmask> {
        let scan = selected(info, level)?;
        let source = source_for(inputs.source, info.levels[level].from)?;
        let cursor = source
            .cursor
            .ok_or_else(|| internal("WHERE source has no cursor"))?;
        let ready = not_ready & !info.masks.bit_for(cursor);
        let reverse = info
            .reverse_mask
            .checked_shr(
                u32::try_from(level).map_err(|_| internal("WHERE level exceeds planner mask"))?,
            )
            .ok_or_else(|| internal("WHERE level exceeds planner mask"))?
            & 1
            != 0;
        let brk = break_target(info, level)?;
        info.levels[level].not_ready = ready;
        info.levels[level].next_in = Some(brk);
        info.levels[level].continue_target = Some(label(context)?);
        let miss = self.find_no_match_continuation(context, inputs, info, level)?;
        if info.levels[level].from > 0 && source.join.contains(JoinType::LEFT) {
            let flag = registers(context, 1)?;
            info.levels[level].left_join = Some(flag);
            emit(
                context,
                Opcode::Integer,
                ZERO,
                Operand::Register(flag),
                ZERO,
            )?;
            if source.via_coroutine {
                emit(
                    context,
                    Opcode::NullRow,
                    Operand::Cursor(cursor),
                    Operand::Int(1),
                    ZERO,
                )?;
            }
        }

        let flags = info.loops[scan].plan.flags;
        let mut index = None;
        let scan_cursor = ScanCursor {
            level,
            source,
            table_cursor: cursor,
            reverse,
        };
        if source.via_coroutine {
            let SourceBinding::Subquery(subquery) = &source.binding else {
                return Err(internal("coroutine source is not a subquery"));
            };
            let ret = subquery
                .return_register
                .ok_or_else(|| internal("coroutine return register missing"))?;
            let entry = subquery
                .materialize_entry
                .ok_or_else(|| internal("coroutine entry missing"))?;
            emit(
                context,
                Opcode::InitCoroutine,
                Operand::Register(ret),
                ZERO,
                Operand::Address(entry),
            )?;
            let top = emit(context, Opcode::Yield, Operand::Register(ret), brk, ZERO)?;
            info.levels[level].end = Some(end(Opcode::Goto, ZERO, Operand::Address(top), 0, 0));
        } else if flags & WHERE_VIRTUALTABLE != 0 {
            self.code_virtual(context, inputs, info, scan_cursor)?;
        } else if flags & WHERE_IPK != 0 && flags & (WHERE_COLUMN_IN | WHERE_COLUMN_EQ) != 0 {
            self.code_rowid_lookup(context, inputs, info, scan_cursor, miss, not_ready)?;
        } else if flags & WHERE_IPK != 0 && flags & WHERE_COLUMN_RANGE != 0 {
            self.code_rowid_range(context, info, level, cursor, reverse)?;
        } else if flags & WHERE_INDEXED != 0 {
            index = self.code_index(context, inputs, info, scan_cursor, miss, not_ready)?;
        } else if flags & WHERE_MULTI_OR != 0 {
            self.code_multi_or(context, inputs, info, level, source, cursor)?;
        } else if source.recursive {
            info.levels[level].end = Some(end(Opcode::Noop, ZERO, ZERO, 0, 0));
        } else {
            code_cursor_hint();
            emit(
                context,
                start_op(false, true, reverse),
                Operand::Cursor(cursor),
                halt_target(info, level)?,
                ZERO,
            )?;
            info.levels[level].end = Some(end(
                step(reverse),
                Operand::Cursor(cursor),
                Operand::Address(next_pc(context)?),
                0,
                FULLSCAN_STEP,
            ));
        }
        self.code_residual_terms(context, info, level, source, cursor, index)?;
        self.code_outer_join(context, info, level, source, cursor)?;
        Ok(ready)
    }

    fn where_right_join_loop(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        level: usize,
    ) -> DbResult<()> {
        let depth = context.with_parse(|parse| Ok(parse.within_right_join_subroutine))?;
        if depth >= 100 {
            return Err(DbError::new(ResultCode::ERROR, "too many RIGHT JOINs"));
        }
        let scan = selected(info, level)?;
        let current = &info.levels[level];
        let source = source_for(inputs.source, current.from)?;
        let table = table_id(source)?;
        let table_cursor = current
            .table_cursor
            .ok_or_else(|| internal("RIGHT JOIN table cursor missing"))?;
        let join = RightMatch::from(
            current
                .right_join
                .as_deref()
                .ok_or_else(|| internal("RIGHT JOIN state missing"))?,
        );
        let mut explain = copy_slice(b"RIGHT-JOIN ")?;
        append(&mut explain, &self.table(context, table)?.name)?;
        with_explain(context, explain, |context| {
            let mut mask = 0;
            for i in 0..level {
                let left = &info.levels[i];
                mask |= info.loops[selected(info, i)?].plan.mask_self;
                let item = source_for(inputs.source, left.from)?;
                if item.via_coroutine {
                    let SourceBinding::Subquery(subquery) = &item.binding else {
                        return Err(internal("RIGHT JOIN coroutine source is not a subquery"));
                    };
                    let base = subquery
                        .result_register
                        .ok_or_else(|| internal("coroutine result register missing"))?;
                    let width = subquery
                        .select
                        .result
                        .0
                        .len()
                        .checked_sub(1)
                        .ok_or_else(|| internal("empty coroutine result"))?;
                    emit(
                        context,
                        Opcode::Null,
                        ZERO,
                        Operand::Register(base),
                        Operand::Register(reg_offset(base, width)?),
                    )?;
                }
                let table = left
                    .table_cursor
                    .ok_or_else(|| internal("RIGHT JOIN left table cursor missing"))?;
                emit(context, Opcode::NullRow, Operand::Cursor(table), ZERO, ZERO)?;
                if let Some(index) = left.index_cursor {
                    emit(context, Opcode::NullRow, Operand::Cursor(index), ZERO, ZERO)?;
                }
            }
            let mut predicate = None;
            if !source.join.contains(JoinType::LEFT_OF_RIGHT_JOIN) {
                mask |= info.loops[scan].plan.mask_self;
                for term in &info.clause.terms {
                    if term.flags & (TERM_VIRTUAL | TERM_SLICE) != 0 && term.operator != WO_ROWVAL {
                        break;
                    }
                    if term.prereq_all & !mask == 0 && !term.expr.flags.intersects(JOIN_ON) {
                        predicate = Some(checked_and(
                            context,
                            predicate,
                            self.0.duplicate_expr(&term.expr)?,
                            true,
                        )?);
                    }
                }
            }
            if let Some(index) = current.index_cursor {
                emit(context, Opcode::NullRow, Operand::Cursor(index), ZERO, ZERO)?;
            }
            let mut from = self.0.duplicate_source(source)?;
            from.join = JoinType::default();
            let mut list = Vec::new();
            list.try_reserve_exact(1)?;
            list.push(from);
            let from = SrcList(list);
            context.with_parse(|parse| {
                parse.within_right_join_subroutine += 1;
                Ok(())
            })?;
            let result = (|| {
                let sub = self.0.where_begin(
                    context,
                    &from,
                    predicate.as_ref(),
                    WhereFlags::RIGHT_JOIN,
                    None,
                )?;
                let identity = self.row_identity(context, table)?;
                let width = identity.width();
                let key = registers(context, width)?;
                self.read_key(context, table, table_cursor, &identity, key)?;
                let dest = if join.bloom.0 != 0 {
                    let dest = label(context)?;
                    emit_key(
                        context,
                        Opcode::Filter,
                        Operand::Register(join.bloom),
                        dest,
                        key,
                        width,
                    )?;
                    Some(dest)
                } else {
                    None
                };
                emit_key(
                    context,
                    Opcode::Found,
                    Operand::Cursor(join.cursor),
                    sub.continue_target,
                    key,
                    width,
                )?;
                if let Some(dest) = dest {
                    resolve(context, dest)?;
                }
                let record = context.with_parse(get_temp_reg)?;
                Self::emit_match_insert(context, &join, key, width, record)?;
                context.with_parse(|parse| {
                    release_temp_reg(parse, record);
                    Ok(())
                })?;
                emit(
                    context,
                    Opcode::Gosub,
                    Operand::Register(join.ret),
                    Operand::Address(join.body),
                    ZERO,
                )?;
                self.0.where_end(context, &from, sub)
            })();
            context.with_parse(|parse| {
                parse.within_right_join_subroutine = depth;
                Ok(())
            })?;
            result
        })
    }
}
impl<S: WhereCodeServices> WhereLowerer<S> {
    fn code_all_equality_terms(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        info: &mut WhereInfo,
        level: usize,
        source: &SrcItem,
        reverse: bool,
        extra: usize,
    ) -> DbResult<(Register, Vec<Affinity>)> {
        let scan = selected(info, level)?;
        let plan = &info.loops[scan].plan;
        let (eq, skipped) = (
            usize::from(btree(plan)?.equalities),
            usize::from(plan.skipped),
        );
        let table = table_id(source)?;
        let index = self.index(context, table, index_id(plan)?)?;
        let mut affinities = copy_slice(&index.affinities)?;
        for affinity in &mut affinities {
            *affinity = match *affinity {
                Affinity::None => Affinity::Blob,
                affinity if affinity.is_numeric() => Affinity::Numeric,
                affinity => affinity,
            };
        }
        let count = eq + extra;
        if affinities.len() < count {
            // A synthetic NULL bound can occupy the register following the last index column.
            if affinities.len() < eq || affinities.len() < index.columns.len().min(count) {
                return Err(internal("incomplete WHERE index affinities"));
            }
            affinities.try_reserve_exact(count - affinities.len())?;
            affinities.resize(count, Affinity::Blob);
        }
        if skipped > eq {
            return Err(internal("skip-scan prefix exceeds equality key"));
        }
        let base = registers(context, count)?;
        if skipped != 0 {
            let idx = Operand::Cursor(
                info.levels[level]
                    .index_cursor
                    .ok_or_else(|| internal("skip-scan has no index cursor"))?,
            );
            emit(
                context,
                Opcode::Null,
                ZERO,
                Operand::Register(base),
                Operand::Register(reg_offset(base, skipped - 1)?),
            )?;
            emit(
                context,
                if reverse {
                    Opcode::Last
                } else {
                    Opcode::Rewind
                },
                idx,
                ZERO,
                ZERO,
            )?;
            let skip = emit(context, Opcode::Goto, ZERO, ZERO, ZERO)?;
            let seek = emit_key(
                context,
                if reverse {
                    Opcode::SeekLT
                } else {
                    Opcode::SeekGT
                },
                idx,
                ZERO,
                base,
                skipped,
            )?;
            info.levels[level].skip = Some(Operand::Address(seek));
            jump_here(context, skip)?;
            for i in 0..skipped {
                emit(
                    context,
                    Opcode::Column,
                    idx,
                    number(i)?,
                    Operand::Register(reg_offset(base, i)?),
                )?;
            }
        }
        for (i, affinity) in affinities[..eq].iter_mut().enumerate().skip(skipped) {
            let target = reg_offset(base, i)?;
            let actual =
                self.code_equality_term(context, info, level, source, (i, target), reverse)?;
            if actual != target {
                emit(
                    context,
                    Opcode::Copy,
                    Operand::Register(actual),
                    Operand::Register(target),
                    ZERO,
                )?;
            }
            let term = term_at(info, scan, i)?;
            if term.operator & WO_IN != 0 {
                if select_width(&term.expr).is_some() {
                    *affinity = Affinity::Blob;
                }
            } else if term.operator & WO_ISNULL == 0 {
                let right = rhs(&term.expr)?;
                if term.flags & TERM_IS == 0 && self.0.expr_can_be_null(context, right)? {
                    let dest = info.levels[level]
                        .break_target
                        .ok_or_else(|| internal("WHERE break target missing"))?;
                    emit(
                        context,
                        Opcode::IsNull,
                        Operand::Register(target),
                        dest,
                        ZERO,
                    )?;
                }
                let other = self.0.expr_affinity(context, right)?;
                if compare_affinity(other, *affinity) == Affinity::Blob
                    || needs_no_affinity_change(right, *affinity)?
                {
                    *affinity = Affinity::Blob;
                }
            }
        }
        Ok((base, affinities))
    }

    fn code_deferred_seek(
        &self,
        context: &mut Context<'_, '_, '_>,
        info: &mut WhereInfo,
        table: TableId,
        index: IndexId,
        table_cursor: CursorId,
        index_cursor: CursorId,
    ) -> DbResult<()> {
        let read_only = context.with_parse(|parse| Ok(parse.write_mask.is_empty()))?;
        let p4 = if info.control.intersects(SUBSCAN) && read_only {
            let columns = copy_slice(&self.index(context, table, index)?.columns)?;
            let Some((IndexedColumn::Rowid, keys)) = columns.split_last() else {
                return Err(internal("deferred seek index has no trailing rowid"));
            };
            let table = self.table(context, table)?;
            let map = deferred_seek_map(&table.columns, table.non_virtual_columns, keys)?;
            P4::IntArray(Arc::from(map))
        } else {
            P4::None
        };
        emit_full(
            context,
            Opcode::DeferredSeek,
            [
                Operand::Cursor(index_cursor),
                ZERO,
                Operand::Cursor(table_cursor),
            ],
            p4,
            0,
        )?;
        info.deferred_seek = true;
        Ok(())
    }

    fn filter_pull_down(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        level: usize,
        dest: Operand,
        not_ready: Bitmask,
    ) -> DbResult<()> {
        for inner in level + 1..info.levels.len() {
            let Some(filter) = info.levels[inner].filter else {
                continue;
            };
            let scan = selected(info, inner)?;
            let plan = &info.loops[scan].plan;
            if plan.skipped != 0 || plan.prereq & not_ready != 0 {
                continue;
            }
            let ipk = plan.flags & WHERE_IPK != 0;
            let width = if ipk {
                1
            } else {
                if plan.flags & (WHERE_INDEXED | WHERE_COLUMN_IN) != WHERE_INDEXED {
                    return Err(internal("invalid inner Bloom filter plan"));
                }
                usize::from(btree(plan)?.equalities)
            };
            let source = source_for(inputs.source, info.levels[inner].from)?;
            let old_break = info.levels[inner].break_target.replace(dest);
            let result = (|| {
                let key = if ipk {
                    let temp = context.with_parse(get_temp_reg)?;
                    let key =
                        self.code_equality_term(context, info, inner, source, (0, temp), false)?;
                    emit(
                        context,
                        Opcode::MustBeInt,
                        Operand::Register(key),
                        dest,
                        ZERO,
                    )?;
                    key
                } else {
                    let (base, affinities) =
                        self.code_all_equality_terms(context, info, inner, source, false, 0)?;
                    code_apply_affinity(context, base, &affinities[..width])?;
                    base
                };
                emit_key(
                    context,
                    Opcode::Filter,
                    Operand::Register(filter),
                    dest,
                    key,
                    width,
                )
            })();
            info.levels[inner].break_target = old_break;
            result?;
            info.levels[inner].filter = None;
        }
        Ok(())
    }

    fn where_loop_is_one_row(
        &self,
        context: &mut Context<'_, '_, '_>,
        info: &WhereInfo,
        scan: WhereLoopId,
        table: TableId,
    ) -> DbResult<bool> {
        let plan = &info.loops[scan].plan;
        let index = self.index(context, table, index_id(plan)?)?;
        let eq = btree(plan)?.equalities;
        if !index.is_unique() || plan.skipped != 0 || eq != index.key_columns {
            return Ok(false);
        }
        for i in 0..usize::from(eq) {
            if term_at(info, scan, i)?.operator & (WO_IS | WO_ISNULL) != 0 {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn find_no_match_continuation(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        inputs: &WhereInputs<'_>,
        info: &mut WhereInfo,
        level: usize,
    ) -> DbResult<Option<Operand>> {
        if level < 2
            || info.one_pass != OnePass::Off
            || Optimization::JoinMiss.disabled(context.connection().disabled_optimizations)
        {
            return Ok(None);
        }
        let scan = selected(info, level)?;
        let flags = info.loops[scan].plan.flags;
        if flags & WHERE_CONSTRAINT != WHERE_COLUMN_EQ
            || flags & (WHERE_SKIPSCAN | WHERE_BIGNULL_SORT | WHERE_VIRTUALTABLE | WHERE_MULTI_OR)
                != 0
        {
            return Ok(None);
        }
        let mut key = 0;
        for i in 0..info.loops[scan].terms.len() {
            let term = term_at(info, scan, i)?;
            if contains_subquery(&term.expr) {
                return Ok(None);
            }
            key |= term.prereq_right;
        }
        let mut parent = level - 1;
        while parent > 0 && info.loops[selected(info, parent)?].plan.mask_self & key == 0 {
            parent -= 1;
        }
        for scan_level in &info.levels[parent..=level] {
            if source_for(inputs.source, scan_level.from)?
                .join
                .contains(JoinType::OUTER)
            {
                return Ok(None);
            }
        }
        let write_mask = context.with_parse(|parse| Ok(parse.write_mask))?;
        if info.loops[selected(info, parent)?].plan.flags & WHERE_AUTO_INDEX != 0
            && key.count_ones() <= 1
            && !S::where_might_rerun_after_write(inputs.select, write_mask)
        {
            let parent_cursor = info.levels[parent]
                .table_cursor
                .ok_or_else(|| internal("WHERE parent has no cursor"))?;
            let mut constant = true;
            for i in 0..info.loops[scan].terms.len() {
                if !self
                    .0
                    .expr_is_table_constant(rhs(&term_at(info, scan, i)?.expr)?, parent_cursor)?
                {
                    constant = false;
                    break;
                }
            }
            if constant {
                if info.levels[parent].delete_continue.is_none() {
                    info.levels[parent].delete_continue = Some(label(context)?);
                }
                return Ok(info.levels[parent].delete_continue);
            }
        }
        Ok(info.levels[parent].continue_target)
    }
}
