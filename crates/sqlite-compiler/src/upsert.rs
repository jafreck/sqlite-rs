//! ON CONFLICT target binding and entry into the UPDATE arm of an INSERT.

use std::{num::NonZeroU32, sync::Arc};

use core::sqliteint::{
    Affinity, ColumnFlags, ConflictAction, CursorId, DbError, DbId, DbResult, Expr, ExprList,
    ExprOp, ExprOrigin, Index, IndexId, IndexedColumn, KeyCollation, NameContext, Register,
    ResolverScopes, ResultCode, SortFlags, SrcList, TableId, Upsert, XN_ROWID,
};
use syntax::parse::TK_COLLATE;
use vm::{Instruction, Opcode, Operand, P4};
use Operand::{Cursor, Int, Register as Reg};

use crate::expr::ast_affinity::{expr, AstCopy};
use crate::expr::matching_aggregates::{
    expr_compare, expr_compare_with_rhs_left, get_temp_reg, release_temp_reg, ExprComparison,
};
use crate::resolve::{Resolver, ResolverServices};
use crate::spine::CompileContext;
use crate::trigger::TriggerTable;

pub(crate) fn upsert_new(
    target: Option<ExprList>,
    target_where: Option<Expr>,
    set: Option<ExprList>,
    predicate: Option<Expr>,
) -> Upsert {
    Upsert {
        target,
        target_where,
        set,
        predicate,
        duplicate: false,
        index: None,
        source: None,
        data_register: None,
        data_cursor: None,
        index_cursor: None,
    }
}

pub(crate) fn upsert_dup(clauses: &[Upsert], copy: &mut AstCopy<'_>) -> DbResult<Vec<Upsert>> {
    let mut result = Vec::new();
    result.try_reserve_exact(clauses.len())?;
    for clause in clauses {
        result.push(upsert_new(
            clause
                .target
                .as_ref()
                .map(|list| copy.expr_list_dup(list, false))
                .transpose()?,
            clause
                .target_where
                .as_ref()
                .map(|expr| copy.expr_dup(expr, false))
                .transpose()?,
            clause
                .set
                .as_ref()
                .map(|list| copy.expr_list_dup(list, false))
                .transpose()?,
            clause
                .predicate
                .as_ref()
                .map(|expr| copy.expr_dup(expr, false))
                .transpose()?,
        ));
    }
    Ok(result)
}

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn upsert_idx_col_expr(index: &Index, term: usize, cursor: CursorId) -> DbResult<IndexTerm<'_>> {
    let collation = match index
        .collations
        .get(term)
        .ok_or_else(|| internal("missing index collation"))?
    {
        KeyCollation::IntrinsicBinary => b"BINARY".as_slice(),
        KeyCollation::Named(name) => name,
    };
    match index
        .columns
        .get(term)
        .ok_or_else(|| internal("missing index key column"))?
    {
        IndexedColumn::Expression => {
            let term = &index
                .expressions
                .0
                .get(term)
                .ok_or_else(|| internal("missing indexed expression"))?
                .expr;
            if term.op == ExprOp::Token(TK_COLLATE) {
                Ok(IndexTerm::Borrowed(term))
            } else {
                Ok(IndexTerm::SyntheticCollation {
                    wrapper: expr(ExprOp::Token(TK_COLLATE), Some(collation))?,
                    child: term,
                })
            }
        }
        col => {
            let mut value = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
            value.table_or_register = Cursor(cursor).as_i32()?;
            value.column_or_variable = match col {
                IndexedColumn::Column(column) => {
                    i16::try_from(*column).map_err(|_| internal("index column out of range"))?
                }
                _ => XN_ROWID,
            };
            let mut wrapper = expr(ExprOp::Token(TK_COLLATE), Some(collation))?;
            wrapper.left = Some(Box::new(value));
            Ok(IndexTerm::Column(wrapper))
        }
    }
}

enum IndexTerm<'a> {
    Column(Expr),
    Borrowed(&'a Expr),
    SyntheticCollation {
        wrapper: Expr,
        child: &'a Expr,
    },
}

impl IndexTerm<'_> {
    fn matches(&self, target: &Expr, cursor: CursorId) -> DbResult<bool> {
        let comparison = match self {
            Self::Column(key) => expr_compare(None, Some(target), Some(key), Some(cursor))?,
            Self::Borrowed(key) => expr_compare(None, Some(target), Some(key), Some(cursor))?,
            Self::SyntheticCollation { wrapper, child } => {
                expr_compare_with_rhs_left(target, wrapper, child, cursor)?
            }
        };
        Ok(comparison != ExprComparison::Different)
    }
}

fn matches_key(index: &Index, target: &ExprList, cursor: CursorId) -> DbResult<bool> {
    let count = usize::from(index.key_columns);
    if target.0.len() != count {
        return Ok(false);
    }
    let mut hits = Vec::new();
    hits.try_reserve_exact(count)?;
    hits.resize(count, false);
    for term in 0..count {
        let key = upsert_idx_col_expr(index, term, cursor)?;
        let mut matched = false;
        for (target, hit) in target.0.iter().zip(&mut hits) {
            if key.matches(&target.expr, cursor)? {
                *hit = true;
                matched = true;
            }
        }
        if !matched {
            return Ok(false);
        }
    }
    // Both sides must be covered, including target terms above bitmask width.
    Ok(hits.into_iter().all(|hit| hit))
}

fn unmatched_target(clause: usize, count: usize) -> DbError {
    const MESSAGE: &str = "ON CONFLICT clause does not match any PRIMARY KEY or UNIQUE constraint";
    if count == 1 {
        return DbError::new(ResultCode::ERROR, MESSAGE);
    }
    let ordinal = clause + 1;
    let suffix = match (ordinal % 100, ordinal % 10) {
        (11..=13, _) => "th",
        (_, 1) => "st",
        (_, 2) => "nd",
        (_, 3) => "rd",
        _ => "th",
    };
    DbError::new(ResultCode::ERROR, format!("{ordinal}{suffix} {MESSAGE}"))
}

pub(crate) fn reject_explicit_nulls(clauses: &[Upsert]) -> DbResult<()> {
    if let Some(item) = clauses
        .first()
        .and_then(|clause| clause.target.as_ref())
        .and_then(|target| target.0.iter().find(|item| item.explicit_nulls_order))
    {
        let first = item.sort_flags.contains(SortFlags::DESC)
            == item.sort_flags.contains(SortFlags::BIG_NULL);
        return Err(DbError::new(
            ResultCode::ERROR,
            if first {
                "unsupported use of NULLS FIRST"
            } else {
                "unsupported use of NULLS LAST"
            },
        ));
    }
    Ok(())
}

pub(crate) fn upsert_analyze_target(
    context: &mut CompileContext<'_, '_, '_>,
    services: &mut impl ResolverServices,
    db: DbId,
    source: &mut SrcList,
    clauses: &mut [Upsert],
) -> DbResult<()> {
    let [item] = source.0.as_slice() else {
        return Err(internal("UPSERT requires one target table"));
    };
    let table = item
        .table
        .ok_or_else(|| internal("missing UPSERT target table"))?;
    let cursor = item
        .cursor
        .ok_or_else(|| internal("missing UPSERT target cursor"))?;
    let (rowid, indexes) = {
        let table = context.catalog_table(db, table)?;
        let mut indexes = Vec::new();
        indexes.try_reserve_exact(table.indexes.len())?;
        indexes.extend_from_slice(&table.indexes);
        (table.has_rowid(), indexes)
    };
    let mut scopes = ResolverScopes::default();
    let source = scopes.add_sources(source)?;
    let scope = scopes.push(NameContext::new(Some(source), None))?;
    let mut resolver = Resolver::new(services, &mut scopes);
    let count = clauses.len();
    for ordinal in 0..count {
        let (previous, remaining) = clauses.split_at_mut(ordinal);
        let clause = &mut remaining[0];
        let Some(target) = &mut clause.target else {
            break;
        };
        resolver.resolve_expr_list_names(context, scope, target)?;
        if let Some(predicate) = &mut clause.target_where {
            resolver.resolve_expr_names(context, scope, predicate)?;
        }
        clause.index = None;
        clause.duplicate = false;
        if rowid
            && matches!(target.0.as_slice(), [item]
            if item.expr.op == ExprOp::Column && item.expr.column_or_variable == XN_ROWID)
        {
            continue;
        }
        for &id in &indexes {
            let index = context.catalog_index_owned(db, id)?;
            if !index.is_unique() || usize::from(index.key_columns) != target.0.len() {
                continue;
            }
            if let Some(predicate) = &index.predicate {
                if expr_compare(
                    Some(context),
                    clause.target_where.as_ref(),
                    Some(predicate),
                    Some(cursor),
                )? != ExprComparison::Equal
                {
                    continue;
                }
            }
            if matches_key(&index, target, cursor)? {
                clause.index = Some(id);
                clause.duplicate = upsert_of_index(previous, Some(id)).is_some();
                break;
            }
        }
        if clause.index.is_none() {
            return Err(unmatched_target(ordinal, count));
        }
    }
    Ok(())
}

pub(crate) fn upsert_next_is_ipk(remaining_after_current: &[Upsert]) -> bool {
    for clause in remaining_after_current {
        if clause.target.is_none() || clause.index.is_none() {
            return true;
        }
        if !clause.duplicate {
            return false;
        }
    }
    true
}

pub(crate) fn upsert_of_index(clauses: &[Upsert], index: Option<IndexId>) -> Option<&Upsert> {
    clauses
        .iter()
        .find(|clause| clause.target.is_none() || clause.index == index)
}

fn emit(
    context: &mut CompileContext<'_, '_, '_>,
    opcode: Opcode,
    [p1, p2, p3]: [Operand; 3],
    p4: P4,
) -> DbResult<()> {
    context.with_vdbe(|vdbe| {
        vdbe.code().emit(Instruction {
            opcode,
            p1,
            p2,
            p3,
            p4,
            p5: 0,
        })?;
        Ok(())
    })
}

fn seek_conflict_row(
    context: &mut CompileContext<'_, '_, '_>,
    db: DbId,
    table: TableId,
    index: IndexId,
    conflict: CursorId,
    data: CursorId,
) -> DbResult<()> {
    if context.catalog_table(db, table)?.has_rowid() {
        return context.with_vdbe(|vdbe| {
            let rowid = get_temp_reg(vdbe.parser())?;
            let result = (|| {
                vdbe.code().emit_op2(
                    Opcode::IdxRowid,
                    Cursor(conflict).as_i32()?,
                    Reg(rowid).as_i32()?,
                )?;
                vdbe.code().emit_op3(
                    Opcode::SeekRowid,
                    Cursor(data).as_i32()?,
                    0,
                    Reg(rowid).as_i32()?,
                )?;
                Ok(())
            })();
            release_temp_reg(vdbe.parser(), rowid);
            result
        });
    }
    let indexes = context.catalog_table_owned(db, table)?.indexes;
    let mut primary = None;
    for id in indexes {
        let candidate = context.catalog_index_owned(db, id)?;
        if candidate.is_primary_key() {
            primary = Some(candidate);
            break;
        }
    }
    let primary = primary.ok_or_else(|| internal("missing WITHOUT ROWID primary index"))?;
    let conflicting = context.catalog_index_owned(db, index)?;
    let count = NonZeroU32::new(u32::from(primary.key_columns))
        .ok_or_else(|| internal("empty WITHOUT ROWID primary key"))?;
    let registers = context.alloc_registers(count)?;
    for (offset, key) in primary
        .columns
        .get(..count.get() as usize)
        .ok_or_else(|| internal("incomplete WITHOUT ROWID primary key"))?
        .iter()
        .enumerate()
    {
        let column = conflicting
            .columns
            .iter()
            .position(|column| column == key)
            .and_then(|column| i32::try_from(column).ok())
            .ok_or_else(|| internal("primary key column missing from conflicting index"))?;
        emit(
            context,
            Opcode::Column,
            [
                Cursor(conflict),
                Int(column),
                Reg(Register(registers.0 + offset as u32)),
            ],
            P4::None,
        )?;
    }
    let found = context.with_vdbe(|vdbe| vdbe.new_label())?;
    emit(
        context,
        Opcode::Found,
        [Cursor(data), Operand::Label(found), Reg(registers)],
        P4::Int32(i32::from(primary.key_columns)),
    )?;
    emit(
        context,
        Opcode::Halt,
        [
            Int(ResultCode::CORRUPT.0),
            Int(ConflictAction::Abort as i32),
            Int(0),
        ],
        P4::Bytes(Arc::from(&b"corrupt database"[..])),
    )?;
    context.with_parse(|parse| {
        parse.may_abort = true;
        Ok(())
    })?;
    context.resolve_label(found)
}

pub(crate) struct UpsertBody<'a> {
    pub source: SrcList,
    pub set: ExprList,
    pub predicate: Option<Expr>,
    pub registers: Register,
    pub clause: &'a Upsert,
}

/// Prepare the winning conflict clause and leave its target cursor positioned.
pub(crate) fn prepare_upsert_update<'a>(
    context: &mut CompileContext<'_, '_, '_>,
    TriggerTable { db, id: table }: TriggerTable,
    source: &SrcList,
    clauses: &'a [Upsert],
    index: Option<IndexId>,
    conflict_cursor: CursorId,
    copy: &mut AstCopy<'_>,
) -> DbResult<UpsertBody<'a>> {
    let head = clauses
        .first()
        .ok_or_else(|| internal("missing INSERT UPSERT state"))?;
    let data_cursor = head
        .data_cursor
        .ok_or_else(|| internal("missing UPSERT data cursor"))?;
    let data_register = head
        .data_register
        .ok_or_else(|| internal("missing UPSERT data register"))?;
    let clause =
        upsert_of_index(clauses, index).ok_or_else(|| internal("unhandled UPSERT conflict"))?;
    let set = clause
        .set
        .as_ref()
        .ok_or_else(|| internal("expected UPSERT DO UPDATE"))?;
    if let Some(index) = index.filter(|_| conflict_cursor != data_cursor) {
        seek_conflict_row(context, db, table, index, conflict_cursor, data_cursor)?;
    }
    let table = context.catalog_table_owned(db, table)?;
    let (mut stored, mut virtual_col) = (0, u32::from(table.non_virtual_columns));
    for column in &table.columns {
        let slot = if column.flags.contains(ColumnFlags::VIRTUAL) {
            &mut virtual_col
        } else {
            &mut stored
        };
        if column.affinity == Affinity::Real {
            let register = data_register
                .0
                .checked_add(*slot)
                .map(Register)
                .ok_or_else(|| internal("excluded register out of range"))?;
            emit(
                context,
                Opcode::RealAffinity,
                [Reg(register), Int(0), Int(0)],
                P4::None,
            )?;
        }
        *slot += 1;
    }
    Ok(UpsertBody {
        source: copy.src_list_dup(source, false)?,
        set: copy.expr_list_dup(set, false)?,
        predicate: clause
            .predicate
            .as_ref()
            .map(|expr| copy.expr_dup(expr, false))
            .transpose()?,
        registers: data_register,
        clause,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{ExprLiteral, IndexKind, SchemaId, SchemaRoot};
    use syntax::parse::TK_PLUS;

    fn index(columns: Vec<IndexedColumn>) -> Index {
        let count = columns.len();
        Index {
            name: Box::from(&b"idx"[..]),
            table: TableId(1),
            key_columns: count as u16,
            columns,
            collations: (0..count).map(|_| KeyCollation::IntrinsicBinary).collect(),
            schema: SchemaId(1),
            row_estimates: Vec::new(),
            affinities: Vec::new(),
            sort_orders: Vec::new(),
            predicate: None,
            expressions: ExprList::default(),
            root: SchemaRoot::Unassigned,
            row_size_estimate: 0,
            on_error: ConflictAction::Abort,
            kind: IndexKind::Unique,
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
        }
    }

    fn column(number: i16, cursor: i32) -> Expr {
        let mut term = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        term.column_or_variable = number;
        term.table_or_register = cursor;
        term
    }

    fn list(terms: impl IntoIterator<Item = Expr>) -> ExprList {
        let mut result = ExprList::default();
        for term in terms {
            crate::expr::ast_affinity::expr_list_append(&mut result, term).unwrap();
        }
        result
    }

    #[test]
    fn conflict_targets_cover_both_sides_without_requiring_index_order() {
        let cursor = CursorId(4);
        let mut index = index((0..65).map(IndexedColumn::Column).collect());
        let target = list((0..65).rev().map(|n| column(n, 4)));
        assert!(matches_key(&index, &target, cursor).unwrap());

        // The extra target term not covered by the index is above bit 63.
        index.columns[0] = IndexedColumn::Column(1);
        assert!(!matches_key(&index, &target, cursor).unwrap());
        let target = list((1..65).rev().chain([1]).map(|n| column(n, 4)));
        assert!(matches_key(&index, &target, cursor).unwrap());
        index.columns[64] = IndexedColumn::Column(65);
        assert!(!matches_key(&index, &target, cursor).unwrap());
    }

    #[test]
    fn expression_index_target_maps_schema_cursor_and_explicit_collation() {
        fn expression(cursor: i32) -> Expr {
            let mut plus = Expr::new(ExprOp::Token(TK_PLUS), ExprOrigin::Offset(0));
            plus.left = Some(Box::new(column(2, cursor)));
            let mut literal = Expr::new(
                ExprOp::Token(syntax::parse::TK_INTEGER),
                ExprOrigin::Offset(0),
            );
            literal.literal = ExprLiteral::Integer(3);
            plus.right = Some(Box::new(literal));
            plus
        }
        fn collate(name: &[u8], inner: Expr) -> Expr {
            let mut term = expr(ExprOp::Token(TK_COLLATE), Some(name)).unwrap();
            term.left = Some(Box::new(inner));
            term
        }
        let mut index = index(vec![IndexedColumn::Expression]);
        index.expressions = list([expression(-1)]);
        index.collations[0] = KeyCollation::Named(Box::from(&b"NOCASE"[..]));
        for (target, expected) in [
            (expression(9), true),
            (collate(b"nocase", expression(9)), true),
            (collate(b"BINARY", expression(9)), false),
            (collate(b"NOCASE", expression(6)), false),
        ] {
            assert_eq!(
                matches_key(&index, &list([target]), CursorId(9)).unwrap(),
                expected
            );
        }
        index.expressions = list([collate(b"NOCASE", expression(-1))]);
        assert!(matches_key(&index, &list([expression(9)]), CursorId(9)).unwrap());
    }

    #[test]
    fn constant_expression_index_requires_collate_on_an_inline_integer_target() {
        let integer = || crate::expr::ast_affinity::expr_int32(1).unwrap();
        let mut index = index(vec![IndexedColumn::Expression]);
        index.expressions = list([integer()]);
        let cursor = CursorId(4);
        assert!(!matches_key(&index, &list([integer()]), cursor).unwrap());

        let mut target = expr(ExprOp::Token(TK_COLLATE), Some(b"BINARY")).unwrap();
        target.left = Some(Box::new(integer()));
        assert!(matches_key(&index, &list([target]), cursor).unwrap());
    }

    #[test]
    fn first_matching_clause_wins_and_redundant_indexes_do_not_delay_ipk() {
        fn clause(index: Option<IndexId>, duplicate: bool) -> Upsert {
            let mut result = upsert_new(Some(list([column(1, 0)])), None, None, None);
            result.index = index;
            result.duplicate = duplicate;
            result
        }
        let unique = Some(IndexId(11));
        let clauses = [
            clause(unique, false),
            clause(unique, true),
            clause(None, false),
            upsert_new(None, None, None, None),
        ];
        assert!(std::ptr::eq(
            upsert_of_index(&clauses, unique).unwrap(),
            &clauses[0]
        ));
        assert!(std::ptr::eq(
            upsert_of_index(&clauses, None).unwrap(),
            &clauses[2]
        ));
        assert!(std::ptr::eq(
            upsert_of_index(&clauses, Some(IndexId(31))).unwrap(),
            &clauses[3]
        ));
        assert!(!upsert_next_is_ipk(&clauses));
        assert!(upsert_next_is_ipk(&clauses[1..]));
        assert!(upsert_next_is_ipk(&clauses[3..]));
        assert!(upsert_next_is_ipk(&[]));
    }

    #[test]
    fn copy_preserves_syntax_but_not_binding_for_a_new_insert() {
        let mut clause = upsert_new(
            Some(list([column(0, 3)])),
            Some(column(1, 3)),
            Some(list([column(2, 4)])),
            Some(column(3, 4)),
        );
        clause.index = Some(IndexId(2));
        clause.data_cursor = Some(CursorId(9));
        clause.duplicate = true;
        let mut retain = |_| panic!("unexpected CTE");
        let mut window = || panic!("unexpected window");
        let mut copy = AstCopy::new(&mut retain, &mut window);
        let mut copied = upsert_dup(&[clause], &mut copy).unwrap();
        let copied = copied.pop().unwrap();
        assert!(copied.index.is_none() && copied.data_cursor.is_none() && !copied.duplicate);
        assert_eq!(copied.target.unwrap().0[0].expr.column_or_variable, 0);
        assert_eq!(copied.target_where.unwrap().column_or_variable, 1);
        assert_eq!(copied.set.unwrap().0[0].expr.column_or_variable, 2);
        assert_eq!(copied.predicate.unwrap().column_or_variable, 3);
    }

    #[test]
    fn explicit_null_order_is_rejected_with_the_written_order() {
        for (sort, message) in [
            (
                SortFlags::default(),
                b"unsupported use of NULLS FIRST".as_slice(),
            ),
            (
                SortFlags::DESC.union(SortFlags::BIG_NULL),
                b"unsupported use of NULLS FIRST",
            ),
            (SortFlags::DESC, b"unsupported use of NULLS LAST"),
            (SortFlags::BIG_NULL, b"unsupported use of NULLS LAST"),
        ] {
            let mut target = list([column(1, 0)]);
            target.0[0].sort_flags = sort;
            target.0[0].explicit_nulls_order = true;
            let err =
                reject_explicit_nulls(&[upsert_new(Some(target), None, None, None)]).unwrap_err();
            assert_eq!(err.code, ResultCode::ERROR);
            assert_eq!(err.message_bytes(), message);
        }
    }
}
