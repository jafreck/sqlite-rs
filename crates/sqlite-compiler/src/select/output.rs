//! SELECT tree construction, join constraints, and result delivery.

use std::{collections::HashMap, mem, num::NonZeroU32, sync::Arc};

use core::global::{SQLITE3_STD_TYPE, SQLITE3_STD_TYPE_AFFINITY};
use core::sqliteint::{
    Affinity, Column, ColumnFlags, CompoundOp, ConflictAction, ConnectionFlags, CursorId, DbError,
    DbResult, DistinctMode, Encoding, Expr, ExprArguments, ExprCodeListFlags, ExprDetail,
    ExprFlags, ExprList, ExprListItem, ExprListRef, ExprLiteral, ExprNameKind, ExprOp, ExprOrigin,
    IdList, IdListItem, JoinType, KeyCollation, KeyField, KeyInfo, OnClauseKind, OnOrUsing, Parse,
    Pc, Register, ResultCode, SchemaId, SchemaRoot, Select, SelectDest, SelectDestKind,
    SelectFlags, SelectId, SelectSpec, SortFlags, SourceArguments, SourceBinding, SrcItem, SrcList,
    Table, TableFlags, TableId, TableKind, Token, WalkControl, Walker, OPFLAG_APPEND,
    OPFLAG_USESEEKRESULT, SQLITE_NULLEQ,
};
use core::sqlitelimit::SQLITE_MAX_EXPR_DEPTH;
use core::util::{column_type as declared_type, log_est, str_i_hash};
use syntax::parse::{
    TK_AND, TK_ASTERISK, TK_CAST, TK_COLUMN, TK_DOT, TK_EQ, TK_FUNCTION, TK_ID, TK_SELECT,
};
use vm::vdbeaux::part_01::VdbeBuilder;
use vm::vdbeint::ColumnNameSlot;
use vm::{
    Instruction, Label, Opcode, Operand,
    Operand::{Address, Cursor, Int, Register as Reg},
    P4,
};

use super::resolve_aggregate::parse_ok;
use crate::auth::record_error;
use crate::build::tables::affinity_type;
use crate::expr::{
    analysis_subqueries::expr_is_integer,
    ast_affinity::{
        bind_vector_assignments, check_function_arg_limit, key_collation, with_expr_collation,
        FUNCTION_ARG_LIMIT,
    },
    emit::{ExprEmitServices, ExprEmitter},
    matching_aggregates::{get_temp_range, get_temp_reg, release_temp_range, release_temp_reg},
};
pub(crate) use crate::spine::check_subquery_nesting_depth;
use crate::spine::CompileContext;
use crate::walker::walk_expr_nn;

const ONE: NonZeroU32 = NonZeroU32::MIN;
const EXPR_DEPTH: usize = 3;
const JOIN_FLAGS: ExprFlags = ExprFlags::INNER_ON.union(ExprFlags::OUTER_ON);

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn sql_error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn join_bytes(parts: &[&[u8]]) -> DbResult<Vec<u8>> {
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

fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    Ok(join_bytes(&[bytes])?.into_boxed_slice())
}

fn token(expr: &Expr) -> Option<&[u8]> {
    match &expr.literal {
        ExprLiteral::Token(bytes) => Some(bytes),
        _ => None,
    }
}

fn is_column(expr: &Expr) -> bool {
    matches!(expr.op, ExprOp::Column | ExprOp::Token(TK_COLUMN))
}

fn list_item(expr: Expr) -> ExprListItem {
    ExprListItem {
        expr,
        name: None,
        name_kind: ExprNameKind::Span,
        sort_flags: SortFlags::default(),
        done: false,
        reusable: false,
        sorter_ref: false,
        explicit_nulls_order: false,
        used: false,
        using_term: false,
        star_name: false,
        no_expand: false,
        reference: order_reference(0),
    }
}

fn order_reference(result_column: u16) -> ExprListRef {
    ExprListRef::OrderBy {
        result_column,
        alias: 0,
    }
}

fn result_column(item: &ExprListItem) -> Option<usize> {
    match item.reference {
        ExprListRef::OrderBy { result_column, .. } => usize::from(result_column).checked_sub(1),
        ExprListRef::CachedConstant(_) => None,
    }
}

pub(crate) fn select_new(parse: &mut Parse<'_>, spec: SelectSpec) -> DbResult<Select> {
    let result = match spec.result {
        Some(list) => list,
        None => {
            let mut list = Vec::new();
            list.try_reserve_exact(1)?;
            list.push(list_item(Expr::new(
                ExprOp::Token(TK_ASTERISK),
                ExprOrigin::Offset(0),
            )));
            ExprList(list)
        }
    };
    parse.next_select_id = parse
        .next_select_id
        .checked_add(1)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many SELECT terms"))?;
    Ok(Select {
        id: Some(SelectId(parse.next_select_id)),
        result,
        source: spec.sources,
        predicate: spec.predicate,
        group_by: spec.group_by,
        having: spec.having,
        order_by: spec.order_by,
        flags: spec.flags,
        limit: spec.limit,
        ..Select::default()
    })
}

pub(crate) fn select_delete(mut select: Select) {
    // The backward compound chain owns its terms. Detach each before dropping it.
    let mut prior = select.prior.take();
    while let Some(mut term) = prior {
        prior = term.prior.take();
    }
}

pub(crate) fn select_dest_init(kind: SelectDestKind, parameter: i32) -> SelectDest {
    SelectDest {
        kind,
        parameter,
        second_parameter: 0,
        first_register: None,
        registers: 0,
        affinities: Vec::new(),
        queue_order: ExprList::default(),
    }
}

pub(crate) fn select_op_name(op: CompoundOp) -> &'static [u8] {
    match op {
        CompoundOp::Union => b"UNION",
        CompoundOp::UnionAll => b"UNION ALL",
        CompoundOp::Intersect => b"INTERSECT",
        CompoundOp::Except => b"EXCEPT",
    }
}

// The owning SELECT is already the rightmost term; no forward links are needed.
fn select_terms(rightmost: &Select) -> impl Iterator<Item = &Select> {
    std::iter::successors(Some(rightmost), |select| select.prior.as_deref())
}

fn leftmost_select(rightmost: &Select) -> &Select {
    let mut select = rightmost;
    while let Some(prior) = select.prior.as_deref() {
        select = prior;
    }
    select
}

fn terms_in_sql_order(rightmost: &Select) -> DbResult<Vec<&Select>> {
    let mut terms = Vec::new();
    for term in select_terms(rightmost) {
        terms.try_reserve(1)?;
        terms.push(term);
    }
    terms.reverse();
    Ok(terms)
}

pub(crate) fn join_type(
    first: Token<'_>,
    second: Option<Token<'_>>,
    third: Option<Token<'_>>,
) -> DbResult<JoinType> {
    const KEYWORDS: [(&[u8], JoinType); 7] = [
        (b"natural", JoinType::NATURAL),
        (b"left", JoinType::LEFT.union(JoinType::OUTER)),
        (b"outer", JoinType::OUTER),
        (b"right", JoinType::RIGHT.union(JoinType::OUTER)),
        (
            b"full",
            JoinType::LEFT.union(JoinType::RIGHT).union(JoinType::OUTER),
        ),
        (b"inner", JoinType::INNER),
        (b"cross", JoinType::INNER.union(JoinType::CROSS)),
    ];
    let words = [Some(first), second, third];
    let mut kind = JoinType::default();
    for word in words.into_iter().map_while(|word| word) {
        match KEYWORDS
            .iter()
            .find(|(keyword, _)| keyword.eq_ignore_ascii_case(word.bytes))
        {
            Some((_, flag)) => kind.insert(*flag),
            None => {
                kind.insert(JoinType::ERROR);
                break;
            }
        }
    }
    if kind.contains(JoinType::INNER.union(JoinType::OUTER))
        || kind.contains(JoinType::ERROR)
        || (kind.contains(JoinType::OUTER)
            && !kind.intersects(JoinType::LEFT.union(JoinType::RIGHT)))
    {
        let message = join_bytes(&[
            b"unknown join type: ",
            first.bytes,
            if second.is_some() { b" " } else { b"" },
            second.map_or(b"", |word| word.bytes),
            if third.is_some() { b" " } else { b"" },
            third.map_or(b"", |word| word.bytes),
        ])?;
        return Err(DbError::from_bytes(ResultCode::ERROR, message));
    }
    Ok(kind)
}

pub(crate) fn column_index(table: &Table, name: &[u8]) -> Option<u16> {
    let hash = str_i_hash(Some(name));
    let cached = table.column_hashes[usize::from(hash) % table.column_hashes.len()];
    let matches =
        |column: &Column| column.name_hash == hash && column.name.eq_ignore_ascii_case(name);
    if table.columns.get(usize::from(cached)).is_some_and(matches) {
        Some(u16::from(cached))
    } else {
        table
            .columns
            .iter()
            .position(matches)
            .and_then(|index| u16::try_from(index).ok())
    }
}

pub(crate) fn src_item_column_used(source: &mut SrcItem, index: u16) -> DbResult<()> {
    if let SourceBinding::Subquery(subquery) = &mut source.binding {
        if subquery.select.flags.contains(SelectFlags::NESTED_FROM) {
            subquery
                .select
                .result
                .0
                .get_mut(usize::from(index))
                .ok_or_else(|| internal("nested FROM column out of range"))?
                .used = true;
        }
    }
    Ok(())
}

/// Catalog and resolver access share the same statement-local table IDs as SELECT prep.
pub(crate) trait SelectOutputCatalog {
    fn table<'a>(
        &'a mut self,
        compile: &'a mut CompileContext<'_, '_, '_>,
        table: TableId,
    ) -> DbResult<&'a Table>;

    fn create_column(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        source: &mut SrcItem,
        index: u16,
    ) -> DbResult<Expr>;
}

fn table_and_column_index(
    compile: &mut CompileContext<'_, '_, '_>,
    catalog: &mut impl SelectOutputCatalog,
    sources: &[SrcItem],
    name: &[u8],
    ignore_hidden: bool,
) -> DbResult<Option<(usize, u16)>> {
    for (i, source) in sources.iter().enumerate() {
        let Some(table) = source.table else { continue };
        let table = catalog.table(compile, table)?;
        if let Some(col) = column_index(table, name) {
            if !ignore_hidden || !table.columns[usize::from(col)].is_hidden() {
                return Ok(Some((i, col)));
            }
        }
    }
    Ok(None)
}

pub(crate) fn set_join_expr(mut expr: &mut Expr, cursor: CursorId, kind: OnClauseKind) {
    loop {
        expr.mark_on_origin(cursor, kind);
        // The children of a dotted name are spelling tokens, not operands.
        if expr.op == ExprOp::Token(TK_DOT) {
            break;
        }
        if let ExprArguments::List(args) = &mut expr.arguments {
            for arg in &mut args.0 {
                set_join_expr(&mut arg.expr, cursor, kind);
            }
        }
        if let Some(left) = expr.left.as_deref_mut() {
            set_join_expr(left, cursor, kind);
        }
        match expr.right.as_deref_mut() {
            Some(right) => expr = right,
            None => break,
        }
    }
}

pub(crate) fn unset_join_expr(mut expr: &mut Expr, cursor: Option<CursorId>, nullable: bool) {
    loop {
        if cursor.is_none() {
            expr.flags.remove(JOIN_FLAGS);
        } else if cursor.is_some_and(|id| expr.origin == ExprOrigin::Join(id))
            && expr.flags.contains(ExprFlags::OUTER_ON)
        {
            expr.flags.remove(JOIN_FLAGS);
            expr.flags.insert(ExprFlags::INNER_ON);
        }
        if !nullable
            && is_column(expr)
            && cursor.is_some_and(|id| Some(id.0) == u32::try_from(expr.table_or_register).ok())
        {
            expr.flags.remove(ExprFlags::CAN_BE_NULL);
        }
        if expr.op == ExprOp::Token(TK_FUNCTION) {
            if let ExprArguments::List(args) = &mut expr.arguments {
                for arg in &mut args.0 {
                    unset_join_expr(&mut arg.expr, cursor, nullable);
                }
            }
        }
        if let Some(left) = expr.left.as_deref_mut() {
            unset_join_expr(left, cursor, nullable);
        }
        match expr.right.as_deref_mut() {
            Some(right) => expr = right,
            None => break,
        }
    }
}

fn clear_outer_on_expr_cb(walker: &mut Walker<'_, '_, CursorId>, expr: &mut Expr) -> WalkControl {
    if expr.origin == ExprOrigin::Join(walker.context) && expr.flags.contains(ExprFlags::OUTER_ON) {
        expr.flags.remove(JOIN_FLAGS);
    }
    WalkControl::Continue
}

pub(crate) fn clear_outer_on_expr(parse: &mut Parse<'_>, expr: &mut Expr, cursor: CursorId) {
    let mut walker = Walker {
        parse,
        expr_callback: Some(clear_outer_on_expr_cb),
        select_callback: None,
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
        context: cursor,
    };
    walk_expr_nn(&mut walker, expr);
}

pub(super) fn record_expr_depth_error(
    compile: &mut CompileContext<'_, '_, '_>,
    height: i32,
    limit: i32,
) -> DbResult<()> {
    if SQLITE_MAX_EXPR_DEPTH > 0 && height > limit {
        record_error(
            compile,
            DbError::new(
                ResultCode::ERROR,
                format!("Expression tree is too large (maximum depth {limit})"),
            ),
        )?;
    }
    Ok(())
}

fn binary(op: u8, left: Expr, right: Expr) -> Expr {
    let mut expr = Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0));
    expr.flags = ExprFlags((left.flags.0 | right.flags.0) & ExprFlags::PROPAGATE.0);
    expr.height = left.height.max(right.height).saturating_add(1);
    expr.left = Some(Box::new(left));
    expr.right = Some(Box::new(right));
    expr
}

fn append_on(
    compile: &mut CompileContext<'_, '_, '_>,
    predicate: &mut Option<Expr>,
    on: Expr,
    limit: i32,
) -> DbResult<()> {
    *predicate = Some(match predicate.take() {
        Some(where_expr) => {
            let expr = binary(TK_AND, where_expr, on);
            record_expr_depth_error(compile, expr.height, limit)?;
            expr
        }
        None => on,
    });
    Ok(())
}

fn using_error(prefix: &[u8], name: &[u8], suffix: &[u8]) -> DbError {
    match join_bytes(&[prefix, name, suffix]) {
        Ok(message) => DbError::from_bytes(ResultCode::ERROR, message),
        Err(error) => error,
    }
}

fn using_contains(source: &SrcItem, name: &[u8]) -> bool {
    matches!(&source.on_or_using, OnOrUsing::Using(list)
        if crate::build::indexes::id_list_index(list, name).is_some())
}

fn has_function_args(source: &SrcItem) -> bool {
    matches!(&source.arguments, SourceArguments::TableFunction(args) if !args.0.is_empty())
}

fn coalesce(
    compile: &mut CompileContext<'_, '_, '_>,
    args: Vec<ExprListItem>,
    limit: i32,
) -> DbResult<Expr> {
    let arg_limit = compile.connection().limits[FUNCTION_ARG_LIMIT];
    let arg_check = compile
        .with_parse(|parse| check_function_arg_limit(parse, args.len(), b"coalesce", arg_limit));
    if let Err(error) = arg_check {
        if error.code != ResultCode::ERROR {
            return Err(error);
        }
        record_error(compile, error)?;
    }
    let mut expr = Expr::new(ExprOp::Token(TK_FUNCTION), ExprOrigin::Offset(0));
    expr.literal = ExprLiteral::Token(copy_bytes(b"coalesce")?);
    expr.affinity = Affinity::Defer;
    expr.flags = ExprFlags::HAS_FUNC;
    // SQLite skips function height computation once the parse has an error.
    if compile.parse_error_count()? == 0 {
        for arg in &args {
            expr.height = expr.height.max(arg.expr.height.saturating_add(1));
            expr.flags.0 |= arg.expr.flags.0 & ExprFlags::PROPAGATE.0;
        }
        record_expr_depth_error(compile, expr.height, limit)?;
    }
    expr.arguments = ExprArguments::List(ExprList(args));
    Ok(expr)
}

pub(crate) fn process_join(
    compile: &mut CompileContext<'_, '_, '_>,
    catalog: &mut impl SelectOutputCatalog,
    select: &mut Select,
) -> DbResult<()> {
    let sources = &mut select.source.0;
    let has_right_join = sources
        .first()
        .is_some_and(|source| source.join.contains(JoinType::LEFT_OF_RIGHT_JOIN));
    let height_limit = compile.connection().limits[EXPR_DEPTH];
    let mut seen_function = false;
    for index in 1..sources.len() {
        let (left, right) = sources.split_at_mut(index);
        let right = &mut right[0];
        let Some(table) = right.table.filter(|_| left[index - 1].table.is_some()) else {
            continue;
        };
        let cursor = right
            .cursor
            .ok_or_else(|| internal("missing JOIN cursor"))?;
        let kind = if right.join.contains(JoinType::OUTER) {
            OnClauseKind::Outer
        } else {
            OnClauseKind::Inner
        };
        if right.join.contains(JoinType::NATURAL) {
            if !matches!(right.on_or_using, OnOrUsing::None) {
                return Err(sql_error(
                    "a NATURAL join may not have an ON or USING clause",
                ));
            }
            let mut candidate_names = Vec::new();
            let columns = &catalog.table(compile, table)?.columns;
            candidate_names.try_reserve(columns.len())?;
            for col in columns.iter().filter(|col| !col.is_hidden()) {
                candidate_names.push(copy_bytes(&col.name)?);
            }
            let mut using = Vec::new();
            for name in candidate_names {
                if table_and_column_index(compile, catalog, left, &name, true)?.is_some() {
                    using.try_reserve(1)?;
                    using.push(IdListItem { name });
                }
            }
            if !using.is_empty() {
                right.on_or_using = OnOrUsing::Using(IdList(using));
                right.synthesized_using = true;
            }
        }

        match mem::take(&mut right.on_or_using) {
            OnOrUsing::Using(using) => {
                let result = (|| {
                    for id in &using.0 {
                        let name = &id.name;
                        let right_col = column_index(catalog.table(compile, table)?, name);
                        let mut find_left = |sources: &[SrcItem]| {
                            table_and_column_index(
                                compile,
                                catalog,
                                sources,
                                name,
                                right.synthesized_using,
                            )
                        };
                        let (Some(right_col), Some((mut i, mut col))) = (
                            right_col,
                            if right_col.is_some() {
                                find_left(left)?
                            } else {
                                None
                            },
                        ) else {
                            return Err(using_error(
                                b"cannot join using column ",
                                name,
                                b" - column not present in both tables",
                            ));
                        };
                        src_item_column_used(&mut left[i], col)?;
                        let mut lhs = catalog.create_column(compile, &mut left[i], col)?;
                        if has_right_join {
                            lhs.flags.insert(ExprFlags::CAN_BE_NULL);
                            let mut args = Vec::new();
                            while let Some((skip, next_col)) = table_and_column_index(
                                compile,
                                catalog,
                                &left[i + 1..],
                                name,
                                right.synthesized_using,
                            )? {
                                i += skip + 1;
                                col = next_col;
                                src_item_column_used(&mut left[i], col)?;
                                if !using_contains(&left[i], name) {
                                    return Err(using_error(
                                        b"ambiguous reference to ",
                                        name,
                                        b" in USING()",
                                    ));
                                }
                                args.try_reserve(1)?;
                                args.push(list_item(lhs));
                                lhs = catalog.create_column(compile, &mut left[i], col)?;
                            }
                            if !args.is_empty() {
                                args.try_reserve(1)?;
                                args.push(list_item(lhs));
                                lhs = coalesce(compile, args, height_limit)?;
                            }
                        } else if right.join.contains(JoinType::LEFT) {
                            lhs.flags.insert(ExprFlags::CAN_BE_NULL);
                        }
                        let rhs = catalog.create_column(compile, right, right_col)?;
                        src_item_column_used(right, right_col)?;
                        let mut eq = binary(TK_EQ, lhs, rhs);
                        record_expr_depth_error(compile, eq.height, height_limit)?;
                        eq.mark_on_origin(cursor, kind);
                        append_on(compile, &mut select.predicate, eq, height_limit)?;
                        parse_ok(compile)?;
                    }
                    Ok(())
                })();
                right.on_or_using = OnOrUsing::Using(using);
                result?;
            }
            OnOrUsing::On(mut on) => {
                set_join_expr(&mut on, cursor, kind);
                append_on(compile, &mut select.predicate, *on, height_limit)?;
                parse_ok(compile)?;
                right.was_on = true;
                select.flags.insert(SelectFlags::ON_TO_WHERE);
            }
            OnOrUsing::None => {}
        }
        seen_function |= has_function_args(&left[index - 1]);
        if kind == OnClauseKind::Outer && (seen_function || has_function_args(right)) {
            select.flags.insert(SelectFlags::ON_TO_WHERE);
        }
    }
    Ok(())
}

struct ColumnScope<'a> {
    sources: &'a SrcList,
    outer: Option<&'a ColumnScope<'a>>,
}

fn expression_table(expr: &Expr) -> DbResult<TableId> {
    match expr.detail {
        ExprDetail::Table(Some(table)) => Ok(table),
        _ => Err(internal("resolved column has no table")),
    }
}

fn display_column_name<'a>(expr: &Expr, table: &'a Table) -> DbResult<&'a [u8]> {
    let column = u16::try_from(expr.column_or_variable)
        .ok()
        .or(table.integer_primary_key_column);
    match column {
        None => Ok(b"rowid"),
        Some(col) => table
            .columns
            .get(usize::from(col))
            .map(|column| column.name.as_ref())
            .ok_or_else(|| internal("result column out of range")),
    }
}

fn column_type(
    compile: &mut CompileContext<'_, '_, '_>,
    catalog: &mut impl SelectOutputCatalog,
    scope: &ColumnScope<'_>,
    expr: &Expr,
) -> DbResult<Option<Box<[u8]>>> {
    if is_column(expr) {
        let mut candidate = Some(scope);
        let cursor = CursorId(
            u32::try_from(expr.table_or_register).map_err(|_| internal("invalid column cursor"))?,
        );
        while let Some(scope) = candidate {
            if let Some(source) = scope
                .sources
                .0
                .iter()
                .find(|src| src.cursor == Some(cursor))
            {
                if let SourceBinding::Subquery(subquery) = &source.binding {
                    let sub = &subquery.select;
                    let Some(item) = usize::try_from(expr.column_or_variable)
                        .ok()
                        .and_then(|index| sub.result.0.get(index))
                    else {
                        return Ok(None);
                    };
                    return column_type(
                        compile,
                        catalog,
                        &ColumnScope {
                            sources: &sub.source,
                            outer: Some(scope),
                        },
                        &item.expr,
                    );
                }
                let Some(table) = source.table else {
                    return Ok(None);
                };
                if expr.column_or_variable < 0 {
                    return Ok(Some(copy_bytes(b"INTEGER")?));
                }
                let table = catalog.table(compile, table)?;
                let column = table
                    .columns
                    .get(expr.column_or_variable as usize)
                    .ok_or_else(|| internal("result column out of range"))?;
                if column.flags.contains(ColumnFlags::HAS_TYPE)
                    || column.standard_type.standard_name().is_some()
                {
                    return Ok(Some(copy_bytes(declared_type(column, b""))?));
                }
                return Ok(None);
            }
            candidate = scope.outer;
        }
    } else if expr.op == ExprOp::Token(TK_SELECT) {
        let ExprArguments::Select(select) = &expr.arguments else {
            return Err(internal("scalar SELECT has no query"));
        };
        let first = select
            .result
            .0
            .first()
            .ok_or_else(|| internal("empty scalar SELECT result"))?;
        return column_type(
            compile,
            catalog,
            &ColumnScope {
                sources: &select.source,
                outer: Some(scope),
            },
            &first.expr,
        );
    }
    Ok(None)
}

fn get_vdbe<T>(
    compile: &mut CompileContext<'_, '_, '_>,
    edit: impl FnOnce(&mut VdbeBuilder<'_, 'static>) -> DbResult<T>,
) -> DbResult<T> {
    compile.with_vdbe(edit)
}

fn generate_column_types(
    compile: &mut CompileContext<'_, '_, '_>,
    catalog: &mut impl SelectOutputCatalog,
    select: &Select,
) -> DbResult<()> {
    let scope = ColumnScope {
        sources: &select.source,
        outer: None,
    };
    for (index, item) in select.result.0.iter().enumerate() {
        let ty = column_type(compile, catalog, &scope, &item.expr)?;
        get_vdbe(compile, |vdbe| {
            vdbe.result_columns()
                .set_name(index, ColumnNameSlot::DeclaredType, ty.as_deref())
        })?;
    }
    Ok(())
}

pub(crate) fn generate_column_names(
    compile: &mut CompileContext<'_, '_, '_>,
    catalog: &mut impl SelectOutputCatalog,
    select: &Select,
) -> DbResult<()> {
    if compile.with_parse(|parse| Ok(parse.column_names_set))? {
        return Ok(());
    }
    let select = leftmost_select(select);
    let flags = compile.connection().flags;
    let full = flags.contains(ConnectionFlags::FULL_COLUMN_NAMES);
    let source_name = full || flags.contains(ConnectionFlags::SHORT_COLUMN_NAMES);
    let count = u16::try_from(select.result.0.len())
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many result columns"))?;
    get_vdbe(compile, |vdbe| {
        vdbe.parser().column_names_set = true;
        vdbe.set_num_columns(count)
    })?;
    for (i, item) in select.result.0.iter().enumerate() {
        let name = if let Some(alias) = item
            .name
            .as_deref()
            .filter(|_| item.name_kind == ExprNameKind::Name)
        {
            copy_bytes(alias)?
        } else if source_name && is_column(&item.expr) {
            let table = catalog.table(compile, expression_table(&item.expr)?)?;
            let name = display_column_name(&item.expr, table)?;
            if full {
                join_bytes(&[&table.name, b".", name])?.into_boxed_slice()
            } else {
                copy_bytes(name)?
            }
        } else if let Some(span) = &item.name {
            copy_bytes(span)?
        } else {
            format!("column{}", i + 1).into_bytes().into_boxed_slice()
        };
        get_vdbe(compile, |vdbe| {
            vdbe.result_columns()
                .set_name(i, ColumnNameSlot::Name, Some(&name))
        })?;
    }
    generate_column_types(compile, catalog, select)
}

fn initial_column_name(
    compile: &mut CompileContext<'_, '_, '_>,
    catalog: &mut impl SelectOutputCatalog,
    item: &ExprListItem,
    index: usize,
) -> DbResult<Vec<u8>> {
    fn chosen(name: Option<&[u8]>, index: usize) -> DbResult<Vec<u8>> {
        match name.filter(|name| {
            !name.eq_ignore_ascii_case(b"true") && !name.eq_ignore_ascii_case(b"false")
        }) {
            Some(name) => join_bytes(&[name]),
            None => Ok(format!("column{}", index + 1).into_bytes()),
        }
    }
    if let Some(alias) = item
        .name
        .as_deref()
        .filter(|_| item.name_kind == ExprNameKind::Name)
    {
        return chosen(Some(alias), index);
    }
    let mut expr =
        compile.with_collations(|_, host| Ok(host.expr_skip_collate_and_likely(&item.expr)))?;
    while expr.op == ExprOp::Token(TK_DOT) {
        expr = expr
            .right
            .as_deref()
            .ok_or_else(|| internal("qualified column has no name"))?;
    }
    if is_column(expr) {
        let table = catalog.table(compile, expression_table(expr)?)?;
        chosen(Some(display_column_name(expr, table)?), index)
    } else if expr.op == ExprOp::Token(TK_ID) {
        chosen(token(expr), index)
    } else {
        chosen(item.name.as_deref(), index)
    }
}

fn unique_column_name(
    mut name: Vec<u8>,
    names: &HashMap<Vec<u8>, bool>,
    mut progress: impl FnMut() -> DbResult<()>,
    mut random: impl FnMut() -> DbResult<u32>,
) -> DbResult<(Vec<u8>, Vec<u8>, bool)> {
    let mut key = join_bytes(&[&name])?;
    key.make_ascii_lowercase();
    let mut no_expand = false;
    let mut count = 0_u32;
    while let Some(&using_term) = names.get(&key) {
        no_expand |= using_term;
        if let Some(last) = name.iter().rposition(|byte| !byte.is_ascii_digit()) {
            if name[last] == b':' {
                name.truncate(last);
            }
        }
        count = count.wrapping_add(1);
        let suffix = format!(":{count}");
        name.try_reserve(suffix.len())?;
        name.extend_from_slice(suffix.as_bytes());
        progress()?;
        if count > 3 {
            count = random()?;
        }
        key.clear();
        key.try_reserve(name.len())?;
        key.extend_from_slice(&name);
        key.make_ascii_lowercase();
    }
    Ok((name, key, no_expand))
}

pub(crate) fn columns_from_expr_list(
    compile: &mut CompileContext<'_, '_, '_>,
    catalog: &mut impl SelectOutputCatalog,
    list: &ExprList,
    mut random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<Vec<Column>> {
    let count = list.0.len().min(i16::MAX as usize);
    let mut columns = Vec::new();
    let mut names = HashMap::new();
    columns.try_reserve_exact(count)?;
    names.try_reserve(count)?;
    for (i, item) in list.0.iter().take(count).enumerate() {
        let initial = initial_column_name(compile, catalog, item, i)?;
        let (name, key, using_collision) = unique_column_name(
            initial,
            &names,
            || compile.check_progress(),
            &mut random_suffix,
        )?;
        let mut flags = ColumnFlags::default();
        if using_collision || item.no_expand {
            flags.insert(ColumnFlags::NO_EXPAND);
        }
        names.insert(key, item.using_term);
        columns.push(Column {
            name_hash: str_i_hash(Some(&name)),
            name: name.into_boxed_slice(),
            declared_type: None,
            standard_type: Default::default(),
            collation: None,
            affinity: Affinity::None,
            not_null: ConflictAction::None,
            size_estimate: 0,
            default_index: None,
            flags,
        });
    }
    Ok(columns)
}

/// Expression affinity/datatype inference remains owned by the expression pass.
pub(crate) trait SelectOutputTypes: SelectOutputCatalog {
    fn affinity(
        &mut self,
        compile: &mut CompileContext<'_, '_, '_>,
        expr: &Expr,
    ) -> DbResult<Affinity>;
    fn data_type(&mut self, compile: &mut CompileContext<'_, '_, '_>, expr: &Expr)
        -> DbResult<u32>;
}

pub(crate) fn subquery_column_types(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut impl SelectOutputTypes,
    table: &mut Table,
    select: &Select,
    default_affinity: Affinity,
) -> DbResult<()> {
    if compile.tail().mode.in_rename_object() {
        return Ok(());
    }
    let terms = terms_in_sql_order(select)?;
    let first = terms[0];
    let scope = ColumnScope {
        sources: &first.source,
        outer: None,
    };
    for (i, column) in table.columns.iter_mut().enumerate() {
        table.flags.0 |= u32::from(column.flags.0 & ColumnFlags::NO_INSERT.0);
        let expr = subquery_expression(first, i)?;
        let mut types = 0;
        let mut pos = 0;
        let mut affinity = services.affinity(compile, expr)?;
        while affinity == Affinity::None && pos + 1 < terms.len() {
            types |= services.data_type(compile, subquery_expression(terms[pos], i)?)?;
            pos += 1;
            affinity = services.affinity(compile, subquery_expression(terms[pos], i)?)?;
        }
        if affinity == Affinity::None {
            affinity = default_affinity;
        }
        if !matches!(affinity, Affinity::None | Affinity::Blob) && terms.len() > 1 {
            for term in &terms[pos + 1..] {
                types |= services.data_type(compile, subquery_expression(term, i)?)?;
            }
            if (affinity == Affinity::Text && types & 1 != 0)
                || (affinity.is_numeric() && types & 2 != 0)
            {
                affinity = Affinity::Blob;
            } else if affinity.is_numeric() && expr.op == ExprOp::Token(TK_CAST) {
                affinity = Affinity::FlexNum;
            }
        }
        column.affinity = affinity;
        let original = column_type(compile, services, &scope, expr)?;
        let ty = original
            .as_deref()
            .filter(|ty| affinity_type(ty).0 == affinity)
            .or_else(|| {
                if matches!(affinity, Affinity::Numeric | Affinity::FlexNum) {
                    Some(&b"NUM"[..])
                } else {
                    SQLITE3_STD_TYPE_AFFINITY
                        .iter()
                        .zip(SQLITE3_STD_TYPE)
                        .skip(1)
                        .find_map(|(a, name)| (*a == affinity).then_some(name))
                }
            });
        if let Some(ty) = ty {
            column.declared_type = Some(copy_bytes(ty)?);
            column.flags.insert(ColumnFlags::HAS_TYPE);
            column.flags.remove(ColumnFlags::HAS_COLLATION);
            column.collation = None;
        }
        if let Some(collation) = crate::expr::ast_affinity::with_expr_collation(compile, expr, |seq| {
            seq.map(|seq| copy_bytes(seq.name)).transpose()
        })? {
            column.collation = Some(collation);
            column.flags.insert(ColumnFlags::HAS_COLLATION);
        }
    }
    table.row_size_estimate = 1;
    Ok(())
}

fn subquery_expression(term: &Select, column: usize) -> DbResult<&Expr> {
    term.result
        .0
        .get(column)
        .map(|item| &item.expr)
        .ok_or_else(|| internal("subquery column count does not match SELECT"))
}

pub(crate) fn result_set_of_select<S: SelectOutputTypes>(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
    affinity: Affinity,
    nesting: &mut u32,
    prepare: impl FnOnce(&mut CompileContext<'_, '_, '_>, &mut S, &mut Select, &mut u32) -> DbResult<()>,
    random_suffix: impl FnMut() -> DbResult<u32>,
) -> DbResult<Table> {
    *nesting = nesting
        .checked_add(1)
        .ok_or_else(|| sql_error("VIEWs and/or subqueries nested too deep"))?;
    check_subquery_nesting_depth(*nesting, compile.connection().limits[EXPR_DEPTH])?;
    let short = ConnectionFlags::SHORT_COLUMN_NAMES;
    let full = ConnectionFlags::FULL_COLUMN_NAMES;
    let previous = compile.connection().flags.0;
    compile.set_connection_flags(short, full)?;
    let prepared = prepare(compile, services, select, nesting);
    let current = compile.connection().flags.0;
    let restored = compile.set_connection_flags(
        ConnectionFlags(previous & !current),
        ConnectionFlags(current & !previous),
    );
    prepared?;
    restored?;
    compile.with_parse(|parse| match &parse.error {
        Some(error) => Err(error.clone()),
        None if parse.errors != 0 => Err(sql_error("SELECT preparation failed")),
        None => Ok(()),
    })?;

    let columns = columns_from_expr_list(
        compile,
        services,
        &leftmost_select(select).result,
        random_suffix,
    )?;
    let mut table = Table {
        name: Box::default(),
        columns,
        indexes: Vec::new(),
        affinities: Vec::new(),
        checks_or_view_column_names: ExprList::default(),
        root: SchemaRoot::Unassigned,
        flags: TableFlags::default(),
        integer_primary_key_column: None,
        non_virtual_columns: 0,
        row_estimate: log_est(1_048_576),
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
    };
    subquery_column_types(compile, services, &mut table, select, affinity)?;
    *nesting -= 1;
    Ok(table)
}

pub(crate) fn multi_select_coll_seq(
    compile: &mut CompileContext<'_, '_, '_>,
    rightmost: &Select,
    column: usize,
) -> DbResult<Option<Box<[u8]>>> {
    for select in terms_in_sql_order(rightmost)? {
        if select.flags.contains(SelectFlags::VALUES) && !select.source.0.is_empty() {
            continue;
        }
        if let Some(item) = select.result.0.get(column) {
            let name = with_expr_collation(compile, &item.expr, |seq| {
                seq.map(|seq| copy_bytes(seq.name)).transpose()
            })?;
            if name.is_some() {
                return Ok(name);
            }
        }
    }
    Ok(None)
}

pub(crate) fn converted_order_by_coll(
    compile: &mut CompileContext<'_, '_, '_>,
    subquery: &Select,
    order: &mut ExprList,
) -> DbResult<()> {
    if compile.tail().mode.in_rename_object() {
        return Ok(());
    }
    for item in &mut order.0 {
        if item.expr.flags.contains(ExprFlags::COLLATE) {
            continue;
        }
        let column = result_column(item).ok_or_else(|| internal("unresolved compound ORDER BY"))?;
        if let Some(collation) = multi_select_coll_seq(compile, subquery, column)? {
            let expr = mem::replace(
                &mut item.expr,
                Expr::new(ExprOp::Token(TK_ID), ExprOrigin::Offset(0)),
            );
            item.expr = compile.with_collations(|parse, host| {
                host.expr_add_collate_string(parse, expr, &collation)
            })?;
        }
    }
    Ok(())
}

pub(crate) fn key_info_alloc(encoding: Encoding, keys: usize, extra: usize) -> DbResult<KeyInfo> {
    let nomem = || DbError::new(ResultCode::NOMEM, "out of memory");
    let all = keys
        .checked_add(extra)
        .filter(|&count| u16::try_from(count).is_ok())
        .ok_or_else(nomem)?;
    let mut fields = Vec::new();
    fields.try_reserve_exact(all)?;
    fields.resize_with(all, || KeyField {
        collation: KeyCollation::IntrinsicBinary,
        sort: SortFlags::default(),
    });
    Ok(KeyInfo::Index {
        encoding,
        key_fields: keys as u16,
        fields,
    })
}

pub(crate) fn key_info_from_expr_list(
    compile: &mut CompileContext<'_, '_, '_>,
    list: &ExprList,
    start: usize,
    extra: usize,
) -> DbResult<Arc<KeyInfo>> {
    let keys = list
        .0
        .get(start..)
        .ok_or_else(|| internal("invalid key-field offset"))?;
    let extra = extra
        .checked_add(1)
        .ok_or_else(|| DbError::new(ResultCode::NOMEM, "out of memory"))?;
    let mut info = key_info_alloc(compile.connection().encoding, keys.len(), extra)?;
    if let KeyInfo::Index { fields, .. } = &mut info {
        for (field, term) in fields.iter_mut().zip(keys) {
            field.collation = key_collation(compile, &term.expr)?;
            field.sort = term.sort_flags;
        }
    }
    // KeyInfo references are Arc clones and are released on drop, including P4 replacement.
    Ok(Arc::new(info))
}

fn width(n: usize) -> DbResult<i32> {
    i32::try_from(n).map_err(|_| DbError::new(ResultCode::TOOBIG, "too many SELECT fields"))
}

fn register_count(n: usize) -> DbResult<NonZeroU32> {
    NonZeroU32::new(width(n)? as u32).ok_or_else(|| internal("empty SELECT register range"))
}

fn offset(register: Register, n: usize) -> DbResult<Register> {
    register
        .0
        .checked_add(width(n)? as u32)
        .filter(|&value| i32::try_from(value).is_ok())
        .map(Register)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "SELECT register out of range"))
}

fn label(compile: &mut CompileContext<'_, '_, '_>) -> DbResult<Label> {
    get_vdbe(compile, |vdbe| vdbe.new_label())
}

fn pc(compile: &mut CompileContext<'_, '_, '_>) -> DbResult<Pc> {
    get_vdbe(compile, |vdbe| Ok(vdbe.code().next_pc()))
}

fn emit(
    compile: &mut CompileContext<'_, '_, '_>,
    opcode: Opcode,
    [p1, p2, p3]: [Operand; 3],
    p4: P4,
    p5: u16,
) -> DbResult<Pc> {
    get_vdbe(compile, |vdbe| {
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
    emit(compile, opcode, [p1, p2, p3], P4::None, 0)
}

fn goto(compile: &mut CompileContext<'_, '_, '_>, target: Operand) -> DbResult<()> {
    get_vdbe(compile, |vdbe| vdbe.code().emit_goto(target).map(|_| ()))
}

fn jump_here(compile: &mut CompileContext<'_, '_, '_>, branch: Pc) -> DbResult<()> {
    get_vdbe(compile, |vdbe| vdbe.code().jump_here(branch))
}

pub(crate) fn compute_limit_registers(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut dyn ExprEmitServices,
    select: &mut Select,
    end: Operand,
) -> DbResult<()> {
    if select.limit_register.is_some() {
        return Ok(());
    }
    let Some(limit) = &select.limit else {
        return Ok(());
    };
    let value = limit
        .left
        .as_deref()
        .ok_or_else(|| internal("LIMIT has no value"))?;
    let limit_reg = compile.alloc_registers(ONE)?;
    select.limit_register = Some(limit_reg);
    get_vdbe(compile, |_| Ok(()))?;
    if let Some(value) = expr_is_integer(value, Some(compile), false)? {
        op(compile, Opcode::Integer, Int(value), Reg(limit_reg), Int(0))?;
        if value == 0 {
            goto(compile, end)?;
        } else if value > 0 {
            let estimate = log_est(value as u64);
            if estimate < select.row_estimate {
                select.row_estimate = estimate;
                select.flags.insert(SelectFlags::FIXED_LIMIT);
            }
        }
    } else {
        ExprEmitter::new(compile, services).expr_code(Some(value), limit_reg)?;
        must_be_int(compile, limit_reg)?;
        op(compile, Opcode::IfNot, Reg(limit_reg), end, Int(0))?;
    }
    if let Some(value) = limit.right.as_deref() {
        let offset_reg = compile.alloc_registers(register_count(2)?)?;
        select.offset_register = Some(offset_reg);
        ExprEmitter::new(compile, services).expr_code(Some(value), offset_reg)?;
        must_be_int(compile, offset_reg)?;
        op(
            compile,
            Opcode::OffsetLimit,
            Reg(limit_reg),
            Reg(offset(offset_reg, 1)?),
            Reg(offset_reg),
        )?;
    }
    Ok(())
}

fn must_be_int(compile: &mut CompileContext<'_, '_, '_>, register: Register) -> DbResult<()> {
    op(compile, Opcode::MustBeInt, Reg(register), Int(0), Int(0))?;
    compile.with_parse(|parse| {
        parse.may_abort = true;
        Ok(())
    })
}

pub(crate) fn code_offset(
    compile: &mut CompileContext<'_, '_, '_>,
    skip: Option<Register>,
    next: Operand,
) -> DbResult<()> {
    if let Some(skip) = skip {
        op(compile, Opcode::IfPos, Reg(skip), next, Int(1))?;
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DistinctIntent {
    None,
    Distinct,
    DistinctAndOrderBy,
}

#[derive(Clone, Copy)]
pub(crate) struct DistinctCtx {
    pub(crate) mode: DistinctMode,
    pub(crate) cursor: CursorId,
    pub(crate) open: Pc,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DistinctBacking {
    Ephemeral(CursorId),
    Previous(Register),
    Unique,
}

pub(crate) fn code_distinct(
    compile: &mut CompileContext<'_, '_, '_>,
    mode: DistinctMode,
    cursor: CursorId,
    repeat: Operand,
    results: &ExprList,
    row: Register,
) -> DbResult<DistinctBacking> {
    let n = results.0.len();
    match mode {
        DistinctMode::Unique => Ok(DistinctBacking::Unique),
        DistinctMode::Ordered => {
            let previous = compile.alloc_registers(register_count(n)?)?;
            let save = label(compile)?;
            for (i, term) in results.0.iter().enumerate() {
                let (opcode, target) = if i + 1 == n {
                    (Opcode::Eq, repeat)
                } else {
                    (Opcode::Ne, Operand::Label(save))
                };
                let coll = with_expr_collation(compile, &term.expr, |seq| {
                    Ok(match seq {
                        Some(seq) => P4::Collation {
                            name: Arc::from(copy_bytes(seq.name)?),
                            encoding: seq.encoding,
                        },
                        None => P4::None,
                    })
                })?;
                emit(
                    compile,
                    opcode,
                    [Reg(offset(row, i)?), target, Reg(offset(previous, i)?)],
                    coll,
                    u16::from(SQLITE_NULLEQ),
                )?;
            }
            compile.resolve_label(save)?;
            op(
                compile,
                Opcode::Copy,
                Reg(row),
                Reg(previous),
                Int(width(n)? - 1),
            )?;
            Ok(DistinctBacking::Previous(previous))
        }
        DistinctMode::Noop | DistinctMode::Unordered => {
            let temporary = compile.with_parse(get_temp_reg)?;
            emit(
                compile,
                Opcode::Found,
                [Cursor(cursor), repeat, Reg(row)],
                P4::Int32(width(n)?),
                0,
            )?;
            op(
                compile,
                Opcode::MakeRecord,
                Reg(row),
                Int(width(n)?),
                Reg(temporary),
            )?;
            emit(
                compile,
                Opcode::IdxInsert,
                [Cursor(cursor), Reg(temporary), Reg(row)],
                P4::Int32(width(n)?),
                u16::from(OPFLAG_USESEEKRESULT),
            )?;
            release_register(compile, temporary)?;
            Ok(DistinctBacking::Ephemeral(cursor))
        }
    }
}

pub(crate) fn fix_distinct_open_eph(
    compile: &mut CompileContext<'_, '_, '_>,
    backing: DistinctBacking,
    open: Pc,
) -> DbResult<()> {
    if matches!(backing, DistinctBacking::Ephemeral(_)) {
        return Ok(());
    }
    get_vdbe(compile, |vdbe| {
        if vdbe.parser().errors != 0 {
            return Ok(());
        }
        let code = vdbe.code();
        code.change_to_noop(open)?;
        let after = Pc(open.0 + 1);
        if after.0 < code.next_pc().0 && code.instruction_mut(after)?.opcode == Opcode::Explain {
            code.change_to_noop(after)?;
        }
        if let DistinctBacking::Previous(previous) = backing {
            // Cleared NULL is unequal to ordinary NULL, so the first all-NULL row is kept.
            let init = code.instruction_mut(open)?;
            *init = Instruction::new(Opcode::Null, 1, 0, 0);
            init.p2 = Reg(previous);
        }
        Ok(())
    })
}

fn explain(compile: &mut CompileContext<'_, '_, '_>, detail: &[u8]) -> DbResult<()> {
    if compile.tail().explain == 2 {
        get_vdbe(compile, |vdbe| {
            vdbe.explain(false, false, Arc::from(copy_bytes(detail)?))
        })
        .map(|_| ())?;
    }
    Ok(())
}

pub(crate) fn explain_temp_table(
    compile: &mut CompileContext<'_, '_, '_>,
    usage: &[u8],
) -> DbResult<()> {
    if compile.tail().explain == 2 {
        explain(compile, &join_bytes(&[b"USE TEMP B-TREE FOR ", usage])?)?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(crate) enum SortStorage {
    Ephemeral,
    Sorter,
}

pub(crate) struct SortCtx {
    pub(crate) order_by: ExprList,
    pub(crate) order_satisfied: usize,
    pub(crate) cursor: CursorId,
    pub(crate) open: Pc,
    pub(crate) storage: SortStorage,
    pub(crate) rejected: Option<Label>,
    done: Option<Label>,
    block_output: Option<(Label, Register)>,
}

impl SortCtx {
    pub(crate) fn new(
        order_by: ExprList,
        cursor: CursorId,
        open: Pc,
        storage: SortStorage,
    ) -> Self {
        Self {
            order_by,
            order_satisfied: 0,
            cursor,
            open,
            storage,
            rejected: None,
            done: None,
            block_output: None,
        }
    }

    fn has_sequence(&self) -> bool {
        matches!(self.storage, SortStorage::Ephemeral)
    }

    fn key_count(&self) -> DbResult<usize> {
        self.order_by
            .0
            .len()
            .checked_sub(self.order_satisfied)
            .filter(|&count| count != 0)
            .ok_or_else(|| internal("sorter has no unsatisfied ORDER BY terms"))
    }
}

#[derive(Clone, Copy)]
struct RowLoadInfo {
    result: Register,
    flags: ExprCodeListFlags,
}

fn inner_loop_load_row(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut dyn ExprEmitServices,
    select: &Select,
    info: RowLoadInfo,
) -> DbResult<()> {
    ExprEmitter::new(compile, services).expr_code_expr_list(
        &select.result,
        info.result,
        None,
        info.flags,
    )?;
    Ok(())
}

#[derive(Clone, Copy)]
struct SortRow {
    data: Register,
    original: Option<Register>,
    fields: usize,
    prefix: usize,
    deferred: Option<RowLoadInfo>,
}

fn make_sorter_record(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut dyn ExprEmitServices,
    select: &Select,
    first: Register,
    count: usize,
    deferred: Option<RowLoadInfo>,
) -> DbResult<Register> {
    let record = compile.alloc_registers(ONE)?;
    if let Some(load) = deferred {
        inner_loop_load_row(compile, services, select, load)?;
    }
    op(
        compile,
        Opcode::MakeRecord,
        Reg(first),
        Int(width(count)?),
        Reg(record),
    )?;
    Ok(record)
}

fn split_sorter_key(
    compile: &mut CompileContext<'_, '_, '_>,
    sort: &SortCtx,
    record_fields: usize,
) -> DbResult<Arc<KeyInfo>> {
    let extra = get_vdbe(compile, |vdbe| {
        let open = vdbe.code().instruction_mut(sort.open)?;
        let P4::KeyInfo(info) = &open.p4 else {
            return Err(internal("missing sorter key"));
        };
        let KeyInfo::Index {
            fields, key_fields, ..
        } = info.as_ref()
        else {
            return Err(internal("invalid sorter key"));
        };
        fields
            .len()
            .checked_sub(usize::from(*key_fields) + 1)
            .ok_or_else(|| internal("invalid sorter key width"))
    })?;
    let suffix = key_info_from_expr_list(compile, &sort.order_by, sort.order_satisfied, extra)?;
    let original = get_vdbe(compile, |vdbe| {
        let open = vdbe.code().instruction_mut(sort.open)?;
        open.p2 = Int(width(record_fields)?);
        let old = mem::replace(&mut open.p4, P4::KeyInfo(suffix));
        match old {
            P4::KeyInfo(key) => Ok(key),
            _ => Err(internal("missing sorter prefix key")),
        }
    })?;
    let KeyInfo::Index {
        encoding,
        fields,
        key_fields,
    } = original.as_ref()
    else {
        return Err(internal("invalid sorter prefix key"));
    };
    let mut compare = key_info_alloc(*encoding, usize::from(*key_fields), extra + 1)?;
    if let KeyInfo::Index {
        fields: compare, ..
    } = &mut compare
    {
        for (to, from) in compare.iter_mut().zip(fields) {
            if let KeyCollation::Named(name) = &from.collation {
                to.collation = KeyCollation::Named(copy_bytes(name)?);
            }
        }
    }
    Ok(Arc::new(compare))
}

fn push_onto_sorter(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut dyn ExprEmitServices,
    sort: &mut SortCtx,
    select: &Select,
    row: SortRow,
) -> DbResult<()> {
    let order_terms = sort.order_by.0.len();
    let suffix_keys = sort.key_count()?;
    let prefix = order_terms + usize::from(sort.has_sequence());
    let all_fields = prefix + row.fields;
    let record_fields = all_fields - sort.order_satisfied;
    let base = if row.prefix == 0 {
        compile.alloc_registers(register_count(all_fields)?)?
    } else {
        if row.prefix != prefix {
            return Err(internal("invalid sorter prefix register range"));
        }
        Register(
            row.data
                .0
                .checked_sub(width(prefix)? as u32)
                .filter(|&reg| reg > 0)
                .ok_or_else(|| internal("invalid sorter base register"))?,
        )
    };
    let combined_limit = match select.offset_register {
        Some(offset_reg) => Some(offset(offset_reg, 1)?),
        None => select.limit_register,
    };
    let done = label(compile)?;
    sort.done = Some(done);
    let mut flags = ExprCodeListFlags::DUP;
    if row.original.is_some() {
        flags.insert(ExprCodeListFlags::REF);
    }
    ExprEmitter::new(compile, services).expr_code_expr_list(
        &sort.order_by,
        base,
        row.original,
        flags,
    )?;
    let sequence = offset(base, order_terms)?;
    if sort.has_sequence() {
        op(
            compile,
            Opcode::Sequence,
            Cursor(sort.cursor),
            Reg(sequence),
            Int(0),
        )?;
    }
    if row.prefix == 0 && row.fields > 0 {
        ExprEmitter::new(compile, services).expr_code_move(
            row.data,
            offset(base, prefix)?,
            width(row.fields)? as u32,
        )?;
    }
    let record_start = offset(base, sort.order_satisfied)?;
    let mut packed = None;
    if sort.order_satisfied > 0 {
        packed = Some(make_sorter_record(
            compile,
            services,
            select,
            record_start,
            record_fields,
            row.deferred,
        )?);
        let prev = compile.alloc_registers(register_count(sort.order_satisfied)?)?;
        let first = if sort.has_sequence() {
            op(compile, Opcode::IfNot, Reg(sequence), Int(0), Int(0))?
        } else {
            op(
                compile,
                Opcode::SequenceTest,
                Cursor(sort.cursor),
                Int(0),
                Int(0),
            )?
        };
        let key = split_sorter_key(compile, sort, record_fields)?;
        emit(
            compile,
            Opcode::Compare,
            [Reg(prev), Reg(base), Int(width(sort.order_satisfied)?)],
            P4::KeyInfo(key),
            0,
        )?;
        let flush = label(compile)?;
        let equal = label(compile)?;
        op(
            compile,
            Opcode::Jump,
            Operand::Label(flush),
            Operand::Label(equal),
            Operand::Label(flush),
        )?;
        compile.resolve_label(flush)?;
        let block = label(compile)?;
        let return_reg = compile.alloc_registers(ONE)?;
        sort.block_output = Some((block, return_reg));
        op(
            compile,
            Opcode::Gosub,
            Reg(return_reg),
            Operand::Label(block),
            Int(0),
        )?;
        op(
            compile,
            Opcode::ResetSorter,
            Cursor(sort.cursor),
            Int(0),
            Int(0),
        )?;
        if let Some(limit) = combined_limit {
            op(
                compile,
                Opcode::IfNot,
                Reg(limit),
                Operand::Label(done),
                Int(0),
            )?;
        }
        jump_here(compile, first)?;
        ExprEmitter::new(compile, services).expr_code_move(
            base,
            prev,
            width(sort.order_satisfied)? as u32,
        )?;
        compile.resolve_label(equal)?;
    }
    let skip = if let Some(limit) = combined_limit {
        let room = op(compile, Opcode::IfNotZero, Reg(limit), Int(0), Int(0))?;
        op(compile, Opcode::Last, Cursor(sort.cursor), Int(0), Int(0))?;
        let skip = emit(
            compile,
            Opcode::IdxLE,
            [Cursor(sort.cursor), Int(0), Reg(record_start)],
            P4::Int32(width(suffix_keys)?),
            0,
        )?;
        op(compile, Opcode::Delete, Cursor(sort.cursor), Int(0), Int(0))?;
        jump_here(compile, room)?;
        Some(skip)
    } else {
        None
    };
    let packed = match packed {
        Some(record) => record,
        None => make_sorter_record(
            compile,
            services,
            select,
            record_start,
            record_fields,
            row.deferred,
        )?,
    };
    let insert = if sort.has_sequence() {
        Opcode::IdxInsert
    } else {
        Opcode::SorterInsert
    };
    emit(
        compile,
        insert,
        [Cursor(sort.cursor), Reg(packed), Reg(record_start)],
        P4::Int32(width(record_fields)?),
        0,
    )?;
    if let Some(skip) = skip {
        if let Some(rejected) = sort.rejected {
            get_vdbe(compile, |vdbe| {
                vdbe.code().change_p2(skip, Operand::Label(rejected))
            })?;
        } else {
            jump_here(compile, skip)?;
        }
    }
    Ok(())
}

fn release_register(compile: &mut CompileContext<'_, '_, '_>, register: Register) -> DbResult<()> {
    compile.with_parse(|parse| {
        release_temp_reg(parse, register);
        Ok(())
    })
}

fn temp_range(compile: &mut CompileContext<'_, '_, '_>, count: usize) -> DbResult<Register> {
    compile.with_parse(|parse| get_temp_range(parse, register_count(count)?.get()))
}

fn release_range(
    compile: &mut CompileContext<'_, '_, '_>,
    register: Register,
    count: usize,
) -> DbResult<()> {
    compile.with_parse(|parse| {
        release_temp_range(parse, register, register_count(count)?.get());
        Ok(())
    })
}

fn destination_cursor(parameter: i32) -> DbResult<CursorId> {
    Int(parameter).as_cursor()
}

fn insertion(
    compile: &mut CompileContext<'_, '_, '_>,
    cursor: CursorId,
    record: Register,
    rowid: Register,
) -> DbResult<()> {
    emit(
        compile,
        Opcode::Insert,
        [Cursor(cursor), Reg(record), Reg(rowid)],
        P4::None,
        u16::from(OPFLAG_APPEND),
    )?;
    Ok(())
}

fn update_from(
    compile: &mut CompileContext<'_, '_, '_>,
    dest: &SelectDest,
    row: Register,
    fields: usize,
) -> DbResult<()> {
    let cursor = destination_cursor(dest.parameter)?;
    let record = compile.with_parse(get_temp_reg)?;
    let has_rowid = dest.second_parameter < 0;
    let skip = usize::from(has_rowid);
    let count = fields
        .checked_sub(skip)
        .ok_or_else(|| internal("UPDATE FROM has no rowid"))?;
    op(
        compile,
        Opcode::MakeRecord,
        Reg(offset(row, skip)?),
        Int(width(count)?),
        Reg(record),
    )?;
    if has_rowid {
        op(
            compile,
            Opcode::Insert,
            Cursor(cursor),
            Reg(record),
            Reg(row),
        )?;
    } else {
        emit(
            compile,
            Opcode::IdxInsert,
            [Cursor(cursor), Reg(record), Reg(row)],
            P4::Int32(dest.second_parameter),
            0,
        )?;
    }
    release_register(compile, record)
}

fn insert_set(
    compile: &mut CompileContext<'_, '_, '_>,
    dest: &SelectDest,
    row: Register,
    fields: usize,
    record: Register,
    bloom: bool,
) -> DbResult<()> {
    if fields != dest.affinities.len() {
        return Err(internal("SELECT set affinity count does not match row"));
    }
    let n = width(fields)?;
    let cursor = Cursor(destination_cursor(dest.parameter)?);
    emit(
        compile,
        Opcode::MakeRecord,
        [Reg(row), Int(n), Reg(record)],
        P4::Affinities(Arc::from(dest.affinities.as_slice())),
        0,
    )?;
    emit(
        compile,
        Opcode::IdxInsert,
        [cursor, Reg(record), Reg(row)],
        P4::Int32(n),
        0,
    )?;
    if bloom && dest.second_parameter != 0 {
        emit(
            compile,
            Opcode::FilterAdd,
            [
                Reg(Int(dest.second_parameter).as_register()?),
                Int(0),
                Reg(row),
            ],
            P4::Int32(n),
            0,
        )?;
        explain(compile, b"CREATE BLOOM FILTER")?;
    }
    Ok(())
}

fn queue_row(
    compile: &mut CompileContext<'_, '_, '_>,
    dest: &SelectDest,
    row: Register,
    fields: usize,
) -> DbResult<()> {
    let cursor = destination_cursor(dest.parameter)?;
    let n = dest.queue_order.0.len();
    let record = compile.with_parse(get_temp_reg)?;
    let key = temp_range(compile, n + 2)?;
    let data = offset(key, n + 1)?;
    let distinct = if dest.kind == SelectDestKind::DistinctQueue {
        let seen = Cursor(destination_cursor(
            dest.parameter
                .checked_add(1)
                .ok_or_else(|| internal("queue cursor overflow"))?,
        )?);
        let branch = emit(
            compile,
            Opcode::Found,
            [seen, Int(0), Reg(row)],
            P4::Int32(width(fields)?),
            0,
        )?;
        Some((seen, branch))
    } else {
        None
    };
    op(
        compile,
        Opcode::MakeRecord,
        Reg(row),
        Int(width(fields)?),
        Reg(data),
    )?;
    if let Some((seen, _)) = distinct {
        emit(
            compile,
            Opcode::IdxInsert,
            [seen, Reg(data), Int(0)],
            P4::None,
            u16::from(OPFLAG_USESEEKRESULT),
        )?;
    }
    for (i, term) in dest.queue_order.0.iter().enumerate() {
        let index = result_column(term)
            .filter(|&index| index < fields)
            .ok_or_else(|| internal("unresolved queue ORDER BY"))?;
        op(
            compile,
            Opcode::SCopy,
            Reg(offset(row, index)?),
            Reg(offset(key, i)?),
            Int(0),
        )?;
    }
    op(
        compile,
        Opcode::Sequence,
        Cursor(cursor),
        Reg(offset(key, n)?),
        Int(0),
    )?;
    op(
        compile,
        Opcode::MakeRecord,
        Reg(key),
        Int(width(n + 2)?),
        Reg(record),
    )?;
    emit(
        compile,
        Opcode::IdxInsert,
        [Cursor(cursor), Reg(record), Reg(key)],
        P4::Int32(width(n + 2)?),
        0,
    )?;
    if let Some((_, branch)) = distinct {
        jump_here(compile, branch)?;
    }
    release_register(compile, record)?;
    release_range(compile, key, n + 2)
}

pub(crate) struct SelectLoop<'a> {
    pub(crate) source: Option<CursorId>,
    pub(crate) sort: Option<&'a mut SortCtx>,
    pub(crate) distinct: Option<DistinctCtx>,
    pub(crate) next: Operand,
    pub(crate) end: Operand,
}

pub(crate) fn select_inner_loop(
    compile: &mut CompileContext<'_, '_, '_>,
    services: &mut dyn ExprEmitServices,
    select: &mut Select,
    dest: &mut SelectDest,
    loop_: SelectLoop<'_>,
) -> DbResult<()> {
    use SelectDestKind::*;
    if select
        .flags
        .contains(SelectFlags::UPDATE_FROM.union(SelectFlags::AGGREGATE))
    {
        // Keep the RHS in the tree until aggregate analysis can see correlated calls.
        bind_vector_assignments(compile, &mut select.result, |expr| {
            services.duplicate_expr(expr)
        })?;
    }
    let SelectLoop {
        source,
        sort,
        distinct,
        next,
        end,
    } = loop_;
    if sort
        .as_deref()
        .is_some_and(|sort| sort.order_satisfied > sort.order_by.0.len())
    {
        return Err(internal(
            "satisfied ORDER BY prefix exceeds sort key length",
        ));
    }
    let sort = sort.filter(|sort| sort.order_satisfied != sort.order_by.0.len());
    let distinct = distinct.filter(|distinct| distinct.mode != DistinctMode::Noop);
    let sorted = sort.is_some();
    if !sorted && distinct.is_none() {
        code_offset(compile, select.offset_register, next)?;
    }
    let mut fields = select.result.0.len();
    let mut prefix = 0;
    let row = if let Some(row) = dest.first_register {
        if offset(row, fields)?.0 > compile.with_parse(|parse| Ok(parse.registers))? {
            compile.alloc_registers(register_count(fields)?)?;
        }
        row
    } else {
        if let Some(sort) = sort.as_deref() {
            prefix = sort.order_by.0.len() + usize::from(sort.has_sequence());
            compile.alloc_registers(register_count(prefix)?)?;
        }
        let row = compile.alloc_registers(register_count(fields)?)?;
        dest.first_register = Some(row);
        row
    };
    dest.registers = register_count(fields)?.get();

    let mut deferred = None;
    let mut original = Some(row);
    if let Some(source) = source {
        for i in 0..fields {
            op(
                compile,
                Opcode::Column,
                Cursor(source),
                Int(width(i)?),
                Reg(offset(row, i)?),
            )?;
        }
    } else if dest.kind != Exists || distinct.is_some() {
        let mut flags = ExprCodeListFlags::default();
        if matches!(dest.kind, Memory | Output | Coroutine) {
            flags.insert(ExprCodeListFlags::DUP);
        }
        if let Some(sort) = sort.as_deref().filter(|_| {
            distinct.is_none()
                && matches!(dest.kind, Set | Memory | Coroutine | Output | UpdateFrom)
        }) {
            flags.insert(ExprCodeListFlags::OMIT_REF.union(ExprCodeListFlags::REF));
            for (i, term) in sort
                .order_by
                .0
                .iter()
                .enumerate()
                .skip(sort.order_satisfied)
            {
                if let Some(column) = result_column(term) {
                    let item = select
                        .result
                        .0
                        .get_mut(column)
                        .ok_or_else(|| internal("ORDER BY result column out of range"))?;
                    item.reference =
                        order_reference(u16::try_from(i + 1 - sort.order_satisfied).map_err(
                            |_| DbError::new(ResultCode::TOOBIG, "too many ORDER BY terms"),
                        )?);
                }
            }
            fields = select
                .result
                .0
                .iter()
                .filter(|item| result_column(item).is_none())
                .count();
            if fields != select.result.0.len() {
                original = None;
            }
        }
        let load = RowLoadInfo { result: row, flags };
        if select.limit_register.is_some()
            && prefix > 0
            && flags.contains(ExprCodeListFlags::OMIT_REF)
        {
            deferred = Some(load);
            original = None;
        } else {
            inner_loop_load_row(compile, services, select, load)?;
        }
    }
    if let Some(distinct) = distinct {
        let backing = code_distinct(
            compile,
            distinct.mode,
            distinct.cursor,
            next,
            &select.result,
            row,
        )?;
        fix_distinct_open_eph(compile, backing, distinct.open)?;
        if !sorted {
            code_offset(compile, select.offset_register, next)?;
        }
    }

    let sort_row = SortRow {
        data: row,
        original,
        fields,
        prefix,
        deferred,
    };
    match dest.kind {
        Fifo | DistinctFifo | Table | EphemeralTable => {
            let first = temp_range(compile, prefix + 1)?;
            let packed = offset(first, prefix)?;
            op(
                compile,
                Opcode::MakeRecord,
                Reg(row),
                Int(width(fields)?),
                Reg(packed),
            )?;
            let cursor = destination_cursor(dest.parameter)?;
            let test = if dest.kind == DistinctFifo {
                let seen = Cursor(destination_cursor(
                    dest.parameter
                        .checked_add(1)
                        .ok_or_else(|| internal("FIFO cursor overflow"))?,
                )?);
                let test = emit(
                    compile,
                    Opcode::Found,
                    [seen, Int(0), Reg(packed)],
                    P4::Int32(0),
                    0,
                )?;
                emit(
                    compile,
                    Opcode::IdxInsert,
                    [seen, Reg(packed), Reg(row)],
                    P4::Int32(width(fields)?),
                    0,
                )?;
                Some(test)
            } else {
                None
            };
            if let Some(sort) = sort {
                push_onto_sorter(
                    compile,
                    services,
                    sort,
                    select,
                    SortRow {
                        data: packed,
                        fields: 1,
                        ..sort_row
                    },
                )?;
            } else {
                let rowid = compile.with_parse(get_temp_reg)?;
                op(
                    compile,
                    Opcode::NewRowid,
                    Cursor(cursor),
                    Reg(rowid),
                    Int(0),
                )?;
                insertion(compile, cursor, packed, rowid)?;
                release_register(compile, rowid)?;
            }
            if let Some(test) = test {
                jump_here(compile, test)?;
            }
            release_range(compile, first, prefix + 1)?;
        }
        Queue | DistinctQueue => queue_row(compile, dest, row, fields)?,
        Exists => {
            op(
                compile,
                Opcode::Integer,
                Int(1),
                Reg(Int(dest.parameter).as_register()?),
                Int(0),
            )?;
        }
        Discard => {}
        UpdateFrom | Set | Memory | Coroutine | Output => {
            if let Some(sort) = sort {
                push_onto_sorter(compile, services, sort, select, sort_row)?;
                if dest.kind == Set {
                    dest.second_parameter = 0;
                } else if dest.kind == Memory {
                    dest.parameter = Reg(row).as_i32()?;
                }
            } else {
                match dest.kind {
                    UpdateFrom => {
                        op(compile, Opcode::IsNull, Reg(row), end, Int(0))?;
                        update_from(compile, dest, row, fields)?;
                    }
                    Set => {
                        let record = compile.with_parse(get_temp_reg)?;
                        insert_set(compile, dest, row, fields, record, true)?;
                        release_register(compile, record)?;
                    }
                    Memory => {
                        let target = Int(dest.parameter).as_register()?;
                        if row != target {
                            op(
                                compile,
                                Opcode::Copy,
                                Reg(row),
                                Reg(target),
                                Int(width(fields)? - 1),
                            )?;
                        }
                    }
                    Coroutine => {
                        op(
                            compile,
                            Opcode::Yield,
                            Reg(Int(dest.parameter).as_register()?),
                            Int(0),
                            Int(0),
                        )?;
                    }
                    Output => {
                        op(
                            compile,
                            Opcode::ResultRow,
                            Reg(row),
                            Int(width(fields)?),
                            Int(0),
                        )?;
                    }
                    _ => unreachable!(),
                }
            }
        }
    }
    if !sorted {
        if let Some(limit) = select.limit_register {
            op(compile, Opcode::DecrJumpZero, Reg(limit), end, Int(0))?;
        }
    }
    Ok(())
}

pub(crate) fn generate_sort_tail(
    compile: &mut CompileContext<'_, '_, '_>,
    select: &Select,
    sort: &SortCtx,
    dest: &SelectDest,
) -> DbResult<()> {
    use SelectDestKind::*;
    let keys = sort.key_count()?;
    let end = sort
        .done
        .ok_or_else(|| internal("sorter input was not compiled"))?;
    let next = label(compile)?;
    if sort.order_satisfied == 0 {
        explain_temp_table(compile, b"ORDER BY")?;
    } else if keys == 1 {
        explain_temp_table(compile, b"LAST TERM OF ORDER BY")?;
    } else if compile.tail().explain == 2 {
        explain_temp_table(compile, format!("LAST {keys} TERMS OF ORDER BY").as_bytes())?;
    }
    if let Some((block, ret)) = sort.block_output {
        op(
            compile,
            Opcode::Gosub,
            Reg(ret),
            Operand::Label(block),
            Int(0),
        )?;
        goto(compile, Operand::Label(end))?;
        compile.resolve_label(block)?;
    }
    let packed_table = matches!(dest.kind, Table | EphemeralTable);
    let fields = if packed_table {
        0
    } else {
        select.result.0.len()
    };
    let (row, temp) = match dest.kind {
        Output | Coroutine | Memory => {
            let row = dest
                .first_register
                .ok_or_else(|| internal("missing destination registers"))?;
            if dest.kind == Memory && select.offset_register.is_some() {
                op(compile, Opcode::Null, Int(0), Reg(row), Int(0))?;
            }
            (row, None)
        }
        Table | EphemeralTable | Set | UpdateFrom => {
            let rowid = compile.with_parse(get_temp_reg)?;
            let row = if packed_table {
                compile.with_parse(get_temp_reg)?
            } else {
                temp_range(compile, fields)?
            };
            (row, Some(rowid))
        }
        _ => return Err(internal("invalid sorted SELECT destination")),
    };
    let sorter = Cursor(sort.cursor);
    let (read, top) = if sort.has_sequence() {
        op(compile, Opcode::Sort, sorter, Operand::Label(end), Int(0))?;
        let top = pc(compile)?;
        code_offset(compile, select.offset_register, Operand::Label(next))?;
        if let Some(limit) = select
            .limit_register
            .filter(|_| select.offset_register.is_some())
        {
            op(compile, Opcode::AddImm, Reg(limit), Int(-1), Int(0))?;
        }
        (sorter, top)
    } else {
        if select.limit_register.is_some() || select.offset_register.is_some() {
            return Err(internal("streaming sorter cannot enforce LIMIT or OFFSET"));
        }
        let record = compile.alloc_registers(ONE)?;
        let pseudo = Cursor(compile.alloc_cursors(ONE)?);
        let once = if sort.block_output.is_some() {
            Some(op(compile, Opcode::Once, Int(0), Int(0), Int(0))?)
        } else {
            None
        };
        op(
            compile,
            Opcode::OpenPseudo,
            pseudo,
            Reg(record),
            Int(width(keys + 1 + fields)?),
        )?;
        if let Some(once) = once {
            jump_here(compile, once)?;
        }
        op(
            compile,
            Opcode::SorterSort,
            sorter,
            Operand::Label(end),
            Int(0),
        )?;
        let top = pc(compile)?;
        op(compile, Opcode::SorterData, sorter, Reg(record), pseudo)?;
        (pseudo, top)
    };
    let first_data = keys + usize::from(sort.has_sequence());
    if packed_table {
        op(
            compile,
            Opcode::Column,
            read,
            Int(width(first_data)?),
            Reg(row),
        )?;
    } else {
        let mut data = first_data
            + select
                .result
                .0
                .iter()
                .filter(|item| result_column(item).is_none())
                .count();
        for (i, item) in select.result.0.iter().enumerate().rev() {
            let col = if let Some(index) = result_column(item) {
                index
            } else {
                data -= 1;
                data
            };
            op(
                compile,
                Opcode::Column,
                read,
                Int(width(col)?),
                Reg(offset(row, i)?),
            )?;
        }
    }
    match dest.kind {
        Table | EphemeralTable => {
            let rowid = temp.ok_or_else(|| internal("missing sorter rowid register"))?;
            let cursor = destination_cursor(dest.parameter)?;
            op(
                compile,
                Opcode::NewRowid,
                Cursor(cursor),
                Reg(rowid),
                Int(0),
            )?;
            insertion(compile, cursor, row, rowid)?;
        }
        Set => insert_set(
            compile,
            dest,
            row,
            fields,
            temp.ok_or_else(|| internal("missing sorter record register"))?,
            false,
        )?,
        Memory => {}
        UpdateFrom => update_from(compile, dest, row, fields)?,
        Output => {
            op(
                compile,
                Opcode::ResultRow,
                Reg(row),
                Int(width(fields)?),
                Int(0),
            )?;
        }
        Coroutine => {
            op(
                compile,
                Opcode::Yield,
                Reg(Int(dest.parameter).as_register()?),
                Int(0),
                Int(0),
            )?;
        }
        _ => unreachable!(),
    }
    if let Some(temp) = temp {
        if packed_table {
            release_register(compile, row)?;
        } else {
            release_range(compile, row, fields)?;
        }
        release_register(compile, temp)?;
    }
    compile.resolve_label(next)?;
    let advance = if sort.has_sequence() {
        Opcode::Next
    } else {
        Opcode::SorterNext
    };
    op(compile, advance, sorter, Address(top), Int(0))?;
    if let Some((_, ret)) = sort.block_output {
        op(compile, Opcode::Return, Reg(ret), Int(0), Int(0))?;
    }
    compile.resolve_label(end)
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{
        AggInfo, AggInfoId, AuthorizerDecision, AuthorizerRequest, CollationHost, CollationLookup,
        CollationLookupMode, ConnectionId, ConnectionView, DbId, DiagnosticHost,
        FunctionResolution, Index, IndexId, IndexSample, InterruptFlag, OpenState,
        ResolvedCollation, SchemaInitInfo, SchemaLoadState, SqlHost, StatementId, Subquery,
        Trigger, TriggerId, VirtualTableId,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use core::vdbemem::Mem;
    use syntax::parse::{TK_COLLATE, TK_INTEGER, TK_LIMIT, TK_NULL};
    use vm::vdbe::{HaltContext, HaltOutcome, Step, TriggerCounters, VmHost, VmState};

    use crate::dispatch::CompileOptions;
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;

    macro_rules! unused_callbacks {
        ($(fn $name:ident($($args:tt)*) $(-> $result:ty)?;)*) => {$(
            fn $name($($args)*) $(-> $result)? {
                unreachable!(concat!("unexpected test callback: ", stringify!($name)))
            }
        )*};
    }

    #[derive(Default)]
    struct Host {
        flags: ConnectionFlags,
        schema_load: SchemaInitInfo,
        interrupt: InterruptFlag,
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &[],
                encoding: Encoding::Utf8,
                flags: self.flags,
                db_flags: Default::default(),
                disabled_optimizations: 0,
                limits: &HARD_LIMITS,
                schema_load: &self.schema_load,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }

        fn collations(&mut self) -> &mut dyn CollationHost {
            self
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self
        }
        fn set_connection_flags(
            &mut self,
            set: ConnectionFlags,
            clear: ConnectionFlags,
        ) -> DbResult<()> {
            self.flags.remove(clear);
            self.flags.insert(set);
            Ok(())
        }
        unused_callbacks! {
            fn schema(&self, _: DbId) -> DbResult<CatalogSchema<'_>>;
            fn table(&self, _: TableId) -> DbResult<&Table>;
            fn index(&self, _: IndexId) -> DbResult<&Index>;
            fn trigger(&self, _: TriggerId) -> DbResult<&Trigger>;
            fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]>;
            fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()>;
            fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>>;
            fn find_function(&self, _: &[u8], _: i16, _: Encoding, _: bool) -> FunctionResolution<'_>;
            fn authorize(&mut self, _: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision>;
            fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId>;
            fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan>;
            fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()>;
            fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()>;
            fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()>;
            fn sql_host(&mut self) -> &mut dyn SqlHost;
        }
    }

    impl CollationHost for Host {
        fn expr_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<Option<ResolvedCollation<'_>>> {
            let name: &[u8] = match token(expr) {
                Some(b"NOCASE") => b"NOCASE",
                Some(b"RTRIM") => b"RTRIM",
                _ => return Ok(None),
            };
            Ok(Some(ResolvedCollation {
                name,
                encoding: Encoding::Utf8,
                aligned: false,
                compare: &<[u8]>::cmp,
            }))
        }
        fn expr_skip_collate_and_likely<'a>(&self, expr: &'a Expr) -> &'a Expr {
            expr
        }
        fn expr_nn_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            Ok(ResolvedCollation {
                name: b"BINARY",
                encoding: Encoding::Utf8,
                aligned: false,
                compare: &<[u8]>::cmp,
            })
        }
        unused_callbacks! {
            fn find_coll_seq(&mut self, _: Encoding, _: Option<&[u8]>, _: CollationLookupMode) -> DbResult<CollationLookup<'_>>;
            fn locate_coll_seq(&mut self, _: &mut Parse<'_>, _: &[u8], _: SchemaLoadState) -> DbResult<CollationLookup<'_>>;
            fn expr_coll_seq_match(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<bool>;
            fn expr_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare(&self, _: &[u8], _: &[u8]) -> std::cmp::Ordering;
            fn is_binary(&self, _: Option<ResolvedCollation<'_>>) -> bool;
            fn expr_add_collate_token(&mut self, _: &mut Parse<'_>, _: Expr, _: Token<'_>, _: bool) -> DbResult<Expr>;
        }
        fn expr_add_collate_string(
            &mut self,
            _: &mut Parse<'_>,
            expr: Expr,
            name: &[u8],
        ) -> DbResult<Expr> {
            let mut wrapper = term(TK_COLLATE);
            wrapper.literal = ExprLiteral::Token(copy_bytes(name)?);
            wrapper.left = Some(Box::new(expr));
            wrapper.flags = ExprFlags::COLLATE;
            Ok(wrapper)
        }
        fn expr_skip_collate<'a>(&self, expr: &'a Expr) -> &'a Expr {
            expr
        }
    }

    impl DiagnosticHost for Host {
        fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }
        unused_callbacks! {
            fn report_error(&mut self, _: ResultCode, _: u32, _: &str) -> ResultCode;
            fn corrupt_error(&mut self, _: u32) -> ResultCode;
            fn misuse_error(&mut self, _: u32) -> ResultCode;
            fn cantopen_error(&mut self, _: u32) -> ResultCode;
            fn error_msg(&mut self, _: &mut Parse<'_>, _: DbError);
            fn error_to_parser(&mut self, _: &mut Parse<'_>, _: ResultCode) -> ResultCode;
            fn err_str(&self, _: ResultCode) -> &'static str;
            fn error(&mut self, _: ResultCode);
            fn error_clear(&mut self);
            fn error_with_msg(&mut self, _: DbError);
            fn system_error(&mut self, _: ResultCode);
            fn record_error_byte_offset(&mut self, _: Option<usize>);
            fn record_error_offset_of_expr(&mut self, _: &Expr);
            fn api_exit(&mut self, _: ResultCode) -> ResultCode;
        }
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }
        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }
        fn publish_trigger_changes(&mut self, changes: i64) {
            assert_eq!(changes, 0);
        }
        fn restore_trigger_counters(&mut self, _: TriggerCounters) {}
        fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome {
            assert!(halt.error.is_none());
            HaltOutcome::Complete
        }
    }

    #[derive(Default)]
    struct Services(Vec<Table>);

    impl SelectOutputCatalog for Services {
        fn table<'a>(
            &'a mut self,
            _: &'a mut CompileContext<'_, '_, '_>,
            table: TableId,
        ) -> DbResult<&'a Table> {
            self.0
                .get(table.0 as usize)
                .ok_or_else(|| internal("test table not found"))
        }

        fn create_column(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            source: &mut SrcItem,
            index: u16,
        ) -> DbResult<Expr> {
            let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
            expr.table_or_register = Cursor(source.cursor.unwrap()).as_i32()?;
            expr.column_or_variable = index as i16;
            expr.detail = ExprDetail::Table(source.table);
            Ok(expr)
        }
    }

    impl SelectOutputTypes for Services {
        fn affinity(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            expr: &Expr,
        ) -> DbResult<Affinity> {
            Ok(expr.affinity)
        }

        fn data_type(&mut self, _: &mut CompileContext<'_, '_, '_>, expr: &Expr) -> DbResult<u32> {
            Ok(match expr.op {
                ExprOp::Token(TK_INTEGER) => 1,
                _ if expr.affinity == Affinity::Text => 2,
                _ => 4,
            })
        }
    }

    impl ExprEmitServices for Services {
        unused_callbacks! {
            fn duplicate_expr(&mut self, _: &Expr) -> DbResult<Expr>;
            fn database_for_table(&self, _: &CompileContext<'_, '_, '_>, _: TableId) -> DbResult<DbId>;
            fn aggregate(&self, _: AggInfoId) -> DbResult<&AggInfo>;
            fn code_subselect(&mut self, _: &mut CompileContext<'_, '_, '_>, _: &Expr) -> DbResult<Register>;
            fn code_in(&mut self, _: &mut CompileContext<'_, '_, '_>, _: &Expr, _: Operand, _: Operand, _: &mut crate::expr::emit::ExprCodeState) -> DbResult<()>;
        }
    }

    fn term(op: u8) -> Expr {
        Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0))
    }

    fn integer(value: u32) -> Expr {
        let mut expr = term(TK_INTEGER);
        expr.literal = ExprLiteral::Integer(value);
        expr.flags = ExprFlags::LEAF.union(ExprFlags::INT_VALUE);
        expr
    }

    fn named(name: &[u8]) -> ExprListItem {
        let mut result = list_item(term(TK_NULL));
        result.name_kind = ExprNameKind::Name;
        result.name = Some(name.into());
        result
    }

    fn compile_test(
        host: &mut Host,
        edit: impl FnOnce(&mut CompileContext<'_, '_, '_>),
    ) -> vm::vdbeaux::part_01::PreparedCode {
        let opts = CompileOptions::default();
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, opts.opcode_limit);
        let tail = {
            let mut ctx = CompileContext::new(&mut state, opts.parser, Default::default(), 0);
            edit(&mut ctx);
            op(&mut ctx, Opcode::Halt, Int(0), Int(0), Int(0)).unwrap();
            mem::take(ctx.tail())
        };
        state
            .finish(b"", tail, false, false, false)
            .unwrap()
            .unwrap()
    }

    fn compiled_table(
        ctx: &mut CompileContext<'_, '_, '_>,
        services: &mut Services,
        names: &[&[u8]],
    ) -> Table {
        let mut query = Select {
            result: ExprList(names.iter().map(|name| named(name)).collect()),
            flags: SelectFlags::RESOLVED,
            ..Select::default()
        };
        result_set_of_select(
            ctx,
            services,
            &mut query,
            Affinity::Blob,
            &mut 0,
            |_, _, _, _| Ok(()),
            || Ok(50),
        )
        .unwrap()
    }

    #[test]
    fn join_keywords_keep_historic_permutations_but_reject_conflicts() {
        let word = |bytes| Token { bytes, offset: 0 };
        let full = join_type(word(b"RiGhT"), Some(word(b"outer")), Some(word(b"LEFT"))).unwrap();
        assert!(full.contains(JoinType::LEFT.union(JoinType::RIGHT).union(JoinType::OUTER)));
        let cross =
            join_type(word(b"Natural"), Some(word(b"cross")), Some(word(b"CROSS"))).unwrap();
        assert!(cross.contains(
            JoinType::NATURAL
                .union(JoinType::INNER)
                .union(JoinType::CROSS)
        ));
        for words in [
            (&b"OUTER"[..], None),
            (&b"CROSS"[..], Some(&b"left"[..])),
            (&b"sideways"[..], None),
        ] {
            assert_eq!(
                join_type(word(words.0), words.1.map(word), None)
                    .unwrap_err()
                    .code,
                ResultCode::ERROR
            );
        }
    }

    #[test]
    fn natural_join_ignores_hidden_and_full_join_coalesces_prior_using_columns() {
        compile_test(&mut Host::default(), |ctx| {
            let mut services = Services::default();
            for name in [b"key", b"Key", b"KEY"] {
                let mut table = compiled_table(ctx, &mut services, &[name, b"hidden"]);
                table.columns[1].flags.insert(ColumnFlags::HIDDEN);
                services.0.push(table);
            }
            let source = |id, join| SrcItem {
                table: Some(TableId(id)),
                cursor: Some(CursorId(id)),
                join,
                ..SrcItem::default()
            };
            let mut left = source(0, JoinType::LEFT_OF_RIGHT_JOIN);
            left.binding = SourceBinding::Subquery(Subquery {
                select: Box::new(Select {
                    flags: SelectFlags::NESTED_FROM,
                    result: ExprList(vec![named(b"key"), named(b"hidden")]),
                    ..Select::default()
                }),
                materialize_entry: None,
                return_register: None,
                result_register: None,
            });
            let natural = JoinType::NATURAL.union(JoinType::OUTER);
            let mut select = Select {
                source: SrcList(vec![
                    left,
                    source(1, natural.union(JoinType::RIGHT)),
                    source(2, natural.union(JoinType::LEFT)),
                ]),
                ..Select::default()
            };
            process_join(ctx, &mut services, &mut select).unwrap();
            for source in &select.source.0[1..] {
                assert!(source.synthesized_using);
                assert!(matches!(&source.on_or_using, OnOrUsing::Using(ids) if ids.0.len() == 1));
            }
            let SourceBinding::Subquery(left) = &select.source.0[0].binding else {
                panic!("nested FROM lost")
            };
            assert!(left.select.result.0[0].used);
            assert!(!left.select.result.0[1].used);
            let second = select.predicate.as_ref().unwrap().right.as_deref().unwrap();
            assert_eq!(second.origin, ExprOrigin::Join(CursorId(2)));
            assert!(second.flags.contains(ExprFlags::OUTER_ON));
            let coalesced = second.left.as_deref().unwrap();
            assert_eq!(token(coalesced), Some(&b"coalesce"[..]));
            assert_eq!(coalesced.affinity, Affinity::Defer);
            assert!(matches!(&coalesced.arguments, ExprArguments::List(args)
                if args.0.iter().map(|item| item.expr.table_or_register).eq([0, 1])));

            let mut partial = Select {
                source: SrcList(vec![
                    source(0, JoinType::LEFT_OF_RIGHT_JOIN),
                    source(1, JoinType::INNER),
                    source(2, natural),
                ]),
                ..Select::default()
            };
            let error = process_join(ctx, &mut services, &mut partial).unwrap_err();
            assert_eq!(
                error.message_bytes(),
                b"ambiguous reference to KEY in USING()"
            );
        });
    }

    #[test]
    fn join_marker_changes_stop_at_select_bodies_and_keep_nullable_columns() {
        let mut nullable = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        nullable.table_or_register = 3;
        nullable.flags.insert(ExprFlags::CAN_BE_NULL);
        let mut scalar = term(TK_SELECT);
        scalar.arguments = ExprArguments::Select(Box::new(Select {
            result: ExprList(vec![list_item(term(TK_NULL))]),
            ..Select::default()
        }));
        let mut root = binary(TK_EQ, nullable, scalar);
        set_join_expr(&mut root, CursorId(3), OnClauseKind::Outer);
        let ExprArguments::Select(subquery) = &root.right.as_deref().unwrap().arguments else {
            panic!("scalar SELECT lost")
        };
        assert!(!subquery.result.0[0].expr.flags.intersects(JOIN_FLAGS));
        unset_join_expr(&mut root, Some(CursorId(3)), true);
        assert!(root
            .left
            .as_deref()
            .unwrap()
            .flags
            .contains(ExprFlags::INNER_ON.union(ExprFlags::CAN_BE_NULL)));
        set_join_expr(&mut root, CursorId(3), OnClauseKind::Outer);
        clear_outer_on_expr(&mut Parse::default(), &mut root, CursorId(3));
        assert!(!root.flags.intersects(JOIN_FLAGS));
        assert!(root
            .left
            .as_deref()
            .unwrap()
            .flags
            .contains(ExprFlags::CAN_BE_NULL));
    }

    #[test]
    fn derived_names_are_case_insensitive_and_boolean_names_get_a_fallback() {
        let mut host = Host {
            flags: ConnectionFlags::FULL_COLUMN_NAMES,
            ..Host::default()
        };
        compile_test(&mut host, |ctx| {
            let mut services = Services::default();
            let mut using = named(b"Name");
            using.using_term = true;
            let input = ExprList(vec![
                using,
                named(b"name:1"),
                named(b"NAME"),
                named(b"false"),
                named(b"x\xff"),
            ]);
            let columns = columns_from_expr_list(ctx, &mut services, &input, || {
                panic!("no random suffix required")
            })
            .unwrap();
            assert!(columns.iter().map(|col| col.name.as_ref()).eq([
                &b"Name"[..],
                b"name:1",
                b"NAME:2",
                b"column4",
                b"x\xff",
            ]));
            assert!(columns[2].flags.contains(ColumnFlags::NO_EXPAND));
            let mut depth = 0;
            let error = result_set_of_select(
                ctx,
                &mut services,
                &mut Select::default(),
                Affinity::Blob,
                &mut depth,
                |ctx, _, _, _| {
                    assert!(ctx
                        .connection()
                        .flags
                        .contains(ConnectionFlags::SHORT_COLUMN_NAMES));
                    assert!(!ctx
                        .connection()
                        .flags
                        .contains(ConnectionFlags::FULL_COLUMN_NAMES));
                    ctx.set_connection_flags(
                        ConnectionFlags::TRUSTED_SCHEMA,
                        ConnectionFlags::default(),
                    )?;
                    Err(sql_error("prepare failed"))
                },
                || Ok(50),
            )
            .unwrap_err();
            assert_eq!(error.message_bytes(), b"prepare failed");
            assert!(ctx
                .connection()
                .flags
                .contains(ConnectionFlags::FULL_COLUMN_NAMES));
            assert!(!ctx
                .connection()
                .flags
                .contains(ConnectionFlags::SHORT_COLUMN_NAMES));
            assert!(check_subquery_nesting_depth(9, 10).is_ok());
            assert!(check_subquery_nesting_depth(10, 10).is_err());
            assert!(!ctx
                .connection()
                .flags
                .contains(ConnectionFlags::TRUSTED_SCHEMA));
        });
    }

    #[test]
    fn ordered_distinct_keeps_the_first_all_null_row_and_skips_the_next() {
        let mut host = Host::default();
        let code = compile_test(&mut host, |ctx| {
            let mut services = Services::default();
            let count = ctx.alloc_registers(ONE).unwrap();
            op(ctx, Opcode::Integer, Int(1), Reg(count), Int(0)).unwrap();
            let cursor = ctx.alloc_cursors(ONE).unwrap();
            let open = op(ctx, Opcode::OpenEphemeral, Cursor(cursor), Int(0), Int(0)).unwrap();
            let top = Address(pc(ctx).unwrap());
            let next = label(ctx).unwrap();
            let end = label(ctx).unwrap();
            let mut select = Select {
                result: ExprList(vec![list_item(term(TK_NULL)), list_item(term(TK_NULL))]),
                ..Select::default()
            };
            generate_column_names(ctx, &mut services, &select).unwrap();
            let mut dest = select_dest_init(SelectDestKind::Output, 0);
            select_inner_loop(
                ctx,
                &mut services,
                &mut select,
                &mut dest,
                SelectLoop {
                    source: None,
                    sort: None,
                    distinct: Some(DistinctCtx {
                        mode: DistinctMode::Ordered,
                        cursor,
                        open,
                    }),
                    next: Operand::Label(next),
                    end: Operand::Label(end),
                },
            )
            .unwrap();
            ctx.resolve_label(next).unwrap();
            op(ctx, Opcode::IfPos, Reg(count), top, Int(1)).unwrap();
            ctx.resolve_label(end).unwrap();
        });
        let mut vm = VmState::new(code.program, &host).unwrap();
        assert!(
            matches!(vm.step(&mut host).unwrap(), Step::Row(row) if row.len() == 2 && row.iter().all(Mem::is_null))
        );
        assert!(matches!(vm.step(&mut host).unwrap(), Step::Done));
    }

    #[test]
    fn bounded_sorter_defers_payload_and_reads_referenced_result_from_key() {
        let mut host = Host::default();
        let code = compile_test(&mut host, |ctx| {
            let mut services = Services::default();
            let mut order = list_item(integer(9));
            order.reference = order_reference(1);
            let order = ExprList(vec![order]);
            let key = key_info_from_expr_list(ctx, &order, 0, 2).unwrap();
            let cursor = ctx.alloc_cursors(ONE).unwrap();
            let open = emit(
                ctx,
                Opcode::OpenEphemeral,
                [Cursor(cursor), Int(4), Int(0)],
                P4::KeyInfo(key),
                0,
            )
            .unwrap();
            let mut sort = SortCtx::new(order, cursor, open, SortStorage::Ephemeral);
            let mut limit = term(TK_LIMIT);
            limit.left = Some(Box::new(integer(2)));
            limit.right = Some(Box::new(integer(1)));
            let mut select = Select {
                result: ExprList(vec![list_item(integer(9)), list_item(integer(42))]),
                limit: Some(limit),
                row_estimate: log_est(1000),
                ..Select::default()
            };
            generate_column_names(ctx, &mut services, &select).unwrap();
            let end = label(ctx).unwrap();
            let exit = Operand::Label(end);
            compute_limit_registers(ctx, &mut services, &mut select, exit).unwrap();
            assert_eq!(select.row_estimate, log_est(2));
            let mut dest = select_dest_init(SelectDestKind::Output, 0);
            select_inner_loop(
                ctx,
                &mut services,
                &mut select,
                &mut dest,
                SelectLoop {
                    source: None,
                    sort: Some(&mut sort),
                    distinct: None,
                    next: exit,
                    end: exit,
                },
            )
            .unwrap();
            generate_sort_tail(ctx, &select, &sort, &dest).unwrap();
            ctx.resolve_label(end).unwrap();
        });
        let ops = code.program.instructions();
        let at = |opcode| ops.iter().position(|op| op.opcode == opcode).unwrap();
        assert!(at(Opcode::OffsetLimit) < at(Opcode::IfNotZero));
        let payload = ops
            .iter()
            .position(|op| op.opcode == Opcode::Integer && op.p1 == Int(42))
            .unwrap();
        assert!(at(Opcode::IdxLE) < payload && payload < at(Opcode::IdxInsert));
        assert_eq!(ops[at(Opcode::MakeRecord)].p2, Int(3));
        assert!(at(Opcode::IfPos) < at(Opcode::Column));
        let columns = ops
            .iter()
            .filter(|op| op.opcode == Opcode::Column)
            .map(|op| op.p2);
        assert!(columns.eq([Int(2), Int(0)]));
    }

    #[test]
    fn compound_metadata_uses_leftmost_names_and_follows_scalar_origin() {
        let mut host = Host {
            flags: ConnectionFlags::FULL_COLUMN_NAMES,
            ..Host::default()
        };
        let code = compile_test(&mut host, |ctx| {
            let mut services = Services::default();
            let mut table = compiled_table(ctx, &mut services, &[b"c"]);
            table.name = Box::from(&b"t"[..]);
            table.columns[0].declared_type = Some(Box::from(&b"DOUBLE PRECISION"[..]));
            table.columns[0].flags.insert(ColumnFlags::HAS_TYPE);
            services.0.push(table);
            let mut source = SrcItem {
                table: Some(TableId(0)),
                cursor: Some(CursorId(2)),
                ..SrcItem::default()
            };
            let first = services.create_column(ctx, &mut source, 0).unwrap();
            let second = services.create_column(ctx, &mut source, 0).unwrap();
            let mut scalar = named(b"aliased");
            scalar.expr = term(TK_SELECT);
            scalar.expr.arguments = ExprArguments::Select(Box::new(Select {
                result: ExprList(vec![list_item(second)]),
                ..Select::default()
            }));
            let compound = Select {
                result: ExprList(vec![named(b"wrong"), named(b"also_wrong")]),
                compound_op: Some(CompoundOp::Union),
                prior: Some(Box::new(Select {
                    source: SrcList(vec![source]),
                    result: ExprList(vec![list_item(first), scalar]),
                    ..Select::default()
                })),
                ..Select::default()
            };
            generate_column_names(ctx, &mut services, &compound).unwrap();
            generate_column_names(ctx, &mut services, &Select::default()).unwrap();
        });
        let columns = &code.columns;
        assert_eq!(columns.name(0, ColumnNameSlot::Name), Some(&b"t.c"[..]));
        assert_eq!(columns.name(1, ColumnNameSlot::Name), Some(&b"aliased"[..]));
        for i in 0..2 {
            assert_eq!(
                columns.name(i, ColumnNameSlot::DeclaredType),
                Some(&b"DOUBLE PRECISION"[..])
            );
        }
    }

    #[test]
    fn block_sorter_compares_the_prefix_and_writes_only_the_suffix() {
        let code = compile_test(&mut Host::default(), |ctx| {
            let mut services = Services::default();
            let mut prefix = list_item(integer(1));
            prefix.sort_flags = SortFlags::DESC;
            let mut suffix = list_item(integer(2));
            suffix.sort_flags = SortFlags::DESC.union(SortFlags::BIG_NULL);
            let order = ExprList(vec![prefix, suffix]);
            let key = key_info_from_expr_list(ctx, &order, 0, 1).unwrap();
            let cursor = ctx.alloc_cursors(ONE).unwrap();
            let open = emit(
                ctx,
                Opcode::SorterOpen,
                [Cursor(cursor), Int(4), Int(0)],
                P4::KeyInfo(key),
                0,
            )
            .unwrap();
            let mut sort = SortCtx::new(order, cursor, open, SortStorage::Sorter);
            sort.order_satisfied = 1;
            let mut select = Select {
                result: ExprList(vec![list_item(integer(99))]),
                ..Select::default()
            };
            generate_column_names(ctx, &mut services, &select).unwrap();
            let exit = label(ctx).unwrap();
            let mut dest = select_dest_init(SelectDestKind::Output, 0);
            select_inner_loop(
                ctx,
                &mut services,
                &mut select,
                &mut dest,
                SelectLoop {
                    source: None,
                    sort: Some(&mut sort),
                    distinct: None,
                    next: Operand::Label(exit),
                    end: Operand::Label(exit),
                },
            )
            .unwrap();
            generate_sort_tail(ctx, &select, &sort, &dest).unwrap();
            ctx.resolve_label(exit).unwrap();
        });
        let ops = code.program.instructions();
        let get = |opcode| ops.iter().find(|op| op.opcode == opcode).unwrap();
        let key = |op: &Instruction| match &op.p4 {
            P4::KeyInfo(info) => Arc::clone(info),
            _ => panic!("missing comparison key"),
        };
        let open = get(Opcode::SorterOpen);
        assert_eq!(open.p2, Int(2));
        assert!(
            matches!(key(open).as_ref(), KeyInfo::Index { key_fields: 1, fields, .. }
            if fields[0].sort == SortFlags::DESC.union(SortFlags::BIG_NULL))
        );
        let compare = get(Opcode::Compare);
        assert_eq!(compare.p3, Int(1));
        assert!(
            matches!(key(compare).as_ref(), KeyInfo::Index { fields, .. }
            if fields[0].sort == SortFlags::default())
        );
        let flush = get(Opcode::Jump);
        assert_eq!(flush.p1, flush.p3);
        assert_ne!(flush.p1, flush.p2);
        assert_eq!(
            ops.iter().filter(|op| op.opcode == Opcode::Gosub).count(),
            2
        );
    }

    #[test]
    fn converted_order_by_uses_the_first_compound_collation_unless_explicit() {
        compile_test(&mut Host::default(), |ctx| {
            let collated = |name: &[u8]| {
                let mut expr = term(TK_COLLATE);
                expr.flags = ExprFlags::COLLATE;
                expr.literal = ExprLiteral::Token(name.into());
                list_item(expr)
            };
            let compound = Select {
                result: ExprList(vec![collated(b"RTRIM")]),
                compound_op: Some(CompoundOp::Union),
                prior: Some(Box::new(Select {
                    result: ExprList(vec![collated(b"NOCASE")]),
                    ..Select::default()
                })),
                ..Select::default()
            };
            let mut inherited = list_item(term(TK_NULL));
            inherited.reference = order_reference(1);
            let mut explicit = collated(b"RTRIM");
            explicit.reference = order_reference(1);
            let mut order = ExprList(vec![inherited, explicit]);
            converted_order_by_coll(ctx, &compound, &mut order).unwrap();
            assert_eq!(token(&order.0[0].expr), Some(&b"NOCASE"[..]));
            assert_eq!(token(&order.0[1].expr), Some(&b"RTRIM"[..]));
        });
    }
}
