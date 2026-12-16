//! Constant and truth analysis, and bytecode lowering for IN and scalar SELECTs.

use std::{mem, num::NonZeroU32, sync::Arc};

use core::global::SQLITE3_STR_BINARY;
use core::sqliteint::{
    Affinity, ConflictAction, CursorId, DbError, DbId, DbResult, Expr, ExprArguments,
    ExprDetail, ExprFlags, ExprId, ExprList, ExprLiteral, ExprOp, ExprOrigin, FrameBound,
    FunctionImplementation, InIndex, InIndexFlags, InRhsBloom, Index, IndexedColumn, IntegerParse,
    JoinType, KeyCollation, KeyField, KeyInfo, Pc, Register, ResultCode, SchemaLoadState,
    SchemaRoot, Select, SelectDest, SelectDestKind, SelectFlags, SortFlags, SourceBinding, SrcList,
    Table, TableLock, BMS, OPFLAG_TYPEOFARG, SQLITE_FUNC_CONSTANT, SQLITE_FUNC_SLOCHNG,
    SQLITE_JUMPIFNULL, XN_ROWID,
};
use core::util::{atof, dec_or_hex_to_i64};
use syntax::parse::{
    TK_AGG_COLUMN, TK_AGG_FUNCTION, TK_AND, TK_BETWEEN, TK_BLOB, TK_COLLATE, TK_COLUMN, TK_CONCAT,
    TK_DOT, TK_EQ, TK_EXISTS, TK_FLOAT, TK_FUNCTION, TK_GE, TK_GT, TK_ID, TK_IF_NULL_ROW, TK_IN,
    TK_INTEGER, TK_IS, TK_ISNOT, TK_ISNULL, TK_LE, TK_LIMIT, TK_LT, TK_NE, TK_NOT, TK_NOTNULL,
    TK_NULL, TK_OR, TK_RAISE, TK_REGISTER, TK_SELECT, TK_SELECT_COLUMN, TK_STRING, TK_TRUEFALSE,
    TK_TRUTH, TK_UMINUS, TK_UPLUS, TK_VARIABLE, TK_VECTOR,
};
use vm::{Instruction, Label, Opcode, Operand, ProgramBuilder, SubroutineSignature, P4};
use Operand::{Address, Cursor, Int, Label as Jump, Register as Reg};

use super::ast_affinity::{
    compare_affinity, vector_field_subexpr, with_binary_comparison_collation, with_expr_collation,
};
use super::emit::{ExprCodeState, ExprEmitServices, ExprEmitter};
use super::matching_aggregates::{
    clear_temp_reg_cache, expr_compare, get_temp_reg, release_temp_reg, ExprComparison,
};
use crate::spine::CompileContext;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const ZERO: Operand = Int(0);
const ONE: NonZeroU32 = NonZeroU32::MIN;
const ON: ExprFlags = ExprFlags::INNER_ON.union(ExprFlags::OUTER_ON);

/// SELECT delivery and resolved affinity are provided by the semantic compiler.
pub(crate) trait SubqueryServices: ExprEmitServices {
    fn select(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        select: &mut Select,
        dest: &mut SelectDest,
    ) -> DbResult<()>;
    fn affinity(&mut self, context: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity>;
}

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn too_wide() -> DbError {
    DbError::new(ResultCode::TOOBIG, "row value is too wide")
}

fn width(n: usize) -> DbResult<i32> {
    i32::try_from(n).map_err(|_| too_wide())
}

fn opcode(expr: &Expr) -> u8 {
    match expr.op {
        ExprOp::Token(op) => op,
        ExprOp::Column => TK_COLUMN,
        ExprOp::Register => TK_REGISTER,
        ExprOp::Raise(_) => TK_RAISE,
    }
}

fn original_op(expr: &Expr) -> u8 {
    match opcode(expr) {
        TK_REGISTER => expr.op2,
        op => op,
    }
}

fn token(expr: &Expr) -> Option<&[u8]> {
    match &expr.literal {
        ExprLiteral::Token(token) => Some(token),
        _ => None,
    }
}

fn lhs(expr: &Expr) -> DbResult<&Expr> {
    expr.left
        .as_deref()
        .ok_or_else(|| internal("missing left operand"))
}

fn rhs(expr: &Expr) -> DbResult<&Expr> {
    expr.right
        .as_deref()
        .ok_or_else(|| internal("missing right operand"))
}

fn select(expr: &Expr) -> Option<&Select> {
    match &expr.arguments {
        ExprArguments::Select(select) => Some(select),
        _ => None,
    }
}

fn list(expr: &Expr) -> Option<&ExprList> {
    match &expr.arguments {
        ExprArguments::List(list) => Some(list),
        _ => None,
    }
}

fn wrapper(expr: &Expr) -> bool {
    expr.flags.contains(ExprFlags::UNLIKELY)
        || (opcode(expr) == TK_COLLATE && expr.flags.contains(ExprFlags::SKIP))
}

fn unwrapped(mut expr: &Expr) -> &Expr {
    while wrapper(expr) {
        let next = if expr.flags.contains(ExprFlags::UNLIKELY) {
            list(expr)
                .and_then(|list| list.0.first())
                .map(|item| &item.expr)
        } else {
            expr.left.as_deref()
        };
        let Some(next) = next else { break };
        expr = next;
    }
    expr
}

fn unwrapped_mut(expr: &mut Expr) -> Option<&mut Expr> {
    if expr.flags.contains(ExprFlags::UNLIKELY) {
        let ExprArguments::List(list) = &mut expr.arguments else {
            return None;
        };
        unwrapped_mut(&mut list.0.first_mut()?.expr)
    } else if wrapper(expr) {
        unwrapped_mut(expr.left.as_deref_mut()?)
    } else {
        Some(expr)
    }
}

fn truth_token(expr: &Expr) -> Option<bool> {
    let flags = super::ast_affinity::is_true_or_false(token(expr)?);
    (flags != ExprFlags::default()).then_some(flags.contains(ExprFlags::IS_TRUE))
}

fn bare_truth(expr: &Expr) -> Option<bool> {
    if expr
        .flags
        .intersects(ExprFlags::QUOTED.union(ExprFlags::INT_VALUE))
    {
        None
    } else {
        truth_token(expr)
    }
}

pub(crate) fn expr_id_to_true_false(expr: &mut Expr) -> bool {
    if matches!(opcode(expr), TK_ID | TK_STRING) {
        if let Some(value) = bare_truth(expr) {
            expr.op = ExprOp::Token(TK_TRUEFALSE);
            expr.flags.insert(if value {
                ExprFlags::IS_TRUE
            } else {
                ExprFlags::IS_FALSE
            });
            return true;
        }
    }
    false
}

pub(crate) fn expr_truth_value(expr: &Expr) -> DbResult<bool> {
    let expr = unwrapped(expr);
    if opcode(expr) != TK_TRUEFALSE {
        return Err(internal("expected TRUE or FALSE expression"));
    }
    truth_token(expr).ok_or_else(|| internal("invalid truth literal"))
}

pub(crate) fn expr_simplified_and_or(expr: &Expr) -> DbResult<Option<&Expr>> {
    let op = opcode(expr);
    if !matches!(op, TK_AND | TK_OR) {
        return Ok(None);
    }
    let (left, right) = (lhs(expr)?, rhs(expr)?);
    let right = expr_simplified_and_or(right)?.unwrap_or(right);
    let left = expr_simplified_and_or(left)?.unwrap_or(left);
    if left.always_true() || right.always_false() {
        Ok(Some(if op == TK_AND { right } else { left }))
    } else if right.always_true() || left.always_false() {
        Ok(Some(if op == TK_AND { left } else { right }))
    } else {
        Ok(None)
    }
}

#[derive(Clone, Copy)]
enum ConstantMode {
    Ordinary,
    NotJoin,
    Table(CursorId, bool),
    Default(SchemaLoadState),
    NoIs,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Visit {
    Continue,
    Prune,
    Reject,
}

fn expr_node_is_constant_function(context: &Context<'_, '_, '_>, expr: &Expr) -> DbResult<bool> {
    let n = if expr.flags.contains(ExprFlags::TOKEN_ONLY) {
        0
    } else {
        list(expr).map_or(0, |list| list.0.len())
    };
    let n = i16::try_from(n)
        .map_err(|_| DbError::new(ResultCode::ERROR, "too many function arguments"))?;
    let name = token(expr).ok_or_else(|| internal("missing function name"))?;
    Ok(context
        .find_function(name, n, context.connection().encoding)
        .callable()
        .is_some_and(|function| {
            !matches!(
                function.implementation,
                FunctionImplementation::Aggregate { .. }
            ) && function.flags & (SQLITE_FUNC_CONSTANT | SQLITE_FUNC_SLOCHNG) != 0
        }))
}

fn expr_node_is_constant(
    context: Option<&Context<'_, '_, '_>>,
    expr: &Expr,
    mode: ConstantMode,
) -> DbResult<Visit> {
    use Visit::*;
    if matches!(mode, ConstantMode::NotJoin) && expr.flags.contains(ExprFlags::OUTER_ON) {
        return Ok(Reject);
    }
    Ok(match opcode(expr) {
        TK_FUNCTION if expr.flags.contains(ExprFlags::WIN_FUNC) || expr.is_window_function() => {
            Reject
        }
        TK_FUNCTION => {
            if matches!(mode, ConstantMode::Default(_))
                || expr.flags.contains(ExprFlags::CONST_FUNC)
            {
                Continue
            } else if let Some(context) = context {
                // The resolver only sees the function after constant analysis of its arguments.
                if list(expr)
                    .filter(|_| !expr.flags.contains(ExprFlags::TOKEN_ONLY))
                    .map_or(Ok(true), |args| list_is_const(Some(context), args, mode))?
                    && expr_node_is_constant_function(context, expr)?
                {
                    Prune
                } else {
                    Reject
                }
            } else {
                Reject
            }
        }
        TK_ID if bare_truth(expr).is_some() => Prune,
        TK_ID | TK_COLUMN | TK_AGG_FUNCTION | TK_AGG_COLUMN => {
            if (expr.flags.contains(ExprFlags::FIXED_COL) && !matches!(mode, ConstantMode::NotJoin))
                || matches!(mode, ConstantMode::Table(cursor, _) if u32::try_from(expr.table_or_register) == Ok(cursor.0))
            {
                Continue
            } else {
                Reject
            }
        }
        TK_IF_NULL_ROW | TK_REGISTER | TK_DOT | TK_RAISE | TK_SELECT_COLUMN => Reject,
        TK_SELECT | TK_EXISTS if !matches!(mode, ConstantMode::Table(_, true)) => Reject,
        TK_IS | TK_ISNOT if matches!(mode, ConstantMode::NoIs) => Reject,
        TK_VARIABLE if matches!(mode, ConstantMode::Default(SchemaLoadState::Idle)) => Reject,
        _ => Continue,
    })
}

fn leaf(expr: &Expr) -> bool {
    expr.flags
        .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
}

fn walk_children(
    expr: &Expr,
    visit: &mut impl FnMut(&Expr) -> DbResult<bool>,
    on_select: impl FnOnce(&Select) -> bool,
) -> DbResult<bool> {
    if leaf(expr) {
        return Ok(true);
    }
    if let Some(left) = &expr.left {
        if !visit(left)? {
            return Ok(false);
        }
    }
    if let Some(right) = &expr.right {
        return visit(right);
    }
    if let Some(select) = select(expr) {
        return Ok(on_select(select));
    }
    if let Some(list) = list(expr) {
        for item in &list.0 {
            if !visit(&item.expr)? {
                return Ok(false);
            }
        }
    }
    if let ExprDetail::Window(window) = &expr.detail {
        for item in window.order_by.0.iter().chain(&window.partition.0) {
            if !visit(&item.expr)? {
                return Ok(false);
            }
        }
        if let Some(filter) = &window.filter {
            if !visit(filter)? {
                return Ok(false);
            }
        }
        for bound in [&window.start, &window.end] {
            if let FrameBound::Preceding(expr) | FrameBound::Following(expr) = bound {
                if !visit(expr)? {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

fn expr_select_walk_table_constant(select: &Select) -> bool {
    !select.flags.contains(SelectFlags::CORRELATED)
}

fn expr_is_const(
    context: Option<&Context<'_, '_, '_>>,
    mut expr: &Expr,
    mode: ConstantMode,
) -> DbResult<bool> {
    loop {
        match expr_node_is_constant(context, expr, mode)? {
            Visit::Reject => return Ok(false),
            Visit::Prune => return Ok(true),
            Visit::Continue => {}
        }
        if !leaf(expr) {
            if let Some(right) = &expr.right {
                if let Some(left) = &expr.left {
                    if !expr_is_const(context, left, mode)? {
                        return Ok(false);
                    }
                }
                expr = right;
                continue;
            }
        }
        return walk_children(
            expr,
            &mut |child| expr_is_const(context, child, mode),
            |select| {
                matches!(mode, ConstantMode::Table(_, true))
                    && expr_select_walk_table_constant(select)
            },
        );
    }
}

fn list_is_const(
    context: Option<&Context<'_, '_, '_>>,
    list: &ExprList,
    mode: ConstantMode,
) -> DbResult<bool> {
    for item in &list.0 {
        if !expr_is_const(context, &item.expr, mode)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn expr_is_constant(
    context: Option<&Context<'_, '_, '_>>,
    expr: &Expr,
) -> DbResult<bool> {
    expr_is_const(context, expr, ConstantMode::Ordinary)
}

pub(crate) fn expr_is_constant_not_join(
    context: Option<&Context<'_, '_, '_>>,
    expr: &Expr,
) -> DbResult<bool> {
    expr_is_const(context, expr, ConstantMode::NotJoin)
}

pub(crate) fn expr_list_is_constant(
    context: Option<&Context<'_, '_, '_>>,
    list: &ExprList,
    no_is: bool,
) -> DbResult<bool> {
    list_is_const(
        context,
        list,
        if no_is {
            ConstantMode::NoIs
        } else {
            ConstantMode::Ordinary
        },
    )
}

pub(crate) fn expr_is_constant_or_function(
    expr: &mut Expr,
    state: SchemaLoadState,
) -> DbResult<bool> {
    fn walk(mut expr: &mut Expr, state: SchemaLoadState) -> DbResult<bool> {
        loop {
            match opcode(expr) {
                TK_ID => {
                    expr_id_to_true_false(expr);
                }
                TK_IS | TK_ISNOT => {
                    let op = opcode(expr);
                    if let Some(right) = expr.right.as_deref_mut().and_then(unwrapped_mut) {
                        if opcode(right) == TK_ID {
                            expr_id_to_true_false(right);
                        }
                        if opcode(right) == TK_TRUEFALSE {
                            expr.op2 = op;
                            expr.op = ExprOp::Token(TK_TRUTH);
                        }
                    }
                }
                TK_VARIABLE if state != SchemaLoadState::Idle => expr.op = ExprOp::Token(TK_NULL),
                _ => {}
            }
            match expr_node_is_constant(None, expr, ConstantMode::Default(state))? {
                Visit::Reject => return Ok(false),
                Visit::Prune => return Ok(true),
                Visit::Continue => {}
            }
            if opcode(expr) == TK_FUNCTION && state != SchemaLoadState::Idle {
                expr.flags.insert(ExprFlags::FROM_DDL);
            }
            if leaf(expr) {
                return Ok(true);
            }
            if let Some(left) = &mut expr.left {
                if !walk(left, state)? {
                    return Ok(false);
                }
            }
            if let Some(right) = &mut expr.right {
                expr = right;
                continue;
            }
            if let ExprArguments::List(list) = &mut expr.arguments {
                for item in &mut list.0 {
                    if !walk(&mut item.expr, state)? {
                        return Ok(false);
                    }
                }
            }
            if let ExprDetail::Window(window) = &mut expr.detail {
                for item in window.order_by.0.iter_mut().chain(&mut window.partition.0) {
                    if !walk(&mut item.expr, state)? {
                        return Ok(false);
                    }
                }
                if let Some(filter) = &mut window.filter {
                    if !walk(filter, state)? {
                        return Ok(false);
                    }
                }
                for bound in [&mut window.start, &mut window.end] {
                    if let FrameBound::Preceding(expr) | FrameBound::Following(expr) = bound {
                        if !walk(expr, state)? {
                            return Ok(false);
                        }
                    }
                }
            }
            return Ok(!matches!(expr.arguments, ExprArguments::Select(_)));
        }
    }
    walk(expr, state)
}

pub(crate) fn expr_is_table_constant(
    expr: &Expr,
    cursor: CursorId,
    allow_subquery: bool,
) -> DbResult<bool> {
    expr_is_const(None, expr, ConstantMode::Table(cursor, allow_subquery))
}

pub(crate) fn expr_is_single_table_constraint(
    expr: &Expr,
    sources: &SrcList,
    index: usize,
    allow_subquery: bool,
) -> DbResult<bool> {
    let source = sources
        .0
        .get(index)
        .ok_or_else(|| internal("invalid constraint source"))?;
    let cursor = source
        .cursor
        .ok_or_else(|| internal("constraint source has no cursor"))?;
    let outer = expr.flags.contains(ExprFlags::OUTER_ON);
    let join_origin = match expr.origin {
        ExprOrigin::Join(cursor) => Some(cursor),
        ExprOrigin::Offset(_) => None,
    };
    if source.join.contains(JoinType::LEFT_OF_RIGHT_JOIN)
        || if source.join.contains(JoinType::LEFT) {
            !outer || join_origin != Some(cursor)
        } else {
            outer
        }
    {
        return Ok(false);
    }
    if expr.flags.intersects(ON)
        && sources.0[0].join.contains(JoinType::LEFT_OF_RIGHT_JOIN)
        && sources.0[..index]
            .iter()
            .find(|source| source.cursor == join_origin)
            .is_some_and(|source| source.join.contains(JoinType::LEFT_OF_RIGHT_JOIN))
    {
        return Ok(false);
    }
    expr_is_table_constant(expr, cursor, allow_subquery)
}

pub(crate) fn expr_contains_subquery(expr: &Expr) -> bool {
    opcode(expr) == TK_SELECT_COLUMN
        || !walk_children(
            expr,
            &mut |child| Ok(!expr_contains_subquery(child)),
            |_| false,
        )
        .expect("subquery walk is infallible")
}

pub(crate) fn expr_is_integer(
    expr: &Expr,
    mut context: Option<&mut Context<'_, '_, '_>>,
    small_integer_reprepare: bool,
) -> DbResult<Option<i32>> {
    let mut expr = expr;
    let mut negate = false;
    loop {
        if let ExprLiteral::Integer(value) = expr.literal {
            if opcode(expr) == TK_INTEGER {
                if small_integer_reprepare && context.is_none() && expr.op2 != 0 {
                    return Ok(None);
                }
                return Ok(i32::try_from(value)
                    .ok()
                    .map(|value| if negate { -value } else { value }));
            }
        }
        match opcode(expr) {
            TK_UPLUS | TK_UMINUS => {
                negate ^= opcode(expr) == TK_UMINUS;
                expr = lhs(expr)?;
                context = None;
            }
            TK_VARIABLE => {
                let Some(context) = context else {
                    return Ok(None);
                };
                let param = u32::try_from(expr.column_or_variable)
                    .ok()
                    .and_then(NonZeroU32::new)
                    .ok_or_else(|| internal("invalid parameter index"))?;
                return Ok(context
                    .planning_binding(param, small_integer_reprepare)?
                    .and_then(|value| value.as_integer())
                    .and_then(|value| i32::try_from(value).ok())
                    .filter(|&value| value >= 0));
            }
            _ => return Ok(None),
        }
    }
}

fn strip_signs(mut expr: &Expr) -> DbResult<(&Expr, bool)> {
    let mut minus = false;
    while matches!(opcode(expr), TK_UPLUS | TK_UMINUS) {
        minus |= opcode(expr) == TK_UMINUS;
        expr = lhs(expr)?;
    }
    Ok((expr, minus))
}

pub(crate) fn expr_can_be_null(
    context: &mut Context<'_, '_, '_>,
    services: &dyn ExprEmitServices,
    expr: &Expr,
) -> DbResult<bool> {
    let (expr, _) = strip_signs(expr)?;
    Ok(match original_op(expr) {
        TK_INTEGER | TK_STRING | TK_FLOAT | TK_BLOB => false,
        TK_COLUMN if !expr.flags.contains(ExprFlags::CAN_BE_NULL) => {
            let ExprDetail::Table(Some(id)) = expr.detail else {
                return Ok(true);
            };
            let table = if Context::is_transient_table_id(id) {
                context.transient_table(id)?
            } else {
                let db = services.database_for_table(context, id)?;
                context.catalog_table(db, id)?
            };
            if expr.column_or_variable == XN_ROWID {
                !table.has_rowid() || (core::sqliteint::VIEW_CAN_HAVE_ROWID && table.is_view())
            } else {
                usize::try_from(expr.column_or_variable)
                    .ok()
                    .and_then(|i| table.columns.get(i))
                    .is_none_or(|column| column.not_null == ConflictAction::None)
            }
        }
        _ => true,
    })
}

pub(crate) fn expr_needs_no_affinity_change(expr: &Expr, affinity: Affinity) -> DbResult<bool> {
    if affinity == Affinity::Blob {
        return Ok(true);
    }
    let (expr, minus) = strip_signs(expr)?;
    Ok(match original_op(expr) {
        TK_INTEGER | TK_FLOAT => affinity.is_numeric(),
        TK_STRING => !minus && affinity == Affinity::Text,
        TK_BLOB => !minus,
        TK_COLUMN => affinity.is_numeric() && expr.column_or_variable < 0,
        _ => false,
    })
}

const ROWID_ALIASES: [&[u8]; 3] = [b"_ROWID_", b"ROWID", b"OID"];

pub(crate) fn is_rowid(name: &[u8]) -> bool {
    ROWID_ALIASES
        .iter()
        .any(|alias| alias.eq_ignore_ascii_case(name))
}

pub(crate) fn rowid_alias(table: &Table) -> Option<&'static [u8]> {
    if !table.visible_rowid() {
        return None;
    }
    ROWID_ALIASES.into_iter().find(|alias| {
        !table
            .columns
            .iter()
            .any(|column| column.name.eq_ignore_ascii_case(alias))
    })
}

const GBOP_GROUPBY: u8 = 0x01;
const GBOP_INEXACT: u8 = 0x02;
const GBOP_NOAFF: u8 = 0x04;
const GBOP_TEXT: u8 = 0x08;

struct CompareKey {
    name: Box<[u8]>,
    binary: bool,
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy.into_boxed_slice())
}

fn resolved_comparison_is_binary(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    left: &Expr,
    right: &Expr,
) -> DbResult<bool> {
    let mut comparison = Expr::new(ExprOp::Token(TK_EQ), left.origin);
    comparison.left = Some(Box::new(services.duplicate_expr(left)?));
    comparison.right = Some(Box::new(services.duplicate_expr(right)?));
    context.with_comparison_collation(&comparison, |collation| Ok(collation.is_builtin_binary))
}

fn compare_key(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    left: &Expr,
    right: &Expr,
) -> DbResult<Option<CompareKey>> {
    let name = with_binary_comparison_collation(context, Some(left), Some(right), |seq| {
        copy_bytes(seq.name)
    })?;
    let Some(name) = name else {
        return Ok(None);
    };
    Ok(Some(CompareKey {
        binary: name.eq_ignore_ascii_case(SQLITE3_STR_BINARY)
            && resolved_comparison_is_binary(context, services, left, right)?,
        name,
    }))
}

fn compare_in_scan(context: &mut Context<'_, '_, '_>, left: &Expr, right: &Expr) -> DbResult<P4> {
    with_binary_comparison_collation(context, Some(left), Some(right), |seq| {
        Ok(P4::Collation {
            name: Arc::from(copy_bytes(seq.name)?),
            encoding: seq.encoding,
        })
    })
    .map(|collation| collation.unwrap_or(P4::None))
}

fn expr_is_binary_group_by_term(
    context: &mut Context<'_, '_, '_>,
    expr: &Expr,
    group_by: &ExprList,
) -> DbResult<bool> {
    for item in &group_by.0 {
        if expr_compare(None, Some(expr), Some(&item.expr), None)? == ExprComparison::Different {
            continue;
        }
        let collation = with_expr_collation(context, &item.expr, |seq| {
            Ok(seq.map(|seq| {
                (seq.name.eq_ignore_ascii_case(SQLITE3_STR_BINARY), seq.encoding)
            }))
        })?;
        let resolved_encoding = match collation {
            Some((true, encoding)) => Some(encoding),
            Some((false, _)) => continue,
            None => None,
        };
        if context.binary_collation_is_builtin(resolved_encoding)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn expr_scan_operand(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
    group_by: &ExprList,
) -> DbResult<u8> {
    let affinity = services.affinity(context, expr)?;
    let mut mask = if affinity == Affinity::Text {
        GBOP_TEXT
    } else {
        0
    };
    if expr_is_binary_group_by_term(context, expr, group_by)? {
        mask |= GBOP_GROUPBY;
        if affinity == Affinity::None {
            mask |= GBOP_NOAFF;
        }
        if affinity != Affinity::Text && opcode(expr) != TK_CONCAT {
            mask |= GBOP_INEXACT;
        }
    }
    Ok(mask)
}

fn expr_group_by_operand_unsafe(
    expr: &Expr,
    mut scan: impl FnMut(&Expr) -> DbResult<u8>,
) -> DbResult<bool> {
    let op = opcode(expr);
    let mut mask = 0;
    for operand in [&expr.left, &expr.right].into_iter().flatten() {
        mask |= scan(operand)?;
    }
    if let Some(list) = list(expr) {
        for item in &list.0 {
            let mut item_mask = scan(&item.expr)?;
            if op == TK_IN && item_mask & GBOP_INEXACT != 0 {
                item_mask |= GBOP_NOAFF;
            }
            mask |= item_mask;
        }
    }
    if mask & GBOP_GROUPBY == 0 {
        return Ok(false);
    }
    Ok(match op {
        TK_EQ | TK_NE | TK_LT | TK_LE | TK_GT | TK_GE | TK_IS | TK_ISNOT | TK_IN | TK_BETWEEN => {
            mask & (GBOP_NOAFF | GBOP_TEXT) == GBOP_NOAFF | GBOP_TEXT
        }
        TK_ISNULL | TK_NOTNULL | TK_AND | TK_OR | TK_NOT => false,
        _ => mask & GBOP_INEXACT != 0,
    })
}

fn expr_node_is_constant_or_group_by(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
    group_by: &ExprList,
) -> DbResult<bool> {
    if expr_is_binary_group_by_term(context, expr, group_by)? {
        return Ok(true);
    }
    if select(expr).is_some()
        || expr_group_by_operand_unsafe(expr, |operand| {
            expr_scan_operand(context, services, operand, group_by)
        })?
    {
        return Ok(false);
    }
    // Resolved CONST_FUNC nodes already carry the function classification. For
    // unmarked calls, analyze arguments with this same GROUP BY policy first.
    if opcode(expr) == TK_FUNCTION && !expr.flags.contains(ExprFlags::CONST_FUNC) {
        if expr.flags.contains(ExprFlags::WIN_FUNC) || expr.is_window_function() {
            return Ok(false);
        }
        if !expr.flags.contains(ExprFlags::TOKEN_ONLY) {
            if let Some(list) = list(expr) {
                for item in &list.0 {
                    if !expr_node_is_constant_or_group_by(context, services, &item.expr, group_by)?
                    {
                        return Ok(false);
                    }
                }
            }
        }
        return expr_node_is_constant_function(context, expr);
    }
    match expr_node_is_constant(None, expr, ConstantMode::Ordinary)? {
        Visit::Reject => Ok(false),
        Visit::Prune => Ok(true),
        Visit::Continue => walk_children(
            expr,
            &mut |child| expr_node_is_constant_or_group_by(context, services, child, group_by),
            |_| false,
        ),
    }
}

pub(crate) fn expr_is_constant_or_group_by(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
    group_by: &ExprList,
) -> DbResult<bool> {
    if context.with_parse(|parse| Ok(parse.errors != 0))? {
        return Ok(false);
    }
    expr_node_is_constant_or_group_by(context, services, expr, group_by)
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

fn op(context: &mut Context<'_, '_, '_>, opcode: Opcode, args: [Operand; 3]) -> DbResult<Pc> {
    emit(context, opcode, args, P4::None, 0)
}

fn label(context: &mut Context<'_, '_, '_>) -> DbResult<Label> {
    context.with_vdbe(|vdbe| vdbe.new_label())
}

fn goto(context: &mut Context<'_, '_, '_>, destination: Operand) -> DbResult<()> {
    op(context, Opcode::Goto, [ZERO, destination, ZERO]).map(|_| ())
}

fn allocate(context: &mut Context<'_, '_, '_>, count: usize) -> DbResult<Register> {
    context.alloc_registers(
        NonZeroU32::new(width(count)? as u32).ok_or_else(|| internal("empty register range"))?,
    )
}

fn at(base: Register, index: usize) -> DbResult<Register> {
    base.0
        .checked_add(width(index)? as u32)
        .filter(|n| *n <= i32::MAX as u32)
        .map(Register)
        .ok_or_else(too_wide)
}

fn use_temp(context: &mut Context<'_, '_, '_>) -> DbResult<Register> {
    context.with_parse(get_temp_reg)
}

fn release(context: &mut Context<'_, '_, '_>, temp: Option<Register>) -> DbResult<()> {
    if let Some(temp) = temp {
        context.with_parse(|parse| {
            release_temp_reg(parse, temp);
            Ok(())
        })?;
    }
    Ok(())
}

pub(crate) fn expr_eval_rhs_first(left: &Expr, right: &Expr) -> bool {
    left.flags.contains(ExprFlags::SUBQUERY) && !right.flags.contains(ExprFlags::SUBQUERY)
}

pub(crate) fn code_real(
    code: &mut ProgramBuilder,
    text: &[u8],
    negate: bool,
    dest: Register,
) -> DbResult<Pc> {
    let (number, _) = atof(text);
    code.emit_real(if negate { -number } else { number }, dest)
}

fn emit_integer(code: &mut ProgramBuilder, value: i64, target: Register) -> DbResult<Pc> {
    if let Ok(value) = i32::try_from(value) {
        code.emit(Instruction {
            opcode: Opcode::Integer,
            p1: Int(value),
            p2: Reg(target),
            p3: ZERO,
            p4: P4::None,
            p5: 0,
        })
    } else {
        code.emit_int64(value, target)
    }
}

pub(crate) fn code_integer(
    context: &mut Context<'_, '_, '_>,
    expr: &Expr,
    negate: bool,
    dest: Register,
) -> DbResult<Pc> {
    if let ExprLiteral::Integer(value) = expr.literal {
        let value = i32::try_from(value).map_err(|_| internal("invalid inline integer"))?;
        return context.with_vdbe(|vdbe| {
            emit_integer(
                vdbe.code(),
                i64::from(if negate { -value } else { value }),
                dest,
            )
        });
    }
    let text = token(expr).ok_or_else(|| internal("missing integer token"))?;
    let value = match dec_or_hex_to_i64(text) {
        IntegerParse::Exact(value) if !negate => value,
        IntegerParse::Exact(value) if value != i64::MIN => -value,
        IntegerParse::PositiveTwoTo63 if negate => i64::MIN,
        IntegerParse::Overflow(_) | IntegerParse::PositiveTwoTo63 | IntegerParse::Exact(_) => {
            if text.get(..2).is_some_and(|p| p.eq_ignore_ascii_case(b"0x")) {
                return context.with_diagnostics(|_, diagnostic| {
                    diagnostic.record_error_byte_offset(None);
                    diagnostic.record_error_offset_of_expr(expr);
                    let mut message = Vec::new();
                    let prefix: &[u8] = if negate {
                        b"hex literal too big: -"
                    } else {
                        b"hex literal too big: "
                    };
                    message.try_reserve_exact(
                        prefix.len().checked_add(text.len()).ok_or_else(too_wide)?,
                    )?;
                    message.extend_from_slice(prefix);
                    message.extend_from_slice(text);
                    Err(DbError::from_bytes(ResultCode::ERROR, message))
                });
            }
            return context.with_vdbe(|vdbe| code_real(vdbe.code(), text, negate, dest));
        }
        _ => return Err(internal("invalid integer token")),
    };
    context.with_vdbe(|vdbe| emit_integer(vdbe.code(), value, dest))
}

fn vector_fields(expr: &Expr) -> DbResult<Option<&ExprList>> {
    Ok(match original_op(expr) {
        TK_VECTOR => Some(list(expr).ok_or_else(|| internal("missing row value fields"))?),
        TK_SELECT => Some(
            &select(expr)
                .ok_or_else(|| internal("missing SELECT body"))?
                .result,
        ),
        _ => None,
    })
}

fn vector_width(expr: &Expr) -> DbResult<usize> {
    Ok(vector_fields(expr)?.map_or(1, |fields| fields.0.len()))
}

fn vector_field(expr: &Expr, index: usize) -> DbResult<&Expr> {
    if let Some(fields) = vector_fields(expr)? {
        fields
            .0
            .get(index)
            .map(|item| &item.expr)
            .ok_or_else(|| internal("row value field out of range"))
    } else if index == 0 {
        Ok(expr)
    } else {
        Err(internal("scalar value has more than one field"))
    }
}

fn collation_field(expr: &Expr, index: usize) -> DbResult<&Expr> {
    if opcode(expr) == TK_SELECT {
        Ok(expr)
    } else {
        vector_field(expr, index)
    }
}

pub(crate) fn subselect_error(actual: usize, expected: usize) -> DbError {
    DbError::new(
        ResultCode::ERROR,
        format!("sub-select returns {actual} columns - expected {expected}"),
    )
}

pub(crate) fn vector_error_msg(expr: &Expr) -> DbError {
    if let Some(select) = select(expr) {
        subselect_error(select.result.0.len(), 1)
    } else {
        DbError::new(ResultCode::ERROR, "row value misused")
    }
}

pub(crate) fn expr_check_in(expr: &Expr) -> DbResult<usize> {
    if opcode(expr) != TK_IN {
        return Err(internal("expected IN expression"));
    }
    let left = lhs(expr)?;
    let n = vector_width(left)?;
    if let Some(select) = select(expr) {
        if n != select.result.0.len() {
            return Err(subselect_error(select.result.0.len(), n));
        }
        if n == 0 {
            return Err(vector_error_msg(left));
        }
    } else if n != 1 {
        return Err(vector_error_msg(left));
    }
    Ok(n)
}

pub(crate) fn expr_in_affinity(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
) -> DbResult<Arc<[Affinity]>> {
    let n = expr_check_in(expr)?;
    let left = lhs(expr)?;
    let mut affinities = Vec::new();
    affinities.try_reserve_exact(n)?;
    for i in 0..n {
        let mut affinity = services.affinity(context, vector_field(left, i)?)?;
        if let Some(select) = select(expr) {
            affinity = compare_affinity(
                affinity,
                services.affinity(context, &select.result.0[i].expr)?,
            );
        }
        affinities.push(if affinity == Affinity::Real {
            Affinity::Numeric
        } else {
            affinity
        });
    }
    Ok(Arc::from(affinities))
}

pub(crate) fn in_rhs_is_constant(
    context: Option<&Context<'_, '_, '_>>,
    expr: &Expr,
) -> DbResult<bool> {
    if select(expr).is_some() {
        return Err(internal("expected IN expression list"));
    }
    list(expr).map_or(Ok(true), |list| expr_list_is_constant(context, list, false))
}

fn is_candidate_for_in_opt(expr: &Expr) -> Option<(&Select, &core::sqliteint::SrcItem)> {
    let select = select(expr)?;
    if expr.flags.contains(ExprFlags::VAR_SELECT)
        || select
            .flags
            .intersects(SelectFlags::AGGREGATE.union(SelectFlags::CORRELATED))
        || select.prior.is_some()
        || select.limit.is_some()
        || select.predicate.is_some()
        || !select.group_by.0.is_empty()
    {
        return None;
    }
    let [source] = select.source.0.as_slice() else {
        return None;
    };
    if matches!(source.binding, SourceBinding::Subquery(_)) {
        return None;
    }
    let cursor = source.cursor?;
    if select.result.0.iter().all(|item| {
        opcode(&item.expr) == TK_COLUMN
            && u32::try_from(item.expr.table_or_register) == Ok(cursor.0)
    }) {
        Some((select, source))
    } else {
        None
    }
}

fn index_mapping(
    index: &Index,
    columns: &[IndexedColumn],
    keys: &[Option<CompareKey>],
    unique: bool,
) -> DbResult<Option<Vec<usize>>> {
    let n = columns.len();
    if index.columns.len() < n
        || index.columns.len() >= (BMS - 1) as usize
        || index.predicate.is_some()
        || (unique
            && (usize::from(index.key_columns) > n
                || (index.columns.len() > n && !index.is_unique())))
    {
        return Ok(None);
    }
    let mut used = 0u64;
    let mut map = Vec::new();
    map.try_reserve_exact(n)?;
    for (column, key) in columns.iter().zip(keys) {
        let Some(slot) = index.columns[..n]
            .iter()
            .enumerate()
            .position(|(slot, indexed)| {
                indexed == column
                    && match index.collations.get(slot) {
                        Some(KeyCollation::IntrinsicBinary) => {
                            key.as_ref().is_none_or(|key| key.binary)
                        }
                        Some(KeyCollation::Named(name)) => key
                            .as_ref()
                            .is_some_and(|key| name.eq_ignore_ascii_case(&key.name)),
                        None => false,
                    }
            })
        else {
            return Ok(None);
        };
        let bit = 1u64 << slot;
        if used & bit != 0 {
            return Ok(None);
        }
        used |= bit;
        map.push(slot);
    }
    Ok(Some(map))
}

fn set_has_null_flag(
    context: &mut Context<'_, '_, '_>,
    cursor: CursorId,
    flag: Register,
    descending: bool,
) -> DbResult<()> {
    let end = label(context)?;
    op(context, Opcode::Integer, [ZERO, Reg(flag), ZERO])?;
    op(
        context,
        if descending {
            Opcode::Last
        } else {
            Opcode::Rewind
        },
        [Cursor(cursor), Jump(end), ZERO],
    )?;
    emit(
        context,
        Opcode::Column,
        [Cursor(cursor), ZERO, Reg(flag)],
        P4::None,
        OPFLAG_TYPEOFARG.into(),
    )?;
    context.resolve_label(end)
}

#[derive(Clone, Copy)]
pub(crate) struct Subroutine {
    entry: Pc,
    ret: Register,
}

#[derive(Clone, Copy)]
pub(crate) enum SubqueryOutput {
    Scalar(Register),
    In(CursorId),
}

// Before lowering, these opcodes have no cursor or result register. Use that
// slot for the AST occurrence; split SELECTs use the negative slot range.
pub(crate) fn occurrence(expr: &Expr) -> Option<i32> {
    (matches!(opcode(expr), TK_SELECT | TK_EXISTS | TK_IN)
        && !expr.flags.contains(ExprFlags::SUBROUTINE)
        && expr.table_or_register != 0)
        .then_some(expr.table_or_register)
}

pub(crate) fn assign_occurrence(expr: &mut Expr, id: ExprId) -> DbResult<()> {
    expr.table_or_register = i32::try_from(u64::from(id.0) + 1)
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many subquery occurrences"))?;
    Ok(())
}

fn remember_subroutine(
    context: &mut Context<'_, '_, '_>,
    expr: &Expr,
    sub: Subroutine,
    output: SubqueryOutput,
) -> DbResult<()> {
    if let Some(id) = occurrence(expr) {
        let routines = context.subquery_routines();
        if !routines.contains_key(&id) {
            routines.try_reserve(1)?;
            routines.insert(id, (sub, output));
        }
    }
    Ok(())
}

fn begin_subroutine(context: &mut Context<'_, '_, '_>) -> DbResult<(Pc, Subroutine)> {
    let ret = context.alloc_registers(ONE)?;
    let begin = op(context, Opcode::BeginSubrtn, [ZERO, Reg(ret), ZERO])?;
    let entry = context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?;
    Ok((begin, Subroutine { entry, ret }))
}

fn end_subroutine(context: &mut Context<'_, '_, '_>, sub: Subroutine) -> DbResult<()> {
    op(
        context,
        Opcode::Return,
        [Reg(sub.ret), Address(sub.entry), Int(1)],
    )?;
    context.with_parse(|parse| {
        clear_temp_reg_cache(parse);
        Ok(())
    })
}

fn gosub(context: &mut Context<'_, '_, '_>, sub: Subroutine) -> DbResult<()> {
    op(
        context,
        Opcode::Gosub,
        [Reg(sub.ret), Address(sub.entry), ZERO],
    )
    .map(|_| ())
}

fn explain(
    context: &mut Context<'_, '_, '_>,
    push: bool,
    detail: &[u8],
    suffix: &[u8],
) -> DbResult<bool> {
    if context.explain_mode() != 2 {
        return Ok(false);
    }
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(
        detail
            .len()
            .checked_add(suffix.len())
            .ok_or_else(too_wide)?,
    )?;
    bytes.extend_from_slice(detail);
    bytes.extend_from_slice(suffix);
    context.with_vdbe(|vdbe| {
        vdbe.explain(push, false, Arc::from(bytes))
            .map(|pc| pc.is_some())
    })
}

fn explain_subquery(
    context: &mut Context<'_, '_, '_>,
    push: bool,
    prefix: &[u8],
    select: &Select,
) -> DbResult<bool> {
    if context.explain_mode() != 2 {
        return Ok(false);
    }
    explain(
        context,
        push,
        prefix,
        select.id.map_or(0, |id| id.0).to_string().as_bytes(),
    )
}

fn finish_explain(context: &mut Context<'_, '_, '_>, pushed: bool) -> DbResult<()> {
    if pushed {
        context.with_vdbe(|vdbe| vdbe.explain_pop())?;
    }
    Ok(())
}

fn find_compatible_in_rhs_subrtn(
    context: &mut Context<'_, '_, '_>,
    expr: &Expr,
    id: Option<i32>,
    affinities: &[Affinity],
) -> DbResult<Option<(CursorId, Subroutine)>> {
    if let Some((sub, SubqueryOutput::In(cursor))) =
        occurrence(expr).and_then(|id| context.subquery_routines().get(&id).copied())
    {
        return Ok(Some((cursor, sub)));
    }
    if let Some((cursor, entry, ret)) = expr.in_rhs_subroutine() {
        return Ok(Some((cursor, Subroutine { entry, ret })));
    }
    let Some(id) = id else { return Ok(None) };
    let mask = 1u8 << (id & 7);
    if context.with_parse(|parse| Ok(parse.subroutine_signature & mask == 0))? {
        return Ok(None);
    }
    context.with_vdbe(|vdbe| {
        let code = vdbe.code();
        for pc in 1..code.next_pc().0.saturating_sub(1) {
            let insn = code.instruction_mut(Pc(pc))?;
            if let P4::Subroutine(signature) = &insn.p4 {
                if insn.opcode == Opcode::BeginSubrtn
                    && signature.complete
                    && signature.select_id == id
                    && signature.affinities.as_ref() == affinities
                {
                    return Ok(Some((
                        signature.cursor,
                        Subroutine {
                            entry: signature.entry,
                            ret: signature.return_register,
                        },
                    )));
                }
            }
        }
        Ok(None)
    })
}

fn subroutine_bloom(
    context: &mut Context<'_, '_, '_>,
    sub: Subroutine,
) -> DbResult<Option<Register>> {
    context.with_vdbe(|vdbe| {
        let op = vdbe.code().instruction_mut(sub.entry)?;
        if op.opcode != Opcode::Once {
            return Err(internal(
                "IN materialization subroutine does not start with Once",
            ));
        }
        if op.p3 == ZERO {
            Ok(None)
        } else {
            op.p3.as_register().map(Some)
        }
    })
}

fn select_dest(kind: SelectDestKind, parameter: i32) -> SelectDest {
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

fn duplicate_select(services: &mut dyn SubqueryServices, expr: &Expr) -> DbResult<Box<Select>> {
    let ExprArguments::Select(select) = services.duplicate_expr(expr)?.arguments else {
        return Err(internal("duplicate expression lost SELECT body"));
    };
    Ok(select)
}

pub(crate) fn code_rhs_of_in(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
    cursor: CursorId,
    bloom: InRhsBloom,
    state: &mut ExprCodeState,
) -> DbResult<Option<Register>> {
    let n = expr_check_in(expr)?;
    let left = lhs(expr)?;
    let query = select(expr);
    let reusable = !state.has_self_table()
        && !expr.flags.contains(ExprFlags::VAR_SELECT)
        && match query {
            Some(select) => !select.flags.contains(SelectFlags::CORRELATED),
            None => in_rhs_is_constant(Some(context), expr)?,
        };
    let affinity = expr_in_affinity(context, services, expr)?;
    let signature_id = query
        .filter(|select| !select.flags.contains(SelectFlags::ALL))
        .and_then(|select| select.id)
        .map(|id| id.0 as i32);
    if reusable {
        if let Some((original, sub)) =
            find_compatible_in_rhs_subrtn(context, expr, signature_id, &affinity)?
        {
            if cursor == original {
                return Err(internal("cannot duplicate an IN cursor onto itself"));
            }
            let end = label(context)?;
            op(context, Opcode::Once, [ZERO, Jump(end), ZERO])?;
            if let Some(query) = query {
                explain_subquery(context, false, b"REUSE LIST SUBQUERY ", query)?;
            }
            gosub(context, sub)?;
            op(
                context,
                Opcode::OpenDup,
                [Cursor(cursor), Cursor(original), ZERO],
            )?;
            context.resolve_label(end)?;
            remember_subroutine(context, expr, sub, SubqueryOutput::In(original))?;
            return subroutine_bloom(context, sub);
        }
    }

    let routine = if reusable {
        let (begin, sub) = begin_subroutine(context)?;
        let end = label(context)?;
        op(context, Opcode::Once, [ZERO, Jump(end), ZERO])?;
        Some((begin, sub, end))
    } else {
        None
    };
    let mut fields = Vec::new();
    fields.try_reserve_exact(n.checked_add(1).ok_or_else(too_wide)?)?;
    let mut all_binary = true;
    if let Some(query) = query {
        for (i, item) in query.result.0.iter().enumerate() {
            let key = compare_key(
                context,
                services,
                collation_field(left, i)?,
                &item.expr,
            )?;
            all_binary &= key.as_ref().is_none_or(|key| key.binary);
            fields.push(KeyField {
                collation: match key {
                    Some(key) => KeyCollation::Named(copy_bytes(&key.name)?),
                    None => KeyCollation::IntrinsicBinary,
                },
                sort: SortFlags::default(),
            });
        }
    } else {
        fields.push(with_expr_collation(context, left, |seq| {
            let collation = match seq {
                Some(collation) => KeyCollation::Named(copy_bytes(collation.name)?),
                None => KeyCollation::IntrinsicBinary,
            };
            Ok(KeyField {
                collation,
                sort: SortFlags::default(),
            })
        })?);
    }
    fields.push(KeyField {
        collation: KeyCollation::IntrinsicBinary,
        sort: SortFlags::default(),
    });
    let key = KeyInfo::Index {
        encoding: context.connection().encoding,
        key_fields: u16::try_from(n).map_err(|_| too_wide())?,
        fields,
    };
    emit(
        context,
        Opcode::OpenEphemeral,
        [Cursor(cursor), Int(width(n)?), ZERO],
        P4::KeyInfo(Arc::new(key)),
        0,
    )?;

    let mut bloom_reg = None;
    if let Some(query) = query {
        let mut copy = duplicate_select(services, expr)?;
        copy.limit_register = None;
        copy.offset_register = None;
        let mut dest = select_dest(SelectDestKind::Set, Cursor(cursor).as_i32()?);
        dest.affinities.try_reserve_exact(n)?;
        dest.affinities.extend_from_slice(&affinity);
        let filter = if bloom.allows_select_filter(
            routine.is_some(),
            context.connection().disabled_optimizations,
            all_binary,
        ) {
            let reg = context.alloc_registers(ONE)?;
            let blob = op(context, Opcode::Blob, [Int(10_000), Reg(reg), ZERO])?;
            dest.second_parameter = Reg(reg).as_i32()?;
            Some(blob)
        } else {
            None
        };
        let pushed = explain_subquery(
            context,
            true,
            if reusable {
                b"LIST SUBQUERY "
            } else {
                b"CORRELATED LIST SUBQUERY "
            },
            query,
        )?;
        let result = services.select(context, &mut copy, &mut dest);
        let explain = finish_explain(context, pushed);
        result?;
        explain?;
        if let Some(blob) = filter {
            if dest.second_parameter != 0 {
                bloom_reg = Some(Int(dest.second_parameter).as_register()?);
            } else {
                context.with_vdbe(|vdbe| vdbe.code().change_p1(blob, Int(10)))?;
            }
        }
    } else if let Some(list) = list(expr) {
        let value = use_temp(context)?;
        let record = use_temp(context)?;
        let affinity: Arc<[Affinity]> = if affinity[0] == Affinity::None {
            Arc::from([Affinity::Blob])
        } else {
            Arc::clone(&affinity)
        };
        for item in &list.0 {
            ExprEmitter::new(context, services)
                .with_code_state(state, |emitter| emitter.expr_code(Some(&item.expr), value))?;
            emit(
                context,
                Opcode::MakeRecord,
                [Reg(value), Int(1), Reg(record)],
                P4::Affinities(Arc::clone(&affinity)),
                0,
            )?;
            emit(
                context,
                Opcode::IdxInsert,
                [Cursor(cursor), Reg(record), Reg(value)],
                P4::Int32(1),
                0,
            )?;
        }
        release(context, Some(value))?;
        release(context, Some(record))?;
    }
    if let Some((begin, sub, end)) = routine {
        op(context, Opcode::NullRow, [Cursor(cursor), ZERO, ZERO])?;
        context.resolve_label(end)?;
        end_subroutine(context, sub)?;
        if let Some(reg) = bloom_reg {
            context.with_vdbe(|vdbe| vdbe.code().change_p3(sub.entry, Reg(reg)))?;
        }
        if let Some(id) = signature_id {
            let signature = SubroutineSignature {
                select_id: id,
                affinities: affinity,
                cursor,
                return_register: sub.ret,
                entry: sub.entry,
                complete: true,
            };
            context.with_vdbe(|vdbe| {
                vdbe.code()
                    .change_p4(Some(begin), P4::Subroutine(Arc::new(signature)))
            })?;
            context.with_parse(|parse| {
                parse.subroutine_signature |= 1u8 << (id & 7);
                Ok(())
            })?;
        }
        remember_subroutine(context, expr, sub, SubqueryOutput::In(cursor))?;
    }
    Ok(bloom_reg)
}

pub(crate) struct InLookup {
    pub kind: InIndex,
    pub cursor: Option<CursorId>,
    pub columns: Vec<usize>,
    pub rhs_has_null: Option<Register>,
    bloom: Option<Register>,
}

fn root_operand(root: SchemaRoot) -> DbResult<Operand> {
    match root {
        SchemaRoot::Page(root) => Ok(Int(
            i32::try_from(root).map_err(|_| internal("database root out of range"))?
        )),
        _ => Err(internal("IN index has no database root")),
    }
}

fn lock_table(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    root: SchemaRoot,
    name: &[u8],
) -> DbResult<()> {
    context.code_verify_schema(db)?;
    let shared = context.catalog_schema(db)?.shared_cache;
    context.with_vdbe(|vdbe| {
        vdbe.code().uses_btree(db, shared);
        Ok(())
    })?;
    if shared && db != DbId::TEMP {
        let SchemaRoot::Page(root_page) = root else {
            return Err(internal("IN table has no database root"));
        };
        context.with_parse(|parse| {
            if !parse
                .table_locks
                .iter()
                .any(|lock| lock.db == db && lock.root_page == root_page)
            {
                parse.table_locks.try_reserve(1)?;
                parse.table_locks.push(TableLock {
                    db,
                    root_page,
                    name: copy_bytes(name)?,
                    write: false,
                });
            }
            Ok(())
        })?;
    }
    Ok(())
}

fn explain_index(context: &mut Context<'_, '_, '_>, prefix: &[u8], name: &[u8]) -> DbResult<()> {
    if context.explain_mode() == 2 {
        let mut detail = Vec::new();
        let suffix = b" FOR IN-OPERATOR";
        detail.try_reserve_exact(
            prefix
                .len()
                .checked_add(name.len())
                .and_then(|n| n.checked_add(suffix.len()))
                .ok_or_else(too_wide)?,
        )?;
        detail.extend_from_slice(prefix);
        detail.extend_from_slice(name);
        explain(context, false, &detail, suffix)?;
    }
    Ok(())
}

fn existing_in_index(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
    flags: InIndexFlags,
    need_null: bool,
) -> DbResult<Option<InLookup>> {
    let Some((query, source)) = is_candidate_for_in_opt(expr) else {
        return Ok(None);
    };
    let Some(table_id) = source.table else {
        return Ok(None);
    };
    if Context::is_transient_table_id(table_id) {
        return Ok(None);
    }
    let db = services.database_for_table(context, table_id)?;
    let table = context.catalog_table_owned(db, table_id)?;
    if table.is_view || table.is_virtual {
        return Ok(None);
    }
    lock_table(context, db, table.root, &table.name)?;
    let n = query.result.0.len();
    if table.has_rowid() && n == 1 && query.result.0[0].expr.column_or_variable == XN_ROWID {
        let cursor = context.alloc_cursors(ONE)?;
        let end = label(context)?;
        op(context, Opcode::Once, [ZERO, Jump(end), ZERO])?;
        emit(
            context,
            Opcode::OpenRead,
            [
                Cursor(cursor),
                root_operand(table.root)?,
                Operand::Database(db),
            ],
            P4::Int32(i32::from(table.non_virtual_columns)),
            0,
        )?;
        explain_index(context, b"USING ROWID SEARCH ON TABLE ", &table.name)?;
        context.resolve_label(end)?;
        return Ok(Some(InLookup {
            kind: InIndex::Rowid,
            cursor: Some(cursor),
            columns: identity(n)?,
            rhs_has_null: None,
            bloom: None,
        }));
    }
    if n >= (BMS - 1) as usize || table.indexes.is_empty() {
        return Ok(None);
    }
    let left = lhs(expr)?;
    let mut columns = Vec::new();
    columns.try_reserve_exact(n)?;
    for (i, item) in query.result.0.iter().enumerate() {
        let col = item.expr.column_or_variable;
        let (column, idx_aff) = if col == XN_ROWID {
            (IndexedColumn::Rowid, Affinity::Integer)
        } else {
            let col = u16::try_from(col).map_err(|_| internal("invalid IN SELECT column"))?;
            let affinity = table
                .columns
                .get(usize::from(col))
                .ok_or_else(|| internal("IN SELECT column out of range"))?
                .affinity;
            (IndexedColumn::Column(col), affinity)
        };
        let compare =
            compare_affinity(services.affinity(context, vector_field(left, i)?)?, idx_aff);
        if !matches!(compare, Affinity::Blob | Affinity::Text) && !idx_aff.is_numeric() {
            return Ok(None);
        }
        columns.push(column);
    }
    let mut keys = Vec::new();
    keys.try_reserve_exact(n)?;
    for (i, item) in query.result.0.iter().enumerate() {
        keys.push(compare_key(
            context,
            services,
            collation_field(left, i)?,
            &item.expr,
        )?);
    }
    for id in table.indexes {
        let index = context.catalog_index_owned(db, id)?;
        let Some(columns) =
            index_mapping(&index, &columns, &keys, flags.contains(InIndexFlags::LOOP))?
        else {
            continue;
        };
        let descending = index
            .sort_orders
            .first()
            .ok_or_else(|| internal("IN index has no sort order"))?
            .contains(SortFlags::DESC);
        let end = label(context)?;
        let cursor = context.alloc_cursors(ONE)?;
        let key = context.catalog_index_key_info(db, id)?;
        op(context, Opcode::Once, [ZERO, Jump(end), ZERO])?;
        explain_index(context, b"USING INDEX ", &index.name)?;
        emit(
            context,
            Opcode::OpenRead,
            [
                Cursor(cursor),
                root_operand(index.root)?,
                Operand::Database(db),
            ],
            P4::KeyInfo(key),
            0,
        )?;
        let rhs_has_null = if need_null {
            let flag = context.alloc_registers(ONE)?;
            if n == 1 {
                set_has_null_flag(context, cursor, flag, descending)?;
            }
            Some(flag)
        } else {
            None
        };
        context.resolve_label(end)?;
        return Ok(Some(InLookup {
            kind: if descending {
                InIndex::Descending
            } else {
                InIndex::Ascending
            },
            cursor: Some(cursor),
            columns,
            rhs_has_null,
            bloom: None,
        }));
    }
    Ok(None)
}

fn identity(n: usize) -> DbResult<Vec<usize>> {
    let mut map = Vec::new();
    map.try_reserve_exact(n)?;
    map.extend(0..n);
    Ok(map)
}

pub(crate) fn find_in_index(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
    flags: InIndexFlags,
    need_null: bool,
    state: &mut ExprCodeState,
) -> DbResult<InLookup> {
    let n = expr_check_in(expr)?;
    let looping = flags.contains(InIndexFlags::LOOP);
    if looping == flags.contains(InIndexFlags::MEMBERSHIP) {
        return Err(internal("expected exactly one IN lookup mode"));
    }
    let query = select(expr);
    let mut track_null = need_null && !looping;
    if track_null {
        if let Some(query) = query {
            track_null = false;
            for item in &query.result.0 {
                if expr_can_be_null(context, services, &item.expr)? {
                    track_null = true;
                    break;
                }
            }
        }
    }
    if context.with_parse(|parse| Ok(parse.errors == 0))? {
        if let Some(index) = existing_in_index(context, services, expr, flags, track_null)? {
            return Ok(index);
        }
    }
    if !looping
        && flags.contains(InIndexFlags::NOOP_OK)
        && query.is_none()
        && (list(expr).is_none_or(|list| list.0.len() <= 2)
            || !in_rhs_is_constant(Some(context), expr)?)
    {
        return Ok(InLookup {
            kind: InIndex::Noop,
            cursor: None,
            columns: identity(n)?,
            rhs_has_null: None,
            bloom: None,
        });
    }
    let cursor = context.alloc_cursors(ONE)?;
    let bloom = if !looping
        || query.is_some_and(|select| select.flags.contains(SelectFlags::CLONED_RHS_IN))
    {
        InRhsBloom::Allow
    } else {
        InRhsBloom::Disallow
    };
    let saved = context.with_parse(|parse| {
        Ok(if looping {
            mem::replace(&mut parse.query_loop_estimate, 0)
        } else {
            parse.query_loop_estimate
        })
    })?;
    let materialized = code_rhs_of_in(context, services, expr, cursor, bloom, state);
    context.with_parse(|parse| {
        parse.query_loop_estimate = saved;
        Ok(())
    })?;
    let materialized = materialized?;
    let rhs_has_null = if track_null {
        let flag = context.alloc_registers(ONE)?;
        set_has_null_flag(context, cursor, flag, false)?;
        Some(flag)
    } else {
        None
    };
    Ok(InLookup {
        kind: InIndex::Ephemeral,
        cursor: Some(cursor),
        columns: identity(n)?,
        rhs_has_null,
        bloom: materialized,
    })
}

fn emit_lhs(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    left: &Expr,
    n: usize,
    state: &mut ExprCodeState,
) -> DbResult<Register> {
    context.with_vdbe(|_| Ok(()))?;
    let dest = allocate(context, n)?;
    let saved = context.with_parse(|parse| Ok(mem::replace(&mut parse.ok_const_factor, false)))?;
    let result = (|| {
        match opcode(left) {
            TK_SELECT => {
                let src = services.code_subselect(context, left)?;
                op(
                    context,
                    Opcode::Copy,
                    [Reg(src), Reg(dest), Int(width(n - 1)?)],
                )?;
            }
            TK_REGISTER if n > 1 => {
                let src = Int(left.table_or_register).as_register()?;
                op(
                    context,
                    Opcode::Copy,
                    [Reg(src), Reg(dest), Int(width(n - 1)?)],
                )?;
            }
            TK_VECTOR => ExprEmitter::new(context, services).with_code_state(state, |emitter| {
                for i in 0..n {
                    emitter.expr_code(Some(vector_field(left, i)?), at(dest, i)?)?;
                }
                Ok(())
            })?,
            _ => ExprEmitter::new(context, services)
                .with_code_state(state, |emitter| emitter.expr_code(Some(left), dest))?,
        }
        Ok(dest)
    })();
    context.with_parse(|parse| {
        parse.ok_const_factor = saved;
        Ok(())
    })?;
    result
}

fn list_comparison_collation(context: &mut Context<'_, '_, '_>, left: &Expr) -> DbResult<P4> {
    with_expr_collation(context, left, |seq| {
        Ok(match seq {
            Some(collation) => P4::Collation {
                name: Arc::from(copy_bytes(collation.name)?),
                encoding: collation.encoding,
            },
            None => P4::None,
        })
    })
}

fn linear_in(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
    left: Register,
    affinity: Affinity,
    [if_false, if_null]: [Operand; 2],
    state: &mut ExprCodeState,
) -> DbResult<()> {
    let Some(list) = list(expr).filter(|list| !list.0.is_empty()) else {
        return goto(context, if_false);
    };
    let collation = list_comparison_collation(context, lhs(expr)?)?;
    let matched = label(context)?;
    let check_null = if if_null != if_false {
        let null = use_temp(context)?;
        op(context, Opcode::BitAnd, [Reg(left), Reg(left), Reg(null)])?;
        Some(null)
    } else {
        None
    };
    for (i, item) in list.0.iter().enumerate() {
        let (right, temp) = ExprEmitter::new(context, services)
            .with_code_state(state, |emitter| emitter.expr_code_temp(&item.expr))?;
        if let Some(null) = check_null {
            if expr_can_be_null(context, services, &item.expr)? {
                op(context, Opcode::BitAnd, [Reg(null), Reg(right), Reg(null)])?;
            }
        }
        if i + 1 == list.0.len() && if_null == if_false {
            emit(
                context,
                Opcode::Ne,
                [Reg(left), if_false, Reg(right)],
                collation.clone(),
                u16::from(affinity as u8 | SQLITE_JUMPIFNULL),
            )?;
        } else {
            emit(
                context,
                Opcode::Eq,
                [Reg(left), Jump(matched), Reg(right)],
                collation.clone(),
                u16::from(affinity as u8),
            )?;
        }
        release(context, temp)?;
    }
    if let Some(null) = check_null {
        op(context, Opcode::IsNull, [Reg(null), if_null, ZERO])?;
        goto(context, if_false)?;
    }
    context.resolve_label(matched)?;
    release(context, check_null)
}

/// A match falls through. FALSE and NULL transfer to their respective destinations.
pub(crate) fn expr_code_in(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
    if_false: Operand,
    if_null: Operand,
    state: &mut ExprCodeState,
) -> DbResult<()> {
    let n = expr_check_in(expr)?;
    let left = lhs(expr)?;
    let affinity = expr_in_affinity(context, services, expr)?;
    let pred_only = if_false == if_null;
    let lookup = find_in_index(
        context,
        services,
        expr,
        InIndexFlags::MEMBERSHIP.union(InIndexFlags::NOOP_OK),
        !pred_only,
        state,
    )?;
    let base = emit_lhs(context, services, left, n, state)?;
    if lookup.kind == InIndex::Noop {
        return linear_in(
            context,
            services,
            expr,
            base,
            affinity[0],
            [if_false, if_null],
            state,
        );
    }
    let cursor = Cursor(
        lookup
            .cursor
            .ok_or_else(|| internal("IN lookup has no cursor"))?,
    );
    let rowid = lookup.kind == InIndex::Rowid;
    let fields = width(n)?;

    if !rowid
        && (n != 1
            || (affinity[0] as u8 >= Affinity::Text as u8
                && affinity[0] != services.affinity(context, left)?))
    {
        emit(
            context,
            Opcode::Affinity,
            [Reg(base), Int(fields), ZERO],
            P4::Affinities(affinity),
            0,
        )?;
    }
    let probe = if lookup.columns.iter().copied().eq(0..n) {
        base
    } else {
        let probe = allocate(context, n)?;
        for (i, &column) in lookup.columns.iter().enumerate() {
            op(
                context,
                Opcode::Copy,
                [Reg(at(base, i)?), Reg(at(probe, column)?), ZERO],
            )?;
        }
        probe
    };

    // NULL probes cannot match, but can still be definitively FALSE on an
    // empty RHS or when another field differs.
    let scan = if pred_only {
        None
    } else {
        Some(label(context)?)
    };
    for (i, &column) in lookup.columns.iter().enumerate() {
        if expr_can_be_null(context, services, vector_field_subexpr(left, i)?)? {
            op(
                context,
                Opcode::IsNull,
                [Reg(at(probe, column)?), scan.map_or(if_false, Jump), ZERO],
            )?;
        }
    }
    if pred_only {
        if rowid {
            op(context, Opcode::SeekRowid, [cursor, if_false, Reg(probe)])?;
        } else {
            if let Some(filter) = lookup.bloom {
                emit(
                    context,
                    Opcode::Filter,
                    [Reg(filter), if_false, Reg(probe)],
                    P4::Int32(fields),
                    0,
                )?;
            }
            emit(
                context,
                Opcode::NotFound,
                [cursor, if_false, Reg(probe)],
                P4::Int32(fields),
                0,
            )?;
        }
        return Ok(());
    }

    let matched = label(context)?;
    if rowid {
        op(context, Opcode::SeekRowid, [cursor, if_false, Reg(probe)])?;
        goto(context, Jump(matched))?;
    } else {
        emit(
            context,
            Opcode::Found,
            [cursor, Jump(matched), Reg(probe)],
            P4::Int32(fields),
            0,
        )?;
        if let Some(flag) = lookup.rhs_has_null.filter(|_| n == 1) {
            op(context, Opcode::NotNull, [Reg(flag), if_false, ZERO])?;
        }
    }

    context.resolve_label(scan.ok_or_else(|| internal("IN NULL path has no label"))?)?;
    let start = label(context)?;
    let next = if n > 1 { Some(label(context)?) } else { None };
    let sort = if n == 1 && lookup.kind == InIndex::Descending {
        Opcode::Last
    } else {
        Opcode::Rewind
    };
    op(context, sort, [cursor, if_false, ZERO])?;
    context.resolve_label(start)?;
    if !rowid {
        let value = use_temp(context)?;
        for (i, &column) in lookup.columns.iter().enumerate() {
            let collation = if let Some(query) = select(expr) {
                compare_in_scan(context, collation_field(left, i)?, &query.result.0[i].expr)?
            } else {
                list_comparison_collation(context, collation_field(left, i)?)?
            };
            op(
                context,
                Opcode::Column,
                [cursor, Int(width(column)?), Reg(value)],
            )?;
            emit(
                context,
                Opcode::Ne,
                [
                    Reg(at(probe, column)?),
                    next.map_or(if_false, Jump),
                    Reg(value),
                ],
                collation,
                0,
            )?;
        }
        release(context, Some(value))?;
    }
    goto(context, if_null)?;
    if let Some(next) = next {
        context.resolve_label(next)?;
        op(context, Opcode::Next, [cursor, Jump(start), ZERO])?;
        goto(context, if_false)?;
    }
    context.resolve_label(matched)
}

fn integer_expr(n: u32, origin: ExprOrigin) -> Expr {
    let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), origin);
    expr.literal = ExprLiteral::Integer(n);
    expr.flags
        .insert(ExprFlags::INT_VALUE.union(ExprFlags::LEAF));
    expr
}

fn scalar_limit(query: &mut Select, origin: ExprOrigin) -> DbResult<()> {
    if let Some(limit) = &mut query.limit {
        let value = limit
            .left
            .as_ref()
            .ok_or_else(|| internal("LIMIT has no expression"))?;
        if !matches!(value.literal, ExprLiteral::Integer(0 | 1)) || opcode(value) != TK_INTEGER {
            let height = value.height;
            let mut comparison = Expr::new(ExprOp::Token(TK_NE), value.origin);
            comparison.height = height.saturating_add(1);
            comparison
                .flags
                .insert(ExprFlags(value.flags.0 & ExprFlags::PROPAGATE.0));
            let mut zero = integer_expr(0, origin);
            zero.affinity = Affinity::Numeric;
            comparison.right = Some(Box::new(zero));
            comparison.left = limit.left.take();
            limit.left = Some(Box::new(comparison));
        }
    } else {
        let mut limit = Expr::new(ExprOp::Token(TK_LIMIT), origin);
        limit.left = Some(Box::new(integer_expr(1, origin)));
        limit.height = 2;
        query.limit = Some(limit);
    }
    query.limit_register = None;
    query.offset_register = None;
    Ok(())
}

pub(crate) fn code_subselect(
    context: &mut Context<'_, '_, '_>,
    services: &mut dyn SubqueryServices,
    expr: &Expr,
) -> DbResult<Register> {
    let exists = match opcode(expr) {
        TK_SELECT => false,
        TK_EXISTS => true,
        _ => return Err(internal("expected scalar SELECT or EXISTS")),
    };
    let query = select(expr).ok_or_else(|| internal("missing scalar SELECT body"))?;
    if let Some((sub, SubqueryOutput::Scalar(result))) =
        occurrence(expr).and_then(|id| context.subquery_routines().get(&id).copied())
    {
        explain_subquery(context, false, b"REUSE SUBQUERY ", query)?;
        gosub(context, sub)?;
        return Ok(result);
    }
    if expr.flags.contains(ExprFlags::SUBROUTINE) {
        let ExprDetail::Subroutine { entry, ret } = expr.detail else {
            return Err(internal("missing scalar SELECT subroutine"));
        };
        let sub = Subroutine { entry, ret };
        explain_subquery(context, false, b"REUSE SUBQUERY ", query)?;
        gosub(context, sub)?;
        return Int(expr.table_or_register).as_register();
    }

    let (_, sub) = begin_subroutine(context)?;
    let correlated =
        expr.flags.contains(ExprFlags::VAR_SELECT) || query.flags.contains(SelectFlags::CORRELATED);
    let once = if correlated {
        None
    } else {
        let once = label(context)?;
        op(context, Opcode::Once, [ZERO, Jump(once), ZERO])?;
        Some(once)
    };
    let pushed = explain_subquery(
        context,
        true,
        if correlated {
            b"CORRELATED SCALAR SUBQUERY "
        } else {
            b"SCALAR SUBQUERY "
        },
        query,
    )?;
    let n = if exists { 1 } else { query.result.0.len() };
    let result_register = allocate(context, n)?;
    let mut dest = select_dest(
        if exists {
            SelectDestKind::Exists
        } else {
            SelectDestKind::Memory
        },
        Reg(result_register).as_i32()?,
    );
    if exists {
        op(context, Opcode::Integer, [ZERO, Reg(result_register), ZERO])?;
    } else {
        let separate = query.flags.contains(SelectFlags::DISTINCT)
            && query
                .limit
                .as_ref()
                .is_some_and(|limit| limit.right.is_some());
        let output = if separate {
            allocate(context, n)?
        } else {
            result_register
        };
        dest.first_register = Some(output);
        dest.registers = width(n)? as u32;
        op(
            context,
            Opcode::Null,
            [ZERO, Reg(result_register), Reg(at(output, n - 1)?)],
        )?;
    }
    let mut copy = duplicate_select(services, expr)?;
    scalar_limit(&mut copy, expr.origin)?;
    let result = services.select(context, &mut copy, &mut dest);
    let explain = finish_explain(context, pushed);
    result?;
    explain?;
    let result_register = Int(dest.parameter).as_register()?;
    if let Some(once) = once {
        context.resolve_label(once)?;
    }
    if !exists
        && (query.prior.is_some()
            || ExprEmitter::new(context, services)
                .expr_can_return_subtype(&query.result.0[0].expr)?)
    {
        op(
            context,
            Opcode::ClrSubtype,
            [Reg(result_register), ZERO, ZERO],
        )?;
    }
    end_subroutine(context, sub)?;
    remember_subroutine(context, expr, sub, SubqueryOutput::Scalar(result_register))?;
    Ok(result_register)
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{
        ExprListItem, ExprListRef, ExprNameKind, IndexKind, OnClauseKind, SchemaId, SrcItem,
        TableId,
    };
    use syntax::parse::TK_CAST;

    const ORIGIN: ExprOrigin = ExprOrigin::Offset(0);

    fn term(op: u8) -> Expr {
        Expr::new(ExprOp::Token(op), ORIGIN)
    }

    fn named(op: u8, name: &[u8]) -> Expr {
        let mut expr = term(op);
        expr.literal = ExprLiteral::Token(name.into());
        expr
    }

    fn binary(op: u8, l: Expr, r: Expr) -> Expr {
        let mut expr = term(op);
        expr.left = Some(Box::new(l));
        expr.right = Some(Box::new(r));
        expr
    }

    fn items<const N: usize>(exprs: [Expr; N]) -> ExprList {
        ExprList(
            exprs
                .into_iter()
                .map(|expr| ExprListItem {
                    expr,
                    name: None,
                    name_kind: ExprNameKind::Name,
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
                })
                .collect(),
        )
    }

    #[test]
    fn truth_simplification_ignores_quoted_names_and_outer_join_constants() {
        let mut yes = named(TK_ID, b"TrUe");
        let mut no = named(TK_ID, b"fAlSe");
        assert!(expr_id_to_true_false(&mut yes));
        no.flags.insert(ExprFlags::QUOTED);
        assert!(!expr_id_to_true_false(&mut no));
        no.flags.remove(ExprFlags::QUOTED);
        assert!(expr_id_to_true_false(&mut no));
        let mut wrapped = term(TK_COLLATE);
        wrapped.flags.insert(ExprFlags::SKIP);
        wrapped.left = Some(Box::new(yes));
        assert!(expr_truth_value(&wrapped).unwrap());

        no.mark_on_origin(CursorId(1), OnClauseKind::Outer);
        let expr = binary(TK_AND, term(TK_NULL), no);
        assert!(expr_simplified_and_or(&expr).unwrap().is_none());
        assert!(!expr_is_constant_not_join(None, &expr).unwrap());
    }

    #[test]
    fn default_rewrites_legacy_bindings_and_is_truth_without_accepting_new_bindings() {
        let mut expr = binary(TK_IS, term(TK_VARIABLE), named(TK_ID, b"TRUE"));
        assert!(!expr_is_constant_or_function(&mut expr, SchemaLoadState::Idle).unwrap());
        assert_eq!(opcode(&expr), TK_TRUTH);
        assert_eq!(expr.op2, TK_IS);
        let mut function = named(TK_FUNCTION, b"some_default");
        function.arguments = ExprArguments::List(items([expr]));
        assert!(expr_is_constant_or_function(&mut function, SchemaLoadState::Loading).unwrap());
        assert!(function.flags.contains(ExprFlags::FROM_DDL));
        assert_eq!(
            opcode(lhs(&list(&function).unwrap().0[0].expr).unwrap()),
            TK_NULL
        );
        let is = items([binary(TK_IS, term(TK_NULL), term(TK_NULL))]);
        assert!(expr_list_is_constant(None, &is, false).unwrap());
        assert!(!expr_list_is_constant(None, &is, true).unwrap());
    }

    #[test]
    fn table_constants_obey_join_origin_and_correlation() {
        let cursor = CursorId(2);
        let mut column = Expr::new(ExprOp::Column, ORIGIN);
        column.table_or_register = 2;
        let source = SrcList(vec![SrcItem {
            cursor: Some(cursor),
            join: JoinType::LEFT,
            ..SrcItem::default()
        }]);
        assert!(!expr_is_single_table_constraint(&column, &source, 0, true).unwrap());
        column.mark_on_origin(cursor, OnClauseKind::Outer);
        assert!(expr_is_single_table_constraint(&column, &source, 0, true).unwrap());
        let mut sub = term(TK_SELECT);
        sub.arguments = ExprArguments::Select(Box::default());
        assert!(expr_contains_subquery(&sub));
        assert!(!expr_is_table_constant(&sub, cursor, false).unwrap());
        assert!(expr_is_table_constant(&sub, cursor, true).unwrap());
        let ExprArguments::Select(select) = &mut sub.arguments else {
            unreachable!()
        };
        select.flags.insert(SelectFlags::CORRELATED);
        assert!(!expr_is_table_constant(&sub, cursor, true).unwrap());
    }

    #[test]
    fn group_terms_are_not_interchangeable_under_conversion_to_text() {
        let mut expr = binary(TK_EQ, term(TK_ID), term(TK_CAST));
        let scan = |e: &Expr| {
            Ok(if opcode(e) == TK_ID {
                GBOP_GROUPBY | GBOP_INEXACT | GBOP_NOAFF
            } else {
                GBOP_TEXT
            })
        };
        assert!(expr_group_by_operand_unsafe(&expr, scan).unwrap());
        expr.op = ExprOp::Token(TK_AND);
        assert!(!expr_group_by_operand_unsafe(&expr, scan).unwrap());
        let mut expr = term(TK_IN);
        expr.left = Some(Box::new(term(TK_CAST)));
        expr.arguments = ExprArguments::List(items([term(TK_ID)]));
        assert!(
            expr_group_by_operand_unsafe(&expr, |e| Ok(if opcode(e) == TK_ID {
                GBOP_GROUPBY | GBOP_INEXACT
            } else {
                GBOP_TEXT
            }))
            .unwrap()
        );
    }

    #[test]
    fn small_integer_and_numeric_affinity_keep_signed_literal_boundaries() {
        let mut inner = integer_expr(i32::MAX as u32, ORIGIN);
        inner.op2 = TK_NOTNULL;
        assert_eq!(expr_is_integer(&inner, None, true).unwrap(), None);
        let mut signed = term(TK_UMINUS);
        signed.left = Some(Box::new(inner));
        assert_eq!(
            expr_is_integer(&signed, None, false).unwrap(),
            Some(-i32::MAX)
        );
        assert_eq!(
            expr_is_integer(&integer_expr(i32::MAX as u32 + 1, ORIGIN), None, false).unwrap(),
            None
        );
        assert!(expr_needs_no_affinity_change(&signed, Affinity::Numeric).unwrap());
        signed.left = Some(Box::new(named(TK_STRING, b"1")));
        assert!(!expr_needs_no_affinity_change(&signed, Affinity::Text).unwrap());
    }

    #[test]
    fn real_and_wide_integer_immediates_keep_their_bits() {
        let mut code = ProgramBuilder::new(vm::ProgramLayout::default());
        let target = Register(1);
        let real = code_real(&mut code, b"0.0", true, target).unwrap();
        let real = code.instruction_mut(real).unwrap();
        assert_eq!(real.opcode, Opcode::Real);
        assert_eq!(real.packed_bits().unwrap(), (-0.0f64).to_bits());
        let integer = emit_integer(&mut code, i64::MIN, target).unwrap();
        let integer = code.instruction_mut(integer).unwrap();
        assert_eq!(integer.opcode, Opcode::Int64);
        assert_eq!(integer.packed_bits().unwrap(), i64::MIN as u64);
    }

    #[test]
    fn scalar_limit_keeps_offset_and_caps_nonzero_limits() {
        let mut select = Select {
            limit: Some(binary(
                TK_LIMIT,
                named(TK_INTEGER, b"9223372036854775808"),
                integer_expr(3, ORIGIN),
            )),
            limit_register: Some(Register(8)),
            ..Select::default()
        };
        scalar_limit(&mut select, ORIGIN).unwrap();
        let limit = select.limit.unwrap();
        let nonzero = lhs(&limit).unwrap();
        assert_eq!(opcode(nonzero), TK_NE);
        assert_eq!(
            token(lhs(nonzero).unwrap()),
            Some(&b"9223372036854775808"[..])
        );
        assert_eq!(rhs(nonzero).unwrap().affinity, Affinity::Numeric);
        assert!(matches!(
            rhs(&limit).unwrap().literal,
            ExprLiteral::Integer(3)
        ));
        assert_eq!(select.limit_register, None);
    }

    #[test]
    fn in_width_reports_subquery_and_plain_row_value_errors() {
        let mut lhs = term(TK_VECTOR);
        lhs.arguments = ExprArguments::List(items([term(TK_NULL), term(TK_NULL)]));
        let mut expr = term(TK_IN);
        expr.left = Some(Box::new(lhs));
        expr.arguments = ExprArguments::List(items([term(TK_NULL)]));
        assert_eq!(
            expr_check_in(&expr).unwrap_err().message_bytes(),
            b"row value misused"
        );
        expr.arguments = ExprArguments::Select(Box::new(Select {
            result: items([term(TK_NULL)]),
            ..Select::default()
        }));
        assert_eq!(
            expr_check_in(&expr).unwrap_err().message_bytes(),
            b"sub-select returns 1 columns - expected 2"
        );
    }

    #[test]
    fn in_index_reorders_prefix_and_requires_unique_loop_keys() {
        let a = IndexedColumn::Column(0);
        let b = IndexedColumn::Column(1);
        let keys = [
            None,
            Some(CompareKey { name: b"nocase".as_slice().into(), binary: false }),
        ];
        let mut index = Index {
            name: b"idx".as_slice().into(),
            columns: vec![b, a, IndexedColumn::Rowid],
            row_estimates: Vec::new(),
            table: TableId(1),
            affinities: Vec::new(),
            schema: SchemaId(1),
            sort_orders: vec![SortFlags::default(); 3],
            collations: vec![
                KeyCollation::Named(b"NOCASE".as_slice().into()),
                KeyCollation::IntrinsicBinary,
            ],
            predicate: None,
            expressions: ExprList::default(),
            root: SchemaRoot::Page(4),
            row_size_estimate: 0,
            key_columns: 2,
            on_error: ConflictAction::None,
            kind: IndexKind::Application,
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
        };
        assert_eq!(
            index_mapping(&index, &[a, b], &keys, false).unwrap(),
            Some(vec![1, 0])
        );
        assert_eq!(index_mapping(&index, &[a, b], &keys, true).unwrap(), None);
        index.on_error = ConflictAction::Abort;
        assert_eq!(
            index_mapping(&index, &[a, b], &keys, true).unwrap(),
            Some(vec![1, 0])
        );
        index.predicate = Some(term(TK_NULL));
        assert_eq!(index_mapping(&index, &[a, b], &keys, false).unwrap(), None);
    }
}
