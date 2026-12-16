//! Expression construction, metadata, copying, and comparison lowering.

use std::{collections::HashMap, mem, num::NonZeroU16, rc::Rc};

use core::global::{is_space, SQLITE3_STR_BINARY};
use core::malloc::DbAllocator;
use core::sqliteint::{
    Affinity, CollationHost, CollationLookup, CollationLookupMode, CompoundOp, ConnectionFlags,
    Cte, CteUseId, DbError, DbResult, DiagnosticHost, Encoding, Expr, ExprArguments, ExprDetail,
    ExprFlags, ExprId, ExprList, ExprListId, ExprListItem, ExprListRef, ExprLiteral, ExprNameKind,
    ExprOp, ExprOrigin, FrameBound, FuncDef, IdList, IdListId, IdListItem, IntegerParse,
    KeyCollation, OnOrUsing,
    Parse, ParseMode, PrepareFlags, Register, RenameTarget, ResolvedCollation, ResultCode,
    SchemaLoadState, Select, SelectFlags, SelectSpec, SortFlags, SourceArguments, SourceBinding,
    SrcItem, SrcList, Subquery, Table, TableId, Token, VariableNumber, Window, With,
    SQLITE_FUNC_DIRECT, SQLITE_FUNC_UNSAFE,
};
use core::util::{
    atoi64, dequote, dequote_expr, fault_sim, int64_to_text, vlist_add, vlist_name_to_num,
    vlist_num_to_name,
};
use core::vdbemem::{ValueEnvironment, ValueSettings};
use syntax::parse::{
    TK_AGG_COLUMN, TK_AGG_FUNCTION, TK_AND, TK_BLOB, TK_CASE, TK_CAST, TK_COLLATE, TK_COLUMN,
    TK_CONCAT, TK_ERROR, TK_FUNCTION, TK_IF_NULL_ROW, TK_INTEGER, TK_NULL, TK_ORDER, TK_REGISTER,
    TK_SELECT, TK_SELECT_COLUMN, TK_STRING, TK_TRIGGER, TK_UPLUS, TK_VARIABLE, TK_VECTOR,
};
use vm::Operand;

use super::matching_aggregates::{
    expr_compare, expr_list_compare, ExprComparison, ExprListComparison,
};
use crate::select::output::select_new;
use crate::spine::{lookup_transient_table, select_row::Materialization, CompileContext};
use crate::CompileHost;

pub(crate) const FUNCTION_ARG_LIMIT: usize = 6;

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn sql_error(message: impl Into<std::borrow::Cow<'static, str>>) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn report_parse_error(
    parse: &mut Parse<'_>,
    diagnostics: &mut dyn DiagnosticHost,
    error: DbError,
) -> DbError {
    diagnostics.error_msg(parse, error.clone());
    error
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy.into_boxed_slice())
}

fn c_bytes(bytes: &[u8]) -> &[u8] {
    bytes.split(|&byte| byte == 0).next().unwrap_or(bytes)
}

fn opcode(expr: &Expr) -> u8 {
    match expr.op {
        ExprOp::Token(op) => op,
        ExprOp::Column => TK_COLUMN,
        ExprOp::Register => TK_REGISTER,
        ExprOp::Raise(_) => syntax::parse::TK_RAISE,
    }
}

pub(crate) fn original_opcode(expr: &Expr) -> u8 {
    if opcode(expr) == TK_REGISTER {
        expr.op2
    } else {
        opcode(expr)
    }
}

fn literal(expr: &Expr) -> DbResult<&[u8]> {
    match &expr.literal {
        ExprLiteral::Token(bytes) => Ok(bytes),
        _ => Err(internal("missing expression token")),
    }
}

fn list(expr: &Expr) -> DbResult<&ExprList> {
    match &expr.arguments {
        ExprArguments::List(list) => Ok(list),
        _ => Err(internal("missing expression list")),
    }
}

fn select(expr: &Expr) -> DbResult<&Select> {
    match &expr.arguments {
        ExprArguments::Select(select) => Ok(select),
        _ => Err(internal("missing SELECT expression body")),
    }
}

fn operand(expr: Option<&Expr>) -> DbResult<&Expr> {
    expr.ok_or_else(|| internal("missing expression operand"))
}

fn field(list: &ExprList, index: usize) -> DbResult<&Expr> {
    list.0
        .get(index)
        .map(|item| &item.expr)
        .ok_or_else(|| internal("row value field out of range"))
}

pub(crate) fn table_column_affinity(table: &Table, column: i32) -> Affinity {
    usize::try_from(column)
        .ok()
        .and_then(|column| table.columns.get(column))
        .map_or(Affinity::Integer, |column| column.affinity)
}

pub(crate) fn expr_affinity<'a>(
    expr: &Expr,
    table: impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<Affinity> {
    affinity(expr, &table)
}

fn affinity<'a>(
    mut expr: &Expr,
    table: &impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<Affinity> {
    loop {
        let op = original_opcode(expr);
        match op {
            TK_COLUMN | TK_AGG_COLUMN => {
                if let ExprDetail::Table(Some(id)) = expr.detail {
                    return Ok(table_column_affinity(
                        table(id)?,
                        expr.column_or_variable.into(),
                    ));
                }
                // Index expressions can carry affinity without a backing table.
                return Ok(expr.affinity);
            }
            TK_SELECT => expr = field(&select(expr)?.result, 0)?,
            TK_CAST => return Ok(ValueSettings::default().cast_affinity(literal(expr)?)),
            TK_SELECT_COLUMN => {
                expr = if matches!(expr.detail, ExprDetail::RegisterCount(_)) {
                    // Binding installs affinity from each available result field.
                    // A missing field is diagnosed by code generation.
                    let Some(source) = expr.left.as_deref() else {
                        return Ok(expr.affinity);
                    };
                    source
                } else {
                    let source = operand(expr.left.as_deref())?;
                    let index = usize::try_from(expr.column_or_variable)
                        .map_err(|_| internal("negative SELECT field"))?;
                    field(&select(source)?.result, index)?
                };
            }
            TK_VECTOR => expr = field(list(expr)?, 0)?,
            TK_FUNCTION if expr.affinity == Affinity::Defer => {
                return Ok(match affinity(field(list(expr)?, 0)?, table)? {
                    Affinity::Real => Affinity::Numeric,
                    affinity => affinity,
                });
            }
            _ if expr
                .flags
                .intersects(ExprFlags::SKIP.union(ExprFlags::IF_NULL_ROW)) =>
            {
                expr = operand(expr.left.as_deref())?;
            }
            _ => return Ok(expr.affinity),
        }
    }
}

pub(crate) fn expr_data_type<'a>(
    expr: Option<&Expr>,
    table: impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<u32> {
    data_type(expr, &table)
}

fn data_type<'a>(
    mut expr: Option<&Expr>,
    table: &impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<u32> {
    while let Some(node) = expr {
        match opcode(node) {
            TK_COLLATE | TK_IF_NULL_ROW | TK_UPLUS => expr = node.left.as_deref(),
            TK_NULL => break,
            TK_STRING => return Ok(0x02),
            TK_BLOB => return Ok(0x04),
            TK_CONCAT => return Ok(0x06),
            TK_VARIABLE | TK_AGG_FUNCTION | TK_FUNCTION => return Ok(0x07),
            TK_COLUMN | TK_AGG_COLUMN | TK_SELECT | TK_CAST | TK_SELECT_COLUMN | TK_VECTOR => {
                return Ok(match affinity(node, table)? {
                    Affinity::Text => 0x06,
                    aff if aff.is_numeric() => 0x05,
                    _ => 0x07,
                });
            }
            TK_CASE => {
                let items = &list(node)?.0;
                let mut types = 0;
                for item in items.iter().skip(1).step_by(2) {
                    types |= data_type(Some(&item.expr), table)?;
                }
                if items.len() % 2 == 1 {
                    types |= data_type(items.last().map(|item| &item.expr), table)?;
                }
                return Ok(types);
            }
            _ => return Ok(0x01),
        }
    }
    Ok(0)
}

pub(crate) fn compare_affinity(left: Affinity, right: Affinity) -> Affinity {
    match (left, right) {
        (Affinity::None, aff) | (aff, Affinity::None) => aff,
        (lhs, rhs) if lhs.is_numeric() || rhs.is_numeric() => Affinity::Numeric,
        _ => Affinity::Blob,
    }
}

pub(crate) fn index_affinity_ok(comparison: Affinity, index: Affinity) -> bool {
    match comparison {
        Affinity::None | Affinity::Blob => true,
        Affinity::Text => index == Affinity::Text,
        _ => index.is_numeric(),
    }
}

pub(crate) fn binary_compare_p5(left: Affinity, right: Affinity, flags: u8) -> u16 {
    u16::from(compare_affinity(left, right) as u8 | flags)
}

pub(crate) fn expr_skip_collate(mut expr: &Expr) -> &Expr {
    while opcode(expr) == TK_COLLATE && expr.flags.contains(ExprFlags::SKIP) {
        let Some(left) = expr.left.as_deref() else {
            break;
        };
        expr = left;
    }
    expr
}

pub(crate) fn expr_skip_collate_and_likely(mut expr: &Expr) -> &Expr {
    loop {
        let stripped = expr_skip_collate(expr);
        if !stripped.flags.contains(ExprFlags::UNLIKELY) {
            return stripped;
        }
        let ExprArguments::List(args) = &stripped.arguments else {
            return stripped;
        };
        let Some(first) = args.0.first() else {
            return stripped;
        };
        expr = &first.expr;
    }
}

enum CollationName {
    Default,
    Declared(Box<[u8]>),
    Explicit(Box<[u8]>),
}

enum CollationSource<'a> {
    Column(TableId, usize),
    Explicit(&'a [u8]),
}

fn collation_source(mut expr: Option<&Expr>) -> DbResult<Option<CollationSource<'_>>> {
    while let Some(node) = expr {
        match original_opcode(node) {
            TK_COLUMN | TK_TRIGGER | TK_AGG_COLUMN
                if matches!(node.detail, ExprDetail::Table(Some(_))) =>
            {
                let ExprDetail::Table(Some(id)) = node.detail else {
                    unreachable!()
                };
                let Ok(index) = usize::try_from(node.column_or_variable) else {
                    break;
                };
                return Ok(Some(CollationSource::Column(id, index)));
            }
            TK_CAST | TK_UPLUS => expr = node.left.as_deref(),
            TK_VECTOR => expr = Some(field(list(node)?, 0)?),
            TK_FUNCTION if node.affinity == Affinity::Defer => {
                expr = Some(field(list(node)?, 0)?);
            }
            TK_COLLATE => return Ok(Some(CollationSource::Explicit(literal(node)?))),
            _ if node.flags.contains(ExprFlags::COLLATE) => {
                let collated = |expr: &&Expr| expr.flags.contains(ExprFlags::COLLATE);
                expr = node.left.as_deref().filter(collated).or_else(|| {
                    if let ExprArguments::List(list) = &node.arguments {
                        list.0.iter().map(|item| &item.expr).find(collated)
                    } else {
                        node.right.as_deref()
                    }
                });
            }
            _ => break,
        }
    }
    Ok(None)
}

fn column_collation_name(table: &Table, index: usize) -> DbResult<CollationName> {
    let column = table.columns.get(index)
        .ok_or_else(|| internal("collation column out of range"))?;
    Ok(match column.collation.as_deref() {
        Some(name) => CollationName::Declared(copy_bytes(name)?),
        None => CollationName::Default,
    })
}

fn collation_name<'a>(
    expr: Option<&Expr>,
    table: &impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<Option<CollationName>> {
    match collation_source(expr)? {
        Some(CollationSource::Column(id, index)) => column_collation_name(table(id)?, index).map(Some),
        Some(CollationSource::Explicit(name)) => Ok(Some(CollationName::Explicit(copy_bytes(name)?))),
        None => Ok(None),
    }
}

pub(crate) fn with_expr_collation<T>(
    ctx: &mut CompileContext<'_, '_, '_>,
    expr: &Expr,
    inspect: impl FnOnce(Option<ResolvedCollation<'_>>) -> DbResult<T>,
) -> DbResult<T> {
    ctx.edit_parse_with_transient_tables(|parse, host, tables| {
        inspect(resolve_expr_collation(parse, host, tables, expr)?)
    })
}

fn resolve_expr_collation<'h>(
    parse: &mut Parse<'_>,
    host: &'h mut dyn CompileHost,
    tables: &[Option<Table>],
    expr: &Expr,
) -> DbResult<Option<ResolvedCollation<'h>>> {
    // The host can resolve catalog expressions, but cannot see statement-local tables.
    let (id, index) = match collation_source(Some(expr))? {
        Some(CollationSource::Column(id, index)) if CompileContext::is_transient_table_id(id) => {
            (id, index)
        }
        _ => return host.collations().expr_coll_seq(parse, expr),
    };
    let name = column_collation_name(lookup_transient_table(tables, id)?, index)?;
    let encoding = host.connection().encoding;
    let host = host.collations();
    if collation_exists(host, encoding, &name)? {
        resolve_collation(parse, host, encoding, &name).map(Some)
    } else {
        Ok(None)
    }
}

pub(crate) fn key_collation(
    ctx: &mut CompileContext<'_, '_, '_>,
    expr: &Expr,
) -> DbResult<KeyCollation> {
    with_expr_collation_name(ctx, expr, |name| Ok(KeyCollation::Named(copy_bytes(name)?)))
}

pub(crate) fn with_expr_collation_name<T>(
    ctx: &mut CompileContext<'_, '_, '_>,
    expr: &Expr,
    inspect: impl FnOnce(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    // The default slot still names BINARY when its comparator is unregistered.
    with_expr_collation(ctx, expr, |seq| {
        inspect(seq.map_or(SQLITE3_STR_BINARY.as_slice(), |seq| seq.name))
    })
}

pub(crate) fn expr_collations_match(
    ctx: &mut CompileContext<'_, '_, '_>,
    left: &Expr,
    right: &Expr,
) -> DbResult<bool> {
    let is_local = |expr| -> DbResult<bool> {
        Ok(matches!(
            collation_source(Some(expr))?,
            Some(CollationSource::Column(id, _)) if CompileContext::is_transient_table_id(id)
        ))
    };
    if !is_local(left)? && !is_local(right)? {
        return ctx.with_collations(|parse, host| host.expr_coll_seq_match(parse, left, right));
    }
    let mut missing = None;
    let lhs = continue_on_missing(
        with_expr_collation_name(ctx, left, |name| copy_bytes(name).map(Some)),
        &mut missing,
    )?;
    let matches = continue_on_missing(
        with_expr_collation_name(ctx, right, |name| {
            Ok(Some(lhs.is_some_and(|lhs| lhs.eq_ignore_ascii_case(name))))
        }),
        &mut missing,
    )?;
    missing.map_or_else(
        || matches.ok_or_else(|| internal("missing expression collation comparison")),
        Err,
    )
}

fn checked_default_collation<'h>(
    parse: &mut Parse<'_>,
    host: &'h mut dyn CollationHost,
    encoding: Encoding,
) -> DbResult<ResolvedCollation<'h>> {
    if matches!(
        host.find_coll_seq(encoding, None, CollationLookupMode::Existing)?,
        CollationLookup::Callable(_)
    ) {
        return match host.find_coll_seq(encoding, None, CollationLookupMode::Existing)? {
            CollationLookup::Callable(collation) => Ok(collation),
            _ => Err(internal("callable default collation disappeared")),
        };
    }
    locate_comparator(parse, host, b"BINARY")
}

fn locate_comparator<'h>(
    parse: &mut Parse<'_>,
    host: &'h mut dyn CollationHost,
    name: &[u8],
) -> DbResult<ResolvedCollation<'h>> {
    match host.locate_coll_seq(parse, name, SchemaLoadState::Idle)? {
        CollationLookup::Callable(collation) => Ok(collation),
        _ => {
            let prefix = b"no such collation sequence: ";
            let mut message = Vec::new();
            message.try_reserve_exact(prefix.len().saturating_add(name.len()))?;
            message.extend_from_slice(prefix);
            message.extend_from_slice(name);
            Err(DbError::from_bytes(
                ResultCode::ERROR_MISSING_COLLSEQ,
                message,
            ))
        }
    }
}

fn collation_exists(
    host: &mut dyn CollationHost,
    encoding: Encoding,
    name: &CollationName,
) -> DbResult<bool> {
    match name {
        CollationName::Declared(name) => Ok(!matches!(
            host.find_coll_seq(encoding, Some(name), CollationLookupMode::Existing)?,
            CollationLookup::Absent
        )),
        _ => Ok(true),
    }
}

fn resolve_collation<'h>(
    parse: &mut Parse<'_>,
    host: &'h mut dyn CollationHost,
    encoding: Encoding,
    name: &CollationName,
) -> DbResult<ResolvedCollation<'h>> {
    match name {
        CollationName::Default => checked_default_collation(parse, host, encoding),
        CollationName::Declared(name) | CollationName::Explicit(name) => {
            locate_comparator(parse, host, name)
        }
    }
}

/// Resolve an expression's collation against a host registry and catalog view.
pub fn expr_coll_seq<'h, 'a>(
    parse: &mut Parse<'_>,
    host: &'h mut dyn CollationHost,
    encoding: Encoding,
    expr: Option<&Expr>,
    table: impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<Option<ResolvedCollation<'h>>> {
    if let Some(name) = collation_name(expr, &table)? {
        if collation_exists(host, encoding, &name)? {
            return resolve_collation(parse, host, encoding, &name).map(Some);
        }
    }
    Ok(None)
}

/// Like [`expr_coll_seq`], but requires a callable comparator even for the default.
pub fn expr_nn_coll_seq<'h, 'a>(
    parse: &mut Parse<'_>,
    host: &'h mut dyn CollationHost,
    encoding: Encoding,
    expr: Option<&Expr>,
    table: impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<ResolvedCollation<'h>> {
    if let Some(name) = collation_name(expr, &table)? {
        if collation_exists(host, encoding, &name)? {
            return resolve_collation(parse, host, encoding, &name);
        }
    }
    checked_default_collation(parse, host, encoding)
}

/// Determine whether two expressions select the same collation name.
pub fn expr_coll_seq_match<'a>(
    parse: &mut Parse<'_>,
    host: &mut dyn CollationHost,
    encoding: Encoding,
    left: &Expr,
    right: &Expr,
    table: impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<bool> {
    let mut missing = None;
    let lhs = continue_on_missing(
        expr_coll_seq(parse, host, encoding, Some(left), &table)
            .and_then(|seq| copy_bytes(seq.map_or(SQLITE3_STR_BINARY.as_slice(), |seq| seq.name)).map(Some)),
        &mut missing,
    )?;
    let rhs = continue_on_missing(
        expr_coll_seq(parse, host, encoding, Some(right), table)
            .map(|seq| Some(seq.map_or(SQLITE3_STR_BINARY.as_slice(), |seq| seq.name))),
        &mut missing,
    )?;
    match missing {
        Some(error) => Err(error),
        None => Ok(lhs
            .zip(rhs)
            .is_some_and(|(lhs, rhs)| lhs.eq_ignore_ascii_case(rhs))),
    }
}

fn continue_on_missing<T>(
    result: DbResult<Option<T>>,
    missing: &mut Option<DbError>,
) -> DbResult<Option<T>> {
    match result {
        Err(error) if error.code == ResultCode::ERROR_MISSING_COLLSEQ => {
            *missing = Some(error);
            Ok(None)
        }
        result => result,
    }
}

fn comparison_candidates<'a>(
    left: Option<&'a Expr>,
    right: Option<&'a Expr>,
) -> [Option<&'a Expr>; 2] {
    let explicit = |expr: &Expr| expr.flags.contains(ExprFlags::COLLATE);
    if left.is_some_and(explicit) {
        [left, None]
    } else if right.is_some_and(explicit) {
        [right, None]
    } else {
        [left, right]
    }
}

fn resolve_comparison<'a, T>(
    left: Option<&'a Expr>,
    right: Option<&'a Expr>,
    mut lookup: impl FnMut(&Expr) -> DbResult<Option<T>>,
) -> DbResult<Option<T>> {
    let mut missing = None;
    let mut collation = None;
    for expr in comparison_candidates(left, right).into_iter().flatten() {
        collation = continue_on_missing(lookup(expr), &mut missing)?;
        if collation.is_some() {
            break;
        }
    }
    missing.map_or(Ok(collation), Err)
}

pub(crate) fn comparison_collation_for_transient_table(
    ctx: &mut CompileContext<'_, '_, '_>,
    expr: &Expr,
) -> DbResult<Option<Expr>> {
    let (left, right) = if expr.flags.contains(ExprFlags::COMMUTED) {
        (expr.right.as_deref(), expr.left.as_deref())
    } else {
        (expr.left.as_deref(), expr.right.as_deref())
    };
    let mut local = false;
    for operand in comparison_candidates(left, right).into_iter().flatten() {
        if matches!(
            collation_source(Some(operand))?,
            Some(CollationSource::Column(id, _)) if CompileContext::is_transient_table_id(id)
        ) {
            local = true;
            break;
        }
    }
    if !local {
        return Ok(None);
    }
    let name = with_binary_comparison_collation(ctx, left, right, |seq| copy_bytes(seq.name))?;
    // The host can classify the registered comparator without the transient table.
    let mut collate = Expr::new(ExprOp::Token(TK_COLLATE), expr.origin);
    collate.literal =
        ExprLiteral::Token(name.map_or_else(|| copy_bytes(SQLITE3_STR_BINARY), Ok)?);
    collate.flags.insert(ExprFlags::COLLATE);
    collate.left = Some(Box::new(Expr::new(ExprOp::Token(TK_NULL), expr.origin)));
    let mut comparison = Expr::new(expr.op, expr.origin);
    comparison.left = Some(Box::new(collate));
    comparison.right = Some(Box::new(Expr::new(ExprOp::Token(TK_NULL), expr.origin)));
    Ok(Some(comparison))
}

pub(crate) fn with_binary_comparison_collation<T>(
    ctx: &mut CompileContext<'_, '_, '_>,
    left: Option<&Expr>,
    right: Option<&Expr>,
    inspect: impl FnMut(ResolvedCollation<'_>) -> DbResult<T>,
) -> DbResult<Option<T>> {
    ctx.edit_parse_with_transient_tables(|parse, host, tables| {
        with_binary_comparison_collation_scoped(parse, host, tables, left, right, inspect)
    })
}

pub(crate) fn with_binary_comparison_collation_name<T>(
    ctx: &mut CompileContext<'_, '_, '_>,
    left: Option<&Expr>,
    right: Option<&Expr>,
    mut inspect: impl FnMut(&[u8]) -> DbResult<T>,
) -> DbResult<T> {
    with_binary_comparison_collation(ctx, left, right, |seq| inspect(seq.name))?
        .map_or_else(|| inspect(SQLITE3_STR_BINARY), Ok)
}

pub(crate) fn with_binary_comparison_collation_scoped<T>(
    parse: &mut Parse<'_>,
    host: &mut dyn CompileHost,
    tables: &[Option<Table>],
    left: Option<&Expr>,
    right: Option<&Expr>,
    mut inspect: impl FnMut(ResolvedCollation<'_>) -> DbResult<T>,
) -> DbResult<Option<T>> {
    resolve_comparison(left, right, |expr| {
        resolve_expr_collation(parse, host, tables, expr)?
            .map(&mut inspect)
            .transpose()
    })
}

/// Resolve the collation for two comparison operands in SQL precedence order.
pub fn binary_compare_coll_seq<'h, 'a>(
    parse: &mut Parse<'_>,
    host: &'h mut dyn CollationHost,
    encoding: Encoding,
    left: &Expr,
    right: Option<&Expr>,
    table: impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<Option<ResolvedCollation<'h>>> {
    let selected = resolve_comparison(Some(left), right, |expr| {
        if let Some(name) = collation_name(Some(expr), &table)? {
            if collation_exists(host, encoding, &name)? {
                resolve_collation(parse, host, encoding, &name)?;
                return Ok(Some(name));
            }
        }
        Ok(None)
    })?;
    // A successful lookup has installed any needed comparator in the registry.
    selected
        .as_ref()
        .map(|name| resolve_collation(parse, host, encoding, name))
        .transpose()
}

/// Resolve the collation of a comparison, accounting for planner commutation.
pub fn expr_compare_coll_seq<'h, 'a>(
    parse: &mut Parse<'_>,
    host: &'h mut dyn CollationHost,
    encoding: Encoding,
    expr: &Expr,
    table: impl Fn(TableId) -> DbResult<&'a Table>,
) -> DbResult<Option<ResolvedCollation<'h>>> {
    let (left, right) = if expr.flags.contains(ExprFlags::COMMUTED) {
        (&expr.right, &expr.left)
    } else {
        (&expr.left, &expr.right)
    };
    binary_compare_coll_seq(
        parse,
        host,
        encoding,
        operand(left.as_deref())?,
        right.as_deref(),
        table,
    )
}

pub(crate) fn expr_vector_size(expr: &Expr) -> DbResult<usize> {
    Ok(match original_opcode(expr) {
        TK_VECTOR => list(expr)?.0.len(),
        TK_SELECT => select(expr)?.result.0.len(),
        _ => 1,
    })
}

pub(crate) fn expr_is_vector(expr: &Expr) -> DbResult<bool> {
    Ok(expr_vector_size(expr)? > 1)
}

pub(crate) fn vector_field_subexpr(expr: &Expr, index: usize) -> DbResult<&Expr> {
    if expr_is_vector(expr)? {
        let items = match original_opcode(expr) {
            TK_SELECT => &select(expr)?.result,
            _ => list(expr)?,
        };
        field(items, index)
    } else if index == 0 || opcode(expr) == TK_ERROR {
        Ok(expr)
    } else {
        Err(internal("scalar expression field out of range"))
    }
}

fn vector_field_coll_expr(expr: &Expr, index: usize) -> DbResult<Option<&Expr>> {
    if original_opcode(expr) == TK_SELECT {
        Ok(None)
    } else {
        vector_field_subexpr(expr, index).map(Some)
    }
}

fn height_of_expr(expr: Option<&Expr>, height: &mut i32) {
    if let Some(expr) = expr {
        *height = (*height).max(expr.height);
    }
}

fn height_of_expr_list(list: &ExprList, height: &mut i32) {
    for item in &list.0 {
        height_of_expr(Some(&item.expr), height);
    }
}

fn height_of_select(mut term: Option<&Select>, height: &mut i32) {
    while let Some(select) = term {
        for expr in [&select.predicate, &select.having, &select.limit] {
            height_of_expr(expr.as_ref(), height);
        }
        for list in [&select.result, &select.group_by, &select.order_by] {
            height_of_expr_list(list, height);
        }
        term = select.prior.as_deref();
    }
}

pub(crate) fn select_expr_height(select: &Select) -> i32 {
    let mut height = 0;
    height_of_select(Some(select), &mut height);
    height
}

pub(crate) fn expr_check_height(
    parse: &mut Parse<'_>,
    height: i32,
    limit: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<()> {
    if height > limit {
        return Err(report_parse_error(
            parse,
            diagnostics,
            sql_error(format!(
                "Expression tree is too large (maximum depth {limit})"
            )),
        ));
    }
    Ok(())
}

fn expr_set_height(expr: &mut Expr) {
    let mut height = 0;
    height_of_expr(expr.left.as_deref(), &mut height);
    height_of_expr(expr.right.as_deref(), &mut height);
    match &expr.arguments {
        ExprArguments::Select(select) => height_of_select(Some(select), &mut height),
        ExprArguments::List(list) => {
            height_of_expr_list(list, &mut height);
            expr.flags
                .insert(ExprFlags(expr_list_flags(list).0 & ExprFlags::PROPAGATE.0));
        }
        ExprArguments::None => {}
    }
    expr.height = height.saturating_add(1);
}

pub(crate) fn expr_set_height_and_flags(
    parse: &mut Parse<'_>,
    expr: &mut Expr,
    limit: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<()> {
    if parse.errors == 0 {
        expr_set_height(expr);
        expr_check_height(parse, expr.height, limit, diagnostics)?;
    }
    Ok(())
}

pub(crate) fn expr_set_error_offset(expr: &mut Expr, offset: usize) {
    if !expr
        .flags
        .intersects(ExprFlags::INNER_ON.union(ExprFlags::OUTER_ON))
    {
        expr.origin = ExprOrigin::Offset(offset);
    }
}

pub(crate) fn expr_alloc(op: ExprOp, token: Option<Token<'_>>, unquote: bool) -> DbResult<Expr> {
    let mut expr = Expr::new(op, ExprOrigin::Offset(0));
    expr.aggregate_index = -1;
    if let Some(token) = token {
        expr.literal = ExprLiteral::Token(copy_bytes(token.bytes)?);
        if unquote {
            dequote_expr(&mut expr)?;
        }
    }
    Ok(expr)
}

pub(crate) fn expr(op: ExprOp, token: Option<&[u8]>) -> DbResult<Expr> {
    expr_alloc(
        op,
        Some(Token {
            bytes: token.map_or(b"", c_bytes),
            offset: 0,
        }),
        false,
    )
}

pub(crate) fn expr_int32(value: i32) -> DbResult<Expr> {
    let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
    expr.aggregate_index = -1;
    expr.flags = ExprFlags::LEAF.union(if value == 0 {
        ExprFlags::IS_FALSE
    } else {
        ExprFlags::IS_TRUE
    });
    // The shared immediate arm is nonnegative. Negative signed literals
    // retain their exact decimal token for the existing numeric decoders.
    if let Ok(value) = u32::try_from(value) {
        expr.flags.insert(ExprFlags::INT_VALUE);
        expr.literal = ExprLiteral::Integer(value);
    } else {
        let mut bytes = [0; 24];
        let len = int64_to_text(i64::from(value), &mut bytes)?;
        expr.literal = ExprLiteral::Token(copy_bytes(&bytes[..len])?);
    }
    Ok(expr)
}

pub(crate) fn expr_attach_subtrees(expr: &mut Expr, left: Option<Expr>, right: Option<Expr>) {
    for child in [&left, &right].into_iter().flatten() {
        expr.flags
            .insert(ExprFlags(child.flags.0 & ExprFlags::PROPAGATE.0));
    }
    expr.left = left.map(Box::new);
    expr.right = right.map(Box::new);
    expr_set_height(expr);
}

pub(crate) fn p_expr(
    parse: &mut Parse<'_>,
    op: ExprOp,
    left: Option<Expr>,
    right: Option<Expr>,
    max_height: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<Expr> {
    let mut expr = expr_alloc(op, None, false)?;
    expr_attach_subtrees(&mut expr, left, right);
    expr_check_height(parse, expr.height, max_height, diagnostics)?;
    Ok(expr)
}

pub(crate) fn p_expr_add_select(
    parse: &mut Parse<'_>,
    expr: &mut Expr,
    select: Select,
    max_height: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<()> {
    expr.arguments = ExprArguments::Select(Box::new(select));
    expr.flags
        .insert(ExprFlags::X_IS_SELECT.union(ExprFlags::SUBQUERY));
    expr_set_height_and_flags(parse, expr, max_height, diagnostics)
}

pub(crate) fn expr_add_collate_token(
    parse: &mut Parse<'_>,
    child: Expr,
    name: Token<'_>,
    unquote: bool,
    max_height: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<Expr> {
    if name.bytes.is_empty() || parse.errors != 0 {
        return Ok(child);
    }
    let mut expr = expr_alloc(ExprOp::Token(TK_COLLATE), Some(name), unquote)?;
    expr.flags.insert(ExprFlags::COLLATE.union(ExprFlags::SKIP));
    expr.height = child.height.saturating_add(1);
    expr.left = Some(Box::new(child));
    expr_check_height(parse, expr.height, max_height, diagnostics)?;
    Ok(expr)
}

pub(crate) fn expr_add_collate_string(
    parse: &mut Parse<'_>,
    child: Expr,
    name: &[u8],
    max_height: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<Expr> {
    expr_add_collate_token(
        parse,
        child,
        Token {
            bytes: c_bytes(name),
            offset: 0,
        },
        false,
        max_height,
        diagnostics,
    )
}

pub(crate) fn expr_deferred_delete(parse: &mut Parse<'_>, expr: Expr) -> DbResult<()> {
    defer_drop(parse, expr, expr_delete_nn)
}

fn defer_drop<T: Send + 'static>(parse: &mut Parse<'_>, value: T, delete: fn(T)) -> DbResult<()> {
    let code = fault_sim(300);
    if code != ResultCode::OK {
        delete(value);
        return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
    }
    if let Err(error) = parse.cleanup.try_reserve(1) {
        delete(value);
        return Err(error.into());
    }
    parse
        .cleanup
        .push(core::sqliteint::ParseCleanup::new(move || delete(value)));
    Ok(())
}

pub(crate) fn expr_and(
    parse: &mut Parse<'_>,
    left: Option<Expr>,
    right: Option<Expr>,
    max_height: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<Option<Expr>> {
    let (left, right) = match (left, right) {
        (Some(left), Some(right)) => (left, right),
        (left, right) => return Ok(left.or(right)),
    };
    let flags = left.flags.union(right.flags);
    let blockers = ExprFlags::INNER_ON
        .union(ExprFlags::OUTER_ON)
        .union(ExprFlags::HAS_FUNC);
    if flags.contains(ExprFlags::IS_FALSE)
        && !flags.intersects(blockers)
        && !parse.tail.mode.in_rename_object()
    {
        expr_deferred_delete(parse, left)?;
        expr_deferred_delete(parse, right)?;
        let mut folded = expr_int32(0)?;
        folded.op2 = 1;
        Ok(Some(folded))
    } else {
        p_expr(
            parse,
            ExprOp::Token(TK_AND),
            Some(left),
            Some(right),
            max_height,
            diagnostics,
        )
        .map(Some)
    }
}

fn name_error(prefix: &[u8], name: &[u8], suffix: &[u8]) -> DbError {
    let mut message = Vec::new();
    if let Err(error) = message.try_reserve_exact(
        prefix
            .len()
            .saturating_add(name.len())
            .saturating_add(suffix.len()),
    ) {
        return error.into();
    }
    message.extend_from_slice(prefix);
    message.extend_from_slice(name);
    message.extend_from_slice(suffix);
    DbError::from_bytes(ResultCode::ERROR, message)
}

pub(crate) fn check_function_arg_limit(
    parse: &Parse<'_>,
    argc: usize,
    name: &[u8],
    arg_limit: i32,
) -> DbResult<()> {
    if parse.nested == 0 && argc > arg_limit as usize {
        return Err(name_error(b"too many arguments on function ", name, b""));
    }
    Ok(())
}

pub(crate) fn expr_function(
    parse: &mut Parse<'_>,
    args: ExprList,
    name: Token<'_>,
    distinct: bool,
    arg_limit: i32,
    max_height: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<Expr> {
    if let Err(error) = check_function_arg_limit(parse, args.0.len(), name.bytes, arg_limit) {
        diagnostics.error_msg(parse, error.clone());
        diagnostics.record_error_byte_offset(Some(name.offset));
        return Err(error);
    }
    function_node(parse, args, name, distinct, max_height, diagnostics)
}

fn function_node(
    parse: &mut Parse<'_>,
    args: ExprList,
    name: Token<'_>,
    distinct: bool,
    max_height: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<Expr> {
    let mut expr = expr_alloc(ExprOp::Token(TK_FUNCTION), Some(name), true)?;
    expr_set_error_offset(&mut expr, name.offset);
    if !args.0.is_empty() {
        expr.arguments = ExprArguments::List(args);
    }
    expr.flags.insert(ExprFlags::HAS_FUNC);
    expr_set_height_and_flags(parse, &mut expr, max_height, diagnostics)?;
    if distinct {
        expr.flags.insert(ExprFlags::DISTINCT);
    }
    Ok(expr)
}

pub(crate) fn expr_order_by_aggregate_error(
    parse: &mut Parse<'_>,
    expr: &Expr,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbError {
    let error = match literal(expr) {
        Ok(name) => name_error(
            b"ORDER BY may not be used with non-aggregate ",
            c_bytes(name),
            b"()",
        ),
        Err(error) => error,
    };
    diagnostics.error_msg(parse, error.clone());
    diagnostics.record_error_offset_of_expr(expr);
    error
}

pub(crate) fn expr_add_function_order_by(
    parse: &mut Parse<'_>,
    expr: &mut Expr,
    order: ExprList,
    column_limit: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<()> {
    match &expr.arguments {
        ExprArguments::None => return defer_drop(parse, order, expr_list_delete_generic),
        ExprArguments::List(args) if args.0.is_empty() => {
            return defer_drop(parse, order, expr_list_delete_generic);
        }
        ExprArguments::List(_) => {}
        ExprArguments::Select(_) => return Err(internal("function arguments are a SELECT")),
    }
    if expr.is_window_function() {
        return Err(expr_order_by_aggregate_error(parse, expr, diagnostics));
    }
    if order.0.len() > column_limit as usize {
        let error = sql_error("too many terms in ORDER BY clause");
        diagnostics.error_msg(parse, error.clone());
        return Err(error);
    }
    let mut order_expr = expr_alloc(ExprOp::Token(TK_ORDER), None, false)?;
    order_expr.arguments = ExprArguments::List(order);
    order_expr.flags.insert(ExprFlags::FULL_SIZE);
    expr.left = Some(Box::new(order_expr));
    Ok(())
}

pub(crate) fn expr_function_usable(
    parse: &mut Parse<'_>,
    expr: &Expr,
    function: &FuncDef,
    flags: ConnectionFlags,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<()> {
    let from_ddl = expr.flags.contains(ExprFlags::FROM_DDL)
        || u32::from(parse.prep_flags) & PrepareFlags::FROM_DDL.0 != 0;
    let prohibited = function.flags & SQLITE_FUNC_DIRECT != 0
        || (function.flags & SQLITE_FUNC_UNSAFE != 0
            && !flags.contains(ConnectionFlags::TRUSTED_SCHEMA));
    if from_ddl && prohibited {
        let error = name_error(b"unsafe use of ", c_bytes(literal(expr)?), b"()");
        diagnostics.error_msg(parse, error.clone());
        diagnostics.record_error_offset_of_expr(expr);
        return Err(error);
    }
    Ok(())
}

pub(crate) fn expr_assign_var_number(
    parse: &mut Parse<'_>,
    alloc: &mut DbAllocator<'_, '_, '_>,
    expr: &mut Expr,
    limit: i32,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<()> {
    let name = literal(expr)?;
    let number = match assign_variable(parse, alloc, name, limit) {
        Ok(number) => number,
        Err(error) => {
            if error.code == ResultCode::ERROR {
                diagnostics.error_msg(parse, error.clone());
                diagnostics.record_error_offset_of_expr(expr);
            }
            return Err(error);
        }
    };
    expr.column_or_variable = number;
    if i32::from(number) > limit {
        let error = sql_error("too many SQL variables");
        diagnostics.error_msg(parse, error.clone());
        diagnostics.record_error_offset_of_expr(expr);
        return Err(error);
    }
    Ok(())
}

fn assign_variable(
    parse: &mut Parse<'_>,
    alloc: &mut DbAllocator<'_, '_, '_>,
    name: &[u8],
    limit: i32,
) -> DbResult<VariableNumber> {
    let invalid_number = || sql_error(format!("variable number must be between ?1 and ?{limit}"));
    let high = i32::from(parse.tail.variables);
    let (number, register_name) = match name {
        b"?" => (high + 1, false),
        [b'?', digits @ ..] if !digits.is_empty() => {
            let IntegerParse::Exact(number) = atoi64(digits, Encoding::Utf8) else {
                return Err(invalid_number());
            };
            if !(1..=i64::from(limit)).contains(&number) {
                return Err(invalid_number());
            }
            let number = number as i32;
            let already_named = |number: VariableNumber| {
                let index = number as usize;
                if let Some(&word) = parse.tail.variable_bitmap.get(index / 64) {
                    word & (1 << (index % 64)) != 0
                } else {
                    vlist_num_to_name(&parse.tail.variable_names, number).is_some()
                }
            };
            let id = VariableNumber::try_from(number).map_err(|_| invalid_number())?;
            (number, number > high || !already_named(id))
        }
        [b':' | b'@' | b'$' | b'#', ..] => {
            match vlist_name_to_num(&parse.tail.variable_names, name) {
                Some(number) => (i32::from(number), false),
                None => (high + 1, true),
            }
        }
        _ => return Err(internal("invalid SQL parameter token")),
    };
    let id = VariableNumber::try_from(number).map_err(|_| sql_error("too many SQL variables"))?;
    parse.tail.variables = parse.tail.variables.max(id);
    if register_name {
        vlist_add(alloc, &mut parse.tail.variable_names, name, id)?;
        let index = id as usize;
        if let Some(word) = parse.tail.variable_bitmap.get_mut(index / 64) {
            *word |= 1 << (index % 64);
        }
    }
    Ok(id)
}

pub(crate) fn expr_delete_nn(mut expr: Expr) {
    // Avoid a recursive drop down a chain of unary operators.
    while let Some(left) = expr.left.take() {
        expr = *left;
    }
}

pub(crate) fn expr_unmap_and_delete(
    parse: &mut Parse<'_>,
    expr: Expr,
    unmap: impl FnOnce(&mut Parse<'_>, &Expr),
) {
    if parse.tail.mode.in_rename_object() {
        unmap(parse, &expr);
    }
    expr_delete_nn(expr);
}

fn zero_item(expr: Expr) -> ExprListItem {
    ExprListItem {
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
    }
}

fn expr_list_append_new(expr: Expr) -> DbResult<ExprList> {
    let mut list = Vec::new();
    list.try_reserve_exact(4)?;
    list.push(zero_item(expr));
    Ok(ExprList(list))
}

fn expr_list_append_grow(list: &mut ExprList) -> DbResult<()> {
    list.0.try_reserve_exact(list.0.capacity().max(1))?;
    Ok(())
}

pub(crate) fn expr_list_append(list: &mut ExprList, expr: Expr) -> DbResult<()> {
    if list.0.capacity() == 0 {
        *list = expr_list_append_new(expr)?;
    } else {
        if list.0.len() == list.0.capacity() {
            if let Err(error) = expr_list_append_grow(list) {
                expr_list_delete_generic(mem::take(list));
                return Err(error);
            }
        }
        list.0.push(zero_item(expr));
    }
    Ok(())
}

pub(crate) fn expr_list_set_sort_order(
    list: &mut ExprList,
    descending: bool,
    nulls_last: Option<bool>,
) {
    if let Some(item) = list.0.last_mut() {
        item.sort_flags = if descending {
            SortFlags::DESC
        } else {
            SortFlags::default()
        };
        item.explicit_nulls_order = nulls_last.is_some();
        if nulls_last.is_some_and(|last| last != descending) {
            item.sort_flags.insert(SortFlags::BIG_NULL);
        }
    }
}

pub(crate) fn expr_list_set_name<'sql>(
    parse: &mut Parse<'sql>,
    list: &mut ExprList,
    token: Token<'sql>,
    unquote: bool,
    identity: Option<ExprListId>,
) -> DbResult<()> {
    let index = list
        .0
        .len()
        .checked_sub(1)
        .ok_or_else(|| internal("empty named expression list"))?;
    let item = &mut list.0[index];
    let mut name = copy_bytes(token.bytes)?.into_vec();
    if unquote {
        dequote(&mut name)?;
        if parse.tail.mode.in_rename_object() {
            let list = identity
                .ok_or_else(|| internal("rename expression list has no stable identity"))?;
            let item =
                u16::try_from(index).map_err(|_| internal("expression list index out of range"))?;
            parse
                .tail
                .rename_tokens
                .map(RenameTarget::ExpressionListName { list, item }, token)?;
        }
    }
    item.name = Some(name.into_boxed_slice());
    item.name_kind = ExprNameKind::Name;
    Ok(())
}

pub(crate) fn expr_list_set_span(list: &mut ExprList, span: &[u8]) -> DbResult<()> {
    let item = list
        .0
        .last_mut()
        .ok_or_else(|| internal("empty expression list for span"))?;
    if item.name.is_none() {
        let start = span
            .iter()
            .position(|&byte| !is_space(byte))
            .unwrap_or(span.len());
        let end = span
            .iter()
            .rposition(|&byte| !is_space(byte))
            .map_or(start, |index| index + 1);
        item.name = Some(copy_bytes(&span[start..end])?);
        item.name_kind = ExprNameKind::Span;
    }
    Ok(())
}

pub(crate) fn expr_list_check_length(
    parse: &mut Parse<'_>,
    list: &ExprList,
    limit: i32,
    object: &str,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<()> {
    if list.0.len() > limit as usize {
        return Err(report_parse_error(
            parse,
            diagnostics,
            sql_error(format!("too many columns in {object}")),
        ));
    }
    Ok(())
}

fn expr_list_delete_generic(list: ExprList) {
    for item in list.0 {
        expr_delete_nn(item.expr);
    }
}

pub(crate) fn expr_list_flags(list: &ExprList) -> ExprFlags {
    list.0.iter().fold(ExprFlags::default(), |flags, item| {
        flags.union(item.expr.flags)
    })
}

pub(crate) fn is_true_or_false(token: &[u8]) -> ExprFlags {
    if c_bytes(token).eq_ignore_ascii_case(b"true") {
        ExprFlags::IS_TRUE
    } else if c_bytes(token).eq_ignore_ascii_case(b"false") {
        ExprFlags::IS_FALSE
    } else {
        ExprFlags::default()
    }
}

pub(crate) fn expr_list_to_values(
    parse: &mut Parse<'_>,
    width: usize,
    list: ExprList,
    diagnostics: &mut dyn DiagnosticHost,
) -> DbResult<Select> {
    let mut prior = None;
    for item in list.0 {
        let count = match &item.expr.arguments {
            ExprArguments::List(row) if opcode(&item.expr) == TK_VECTOR => row.0.len(),
            _ => 1,
        };
        if count != width {
            let plural = if count > 1 { "s" } else { "" };
            return Err(report_parse_error(
                parse,
                diagnostics,
                sql_error(format!(
                    "IN(...) element has {count} term{plural} - expected {width}"
                )),
            ));
        }
        let ExprArguments::List(result) = item.expr.arguments else {
            return Err(internal("VALUES row is not a vector"));
        };
        let mut select = select_new(
            parse,
            SelectSpec {
                result: Some(result),
                sources: SrcList::default(),
                predicate: None,
                group_by: ExprList::default(),
                having: None,
                order_by: ExprList::default(),
                flags: SelectFlags::VALUES,
                limit: None,
            },
        )?;
        if prior.is_some() {
            select.compound_op = Some(CompoundOp::UnionAll);
            select.prior = prior;
        }
        prior = Some(Box::new(select));
    }
    let mut values = prior.ok_or_else(|| internal("empty IN row list"))?;
    if values.prior.is_some() {
        values.flags.insert(SelectFlags::MULTI_VALUE);
    }
    Ok(*values)
}

pub(crate) fn expr_for_vector_field(
    vector: &Expr,
    index: usize,
    copy: &mut AstCopy<'_>,
    project: impl FnOnce(usize) -> DbResult<Expr>,
) -> DbResult<Expr> {
    if opcode(vector) == TK_SELECT {
        // All projections from the same occurrence must use the same materialization.
        return project(index);
    }
    let field = if opcode(vector) == TK_VECTOR {
        field(list(vector)?, index)?
    } else {
        vector_field_subexpr(vector, index)?
    };
    copy.expr_dup(field, false)
}

/// SELECT assignments remain owned by the SET list until the statement is bound.
pub(crate) fn expr_list_append_vector(
    context: &mut CompileContext<'_, '_, '_>,
    assignments: &mut ExprList,
    names: IdList,
    mut vector: Expr,
    copy: &mut AstCopy<'_>,
    rename_lists: Option<(IdListId, ExprListId)>,
    unmap: impl FnOnce(&mut Parse<'_>, &Expr),
) -> DbResult<()> {
    let count = names.0.len();
    let from_select = opcode(&vector) == TK_SELECT;
    if !from_select {
        let width = expr_vector_size(&vector)?;
        if width != count {
            return context.with_diagnostics(|parse, diagnostics| {
                let error = report_parse_error(
                    parse,
                    diagnostics,
                    sql_error(format!("{count} columns assigned {width} values")),
                );
                expr_unmap_and_delete(parse, vector, unmap);
                Err(error)
            });
        }
    }
    let mode = context.tail().mode;
    let rename_lists = match (mode, rename_lists) {
        (ParseMode::Rename, None) => {
            return Err(internal("rename assignment lists have no stable identity"));
        }
        (mode, lists) if mode.in_rename_object() => lists,
        _ => None,
    };
    assignments.0.try_reserve(count)?;
    let first = assignments.0.len();
    let mut append = |context: &mut CompileContext<'_, '_, '_>, index, name: IdListItem, expr| {
        if let Some((source, destination)) = rename_lists {
            let item = |index| {
                u16::try_from(index)
                    .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many assigned columns"))
            };
            let from = RenameTarget::Identifier {
                list: source,
                item: item(index)?,
            };
            let to = RenameTarget::ExpressionListName {
                list: destination,
                item: item(assignments.0.len())?,
            };
            context.with_parse(|parse| {
                crate::alter::sqlite3_rename_token_remap(parse, from, Some(to));
                Ok(())
            })?;
        }
        let mut item = zero_item(expr);
        item.name = Some(name.name);
        assignments.0.push(item);
        Ok::<_, DbError>(())
    };
    if from_select {
        select(&vector)?;
        // Negative slots identify an unbound RHS by its first position in SET.
        let group = !i32::try_from(first)
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many assigned columns"))?;
        let last = count
            .checked_sub(1)
            .ok_or_else(|| internal("invalid vector assignment width"))?;
        let last = i16::try_from(last)
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many assigned columns"))?;
        for (column, name) in (0..=last).zip(names.0) {
            let mut projection = Expr::new(ExprOp::Token(TK_SELECT_COLUMN), vector.origin);
            projection.flags = ExprFlags::FULL_SIZE.union(ExprFlags::SUBQUERY);
            projection.table_or_register = group;
            projection.column_or_variable = column;
            projection.detail = ExprDetail::RegisterCount(count as u32);
            append(context, column as usize, name, projection)?;
        }
        assignments.0[first].expr.right = Some(Box::new(vector));
        return Ok(());
    }

    let moved = if mode.in_rename_object() && opcode(&vector) == TK_VECTOR {
        match mem::take(&mut vector.arguments) {
            ExprArguments::List(list) => Some(list.0.into_iter()),
            _ => return Err(internal("missing vector assignment fields")),
        }
    } else {
        None
    };
    let result = (|| {
        let mut moved = moved;
        for (index, name) in names.0.into_iter().enumerate() {
            let term = if let Some(fields) = &mut moved {
                fields
                    .next()
                    .ok_or_else(|| internal("missing vector assignment field"))?
                    .expr
            } else {
                expr_for_vector_field(&vector, index, copy, |_| {
                    Err(internal("unexpected SELECT projection"))
                })?
            };
            append(context, index, name, term)?;
        }
        Ok(())
    })();
    context.with_parse(|parse| {
        expr_unmap_and_delete(parse, vector, unmap);
        result
    })
}

fn is_unbound_select_assignment(expr: &Expr) -> bool {
    opcode(expr) == TK_SELECT_COLUMN && expr.table_or_register < 0
}

/// Bind deferred SET-list subqueries in the UPDATE's name-resolution scope.
/// The resolver expands wildcards and binds result fields. Projection code
/// generation, not binding, reports a mismatch with the destination width.
pub(crate) fn bind_vector_assignments(
    context: &mut CompileContext<'_, '_, '_>,
    assignments: &mut ExprList,
    mut duplicate_expr: impl FnMut(&Expr) -> DbResult<Expr>,
) -> DbResult<()> {
    let mut groups = HashMap::new();
    for item in &mut assignments.0 {
        let expr = &mut item.expr;
        if !is_unbound_select_assignment(expr) || expr.right.is_none() {
            continue;
        }
        let ExprDetail::RegisterCount(expected) = expr.detail else {
            return Err(internal("missing SELECT assignment width"));
        };
        let width = u16::try_from(expected)
            .ok()
            .and_then(NonZeroU16::new)
            .ok_or_else(|| internal("invalid SELECT assignment width"))?;
        let rhs = expr
            .right
            .take()
            .ok_or_else(|| internal("missing SELECT assignment body"))?;
        let query = select(&rhs)?;
        let prepared = SelectFlags::EXPANDED.union(SelectFlags::RESOLVED);
        if !query.flags.contains(prepared) {
            return Err(internal("vector assignment SELECT is not prepared"));
        }
        let projections = context.project_owned_select_row(*rhs, width, &mut duplicate_expr)?;
        let mut fields = Vec::new();
        fields.try_reserve_exact(projections.len())?;
        fields.extend(projections.into_iter().map(|expr| (Some(expr), 0)));
        groups.try_reserve(1)?;
        if groups.insert(expr.table_or_register, (expected, fields)).is_some() {
            return Err(internal("duplicate SELECT assignment body"));
        }
    }
    for index in 0..assignments.0.len() {
        let (prior, current) = assignments.0.split_at_mut(index);
        let expr = &mut current[0].expr;
        if is_unbound_select_assignment(expr) {
            let (expected, fields) = groups
                .get_mut(&expr.table_or_register)
                .ok_or_else(|| internal("missing SELECT assignment body"))?;
            let field = usize::try_from(expr.column_or_variable)
                .map_err(|_| internal("invalid SELECT assignment field"))?;
            let (projection, first_use) = fields
                .get_mut(field)
                .filter(|_| matches!(expr.detail, ExprDetail::RegisterCount(n) if n == *expected))
                .ok_or_else(|| internal("invalid SELECT assignment field"))?;
            *expr = if let Some(projection) = projection.take() {
                *first_use = index;
                projection
            } else {
                duplicate_expr(&prior[*first_use].expr)?
            };
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExprStorage {
    Full,
    Reduced,
    TokenOnly,
}

fn expr_struct_size(expr: &Expr) -> ExprStorage {
    if expr.flags.contains(ExprFlags::TOKEN_ONLY) {
        ExprStorage::TokenOnly
    } else if expr.flags.contains(ExprFlags::REDUCED) {
        ExprStorage::Reduced
    } else {
        ExprStorage::Full
    }
}

fn duped_expr_struct_size(expr: &Expr, reduce: bool) -> ExprStorage {
    if !reduce || expr.flags.contains(ExprFlags::FULL_SIZE) {
        ExprStorage::Full
    } else if expr.left.is_some()
        || expr.right.is_some()
        || !matches!(expr.arguments, ExprArguments::None)
    {
        ExprStorage::Reduced
    } else {
        ExprStorage::TokenOnly
    }
}

/// Deep copies keep logical table and CTE identities. The CTE owner must
/// account for each copied FROM reference in its shared use count.
pub(crate) struct AstCopy<'a> {
    retain_cte_use: &'a mut dyn FnMut(CteUseId) -> DbResult<()>,
    allocate_expr_id: &'a mut dyn FnMut() -> DbResult<ExprId>,
    materializations: Option<&'a mut Vec<Materialization>>,
}

impl<'a> AstCopy<'a> {
    /// The allocator shares the identity space of the original window owners.
    pub(crate) fn new(
        retain_cte_use: &'a mut dyn FnMut(CteUseId) -> DbResult<()>,
        allocate_expr_id: &'a mut dyn FnMut() -> DbResult<ExprId>,
    ) -> Self {
        Self {
            retain_cte_use,
            allocate_expr_id,
            materializations: None,
        }
    }

    pub(crate) fn expr_list_dup_with_materializations(
        &mut self,
        list: &ExprList,
        materializations: &mut Vec<Materialization>,
    ) -> DbResult<ExprList> {
        AstCopy {
            retain_cte_use: self.retain_cte_use,
            allocate_expr_id: self.allocate_expr_id,
            materializations: Some(materializations),
        }
        .expr_list_dup(list, false)
    }

    pub(crate) fn expr_dup(&mut self, expr: &Expr, reduce: bool) -> DbResult<Expr> {
        self.copy_expr(expr, reduce)
    }

    fn copy_expr(&mut self, expr: &Expr, reduce: bool) -> DbResult<Expr> {
        // The C packed allocation (EdupBuf) is replaced by ordinary ownership;
        // only its logical full/reduced/token-only semantics survive.
        let source_size = expr_struct_size(expr);
        let dest_size = duped_expr_struct_size(expr, reduce);
        let mut copy = Expr::new(expr.op, ExprOrigin::Offset(0));
        copy.affinity = expr.affinity;
        copy.op2 = expr.op2;
        copy.flags = expr.flags;
        copy.flags.remove(
            ExprFlags::REDUCED
                .union(ExprFlags::TOKEN_ONLY)
                .union(ExprFlags::STATIC),
        );
        copy.flags.insert(match dest_size {
            ExprStorage::Full => ExprFlags::default(),
            ExprStorage::Reduced => ExprFlags::REDUCED,
            ExprStorage::TokenOnly => ExprFlags::TOKEN_ONLY,
        });
        copy.literal = match &expr.literal {
            ExprLiteral::None => ExprLiteral::None,
            ExprLiteral::Token(token) => ExprLiteral::Token(copy_bytes(c_bytes(token))?),
            ExprLiteral::Integer(value) => ExprLiteral::Integer(*value),
        };
        copy.height =
            if source_size == ExprStorage::TokenOnly || dest_size == ExprStorage::TokenOnly {
                0
            } else {
                expr.height
            };
        if source_size == ExprStorage::Full && dest_size == ExprStorage::Full {
            copy.table_or_register = expr.table_or_register;
            copy.column_or_variable = expr.column_or_variable;
            copy.aggregate_index = expr.aggregate_index;
            copy.origin = expr.origin;
            copy.aggregate = expr.aggregate;
            copy.detail = match &expr.detail {
                ExprDetail::None => ExprDetail::None,
                ExprDetail::Table(id) => ExprDetail::Table(*id),
                ExprDetail::RegisterCount(width) => ExprDetail::RegisterCount(*width),
                ExprDetail::Subroutine { entry, ret } => ExprDetail::Subroutine {
                    entry: *entry,
                    ret: *ret,
                },
                ExprDetail::Window(window) => {
                    let owner = (self.allocate_expr_id)()?;
                    ExprDetail::Window(Box::new(self.copy_window(window, Some(owner))?))
                }
            };
        }
        if super::analysis_subqueries::occurrence(expr).is_some() && dest_size == ExprStorage::Full
        {
            super::analysis_subqueries::assign_occurrence(&mut copy, (self.allocate_expr_id)()?)?;
        }
        if source_size != ExprStorage::TokenOnly
            && dest_size != ExprStorage::TokenOnly
            && !expr.flags.contains(ExprFlags::LEAF)
        {
            copy.arguments = match &expr.arguments {
                ExprArguments::None => ExprArguments::None,
                ExprArguments::List(list) => ExprArguments::List(
                    self.expr_list_dup(list, reduce && opcode(expr) != TK_ORDER)?,
                ),
                ExprArguments::Select(select) => {
                    ExprArguments::Select(Box::new(self.select_dup(select, reduce)?))
                }
            };
            copy.left = expr
                .left
                .as_deref()
                .map(|left| self.copy_expr(left, reduce).map(Box::new))
                .transpose()?;
            copy.right = expr
                .right
                .as_deref()
                .map(|right| self.copy_expr(right, reduce).map(Box::new))
                .transpose()?;
        }
        Ok(copy)
    }

    pub(crate) fn duplicate_update_from_assignment(
        &mut self,
        assignments: &mut ExprList,
        position: usize,
    ) -> DbResult<Expr> {
        let source = assignments
            .0
            .get(position)
            .ok_or_else(|| internal("missing UPDATE FROM assignment"))?;
        if !is_unbound_select_assignment(&source.expr) {
            return self.expr_dup(&source.expr, false);
        }
        // Move the RHS from SET field zero to the first field actually projected.
        let first = (!source.expr.table_or_register) as usize;
        let rhs = assignments
            .0
            .get_mut(first)
            .ok_or_else(|| internal("invalid SELECT assignment group"))?
            .expr
            .right
            .take();
        let mut projection = self.expr_dup(&assignments.0[position].expr, false)?;
        projection.right = rhs;
        Ok(projection)
    }

    pub(crate) fn expr_list_dup(&mut self, list: &ExprList, reduce: bool) -> DbResult<ExprList> {
        let mut result = Vec::new();
        result.try_reserve_exact(list.0.len())?;
        let mut copied_groups = HashMap::new();
        for item in &list.0 {
            let mut expr = self.expr_dup(&item.expr, reduce)?;
            if opcode(&expr) == TK_SELECT_COLUMN
                && matches!(expr.detail, ExprDetail::RegisterCount(_))
                && !is_unbound_select_assignment(&expr)
            {
                let old = expr.table_or_register;
                let new = if let Some(&copied) = copied_groups.get(&old) {
                    copied
                } else {
                    let copied = self.duplicate_materialization(old, reduce)?;
                    copied_groups.try_reserve(1)?;
                    copied_groups.insert(old, copied);
                    copied
                };
                expr.table_or_register = new;
            }
            result.push(ExprListItem {
                expr,
                name: copy_name(&item.name)?,
                ..*item
            });
        }
        Ok(ExprList(result))
    }

    fn duplicate_materialization(&mut self, slot: i32, reduce: bool) -> DbResult<i32> {
        let index =
            usize::try_from(slot).map_err(|_| internal("invalid SELECT materialization slot"))?;
        let source = self
            .materializations
            .as_ref()
            .and_then(|slots| slots.get(index))
            .map(|(query, _)| Rc::clone(query))
            .ok_or_else(|| internal("missing SELECT materialization in expression list copy"))?;
        let query = Rc::new(self.expr_dup(&source, reduce)?);
        let slots = self
            .materializations
            .as_mut()
            .ok_or_else(|| internal("missing SELECT materialization store"))?;
        let index = i32::try_from(slots.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many split SELECT assignments"))?;
        slots.try_reserve(1)?;
        slots.push((query, None));
        Ok(index)
    }

    pub(crate) fn with_dup(&mut self, with: &With) -> DbResult<With> {
        let mut ctes = Vec::new();
        ctes.try_reserve_exact(with.ctes.len())?;
        for cte in &with.ctes {
            ctes.push(Cte {
                name: copy_bytes(&cte.name)?,
                columns: self.expr_list_dup(&cte.columns, false)?,
                query: Box::new(self.select_dup(&cte.query, false)?),
                circular_error: None,
                usage: None,
                materialization: cte.materialization,
            });
        }
        Ok(With {
            ctes,
            outermost_view: false,
        })
    }

    pub(crate) fn src_list_dup(&mut self, list: &SrcList, reduce: bool) -> DbResult<SrcList> {
        let mut result = Vec::new();
        result.try_reserve_exact(list.0.len())?;
        for item in &list.0 {
            result.push(self.src_item_dup(item, reduce)?);
        }
        Ok(SrcList(result))
    }

    pub(crate) fn src_item_dup(&mut self, item: &SrcItem, reduce: bool) -> DbResult<SrcItem> {
            let binding = match &item.binding {
                SourceBinding::Unqualified => SourceBinding::Unqualified,
                SourceBinding::Database(name) => SourceBinding::Database(copy_bytes(name)?),
                SourceBinding::FixedSchema(id) => SourceBinding::FixedSchema(*id),
                SourceBinding::Subquery(subquery) => SourceBinding::Subquery(Subquery {
                    select: Box::new(self.select_dup(&subquery.select, reduce)?),
                    ..*subquery
                }),
            };
            let arguments = match &item.arguments {
                SourceArguments::None => SourceArguments::None,
                SourceArguments::IndexedBy { name, index } => SourceArguments::IndexedBy {
                    name: copy_bytes(name)?,
                    index: *index,
                },
                SourceArguments::TableFunction(list) => {
                    SourceArguments::TableFunction(self.expr_list_dup(list, reduce)?)
                }
                SourceArguments::ValuesRowCount(count) => SourceArguments::ValuesRowCount(*count),
            };
            let on_or_using = match &item.on_or_using {
                OnOrUsing::None => OnOrUsing::None,
                OnOrUsing::On(expr) => OnOrUsing::On(Box::new(self.expr_dup(expr, reduce)?)),
                OnOrUsing::Using(list) => OnOrUsing::Using(id_list_dup(list)?),
            };
            if let Some(id) = item.cte_use {
                (self.retain_cte_use)(id)?;
            }
            Ok(SrcItem {
                name: copy_name(&item.name)?,
                alias: copy_name(&item.alias)?,
                arguments,
                binding,
                on_or_using,
                ..*item
            })
    }

    pub(crate) fn select_dup(&mut self, select: &Select, reduce: bool) -> DbResult<Select> {
        let mut next = Some(select);
        let mut root = None;
        let mut tail = &mut root;
        while let Some(term) = next {
            let window_defs = crate::window::window_list_dup(&term.window_defs, |window| {
                self.copy_window(window, None)
            })?;
            let mut copy = Box::new(Select {
                result: self.expr_list_dup(&term.result, reduce)?,
                source: self.src_list_dup(&term.source, reduce)?,
                predicate: self.copy_optional(&term.predicate, reduce)?,
                group_by: self.expr_list_dup(&term.group_by, reduce)?,
                having: self.copy_optional(&term.having, reduce)?,
                order_by: self.expr_list_dup(&term.order_by, reduce)?,
                limit: self.copy_optional(&term.limit, reduce)?,
                with: term
                    .with
                    .as_ref()
                    .map(|with| self.with_dup(with))
                    .transpose()?,
                window_defs,
                window_exprs: Vec::new(),
                prior: None,
                limit_register: None,
                offset_register: None,
                ..*term
            });
            if !term.window_exprs.is_empty() {
                gather_select_windows(&mut copy)?;
            }
            tail = &mut tail.insert(copy).prior;
            next = term.prior.as_deref();
        }
        root.map(|select| *select)
            .ok_or_else(|| internal("missing SELECT to duplicate"))
    }

    fn copy_optional(&mut self, expr: &Option<Expr>, reduce: bool) -> DbResult<Option<Expr>> {
        expr.as_ref()
            .map(|expr| self.expr_dup(expr, reduce))
            .transpose()
    }

    fn copy_window(&mut self, window: &Window, owner: Option<ExprId>) -> DbResult<Window> {
        Ok(Window {
            name: copy_name(&window.name)?,
            base: copy_name(&window.base)?,
            partition: self.expr_list_dup(&window.partition, false)?,
            order_by: self.expr_list_dup(&window.order_by, false)?,
            start: self.copy_bound(&window.start)?,
            end: self.copy_bound(&window.end)?,
            filter: window
                .filter
                .as_deref()
                .map(|expr| self.expr_dup(expr, false).map(Box::new))
                .transpose()?,
            owner,
            app_cursor: None,
            app_register: None,
            partition_registers: None,
            buffer_columns: 0,
            one_register: None,
            start_rowid: None,
            end_rowid: None,
            ..*window
        })
    }

    fn copy_bound(&mut self, bound: &FrameBound) -> DbResult<FrameBound> {
        Ok(match bound {
            FrameBound::Unbounded => FrameBound::Unbounded,
            FrameBound::Current => FrameBound::Current,
            FrameBound::Preceding(expr) => {
                FrameBound::Preceding(Box::new(self.expr_dup(expr, false)?))
            }
            FrameBound::Following(expr) => {
                FrameBound::Following(Box::new(self.expr_dup(expr, false)?))
            }
        })
    }
}

fn copy_name(name: &Option<Box<[u8]>>) -> DbResult<Option<Box<[u8]>>> {
    name.as_deref().map(copy_bytes).transpose()
}

pub(crate) fn id_list_dup(list: &IdList) -> DbResult<IdList> {
    let mut ids = Vec::new();
    ids.try_reserve_exact(list.0.len())?;
    for item in &list.0 {
        ids.push(IdListItem {
            name: copy_bytes(&item.name)?,
        });
    }
    Ok(IdList(ids))
}

#[derive(Default)]
struct GatherWindows<'a> {
    head: Option<&'a Window>,
    owners: Vec<ExprId>,
    multi_part: bool,
}

fn bound_expr(bound: &FrameBound) -> Option<&Expr> {
    match bound {
        FrameBound::Preceding(expr) | FrameBound::Following(expr) => Some(expr),
        FrameBound::Unbounded | FrameBound::Current => None,
    }
}

impl<'a> GatherWindows<'a> {
    fn link(&mut self, window: &'a Window) -> DbResult<()> {
        if let Some(head) = self.head {
            let same_part =
                expr_list_compare(Some(&head.partition), Some(&window.partition), None)?
                    == ExprListComparison::Equal;
            if !same_part {
                self.multi_part = true;
                return Ok(());
            }
            if head.frame != window.frame || head.exclude != window.exclude {
                return Ok(());
            }
            for (head, other) in [(&head.start, &window.start), (&head.end, &window.end)] {
                if mem::discriminant(head) != mem::discriminant(other)
                    || expr_compare(None, bound_expr(head), bound_expr(other), None)?
                        != ExprComparison::Equal
                {
                    return Ok(());
                }
            }
            if expr_list_compare(Some(&head.order_by), Some(&window.order_by), None)?
                != ExprListComparison::Equal
            {
                return Ok(());
            }
        }
        let owner = window
            .owner
            .ok_or_else(|| internal("copied window has no owner"))?;
        self.owners.try_reserve(1)?;
        self.owners.push(owner);
        self.head = Some(window);
        Ok(())
    }

    fn visit_expr(&mut self, mut node: &'a Expr) -> DbResult<()> {
        loop {
            let window = match &node.detail {
                ExprDetail::Window(window) => Some(window.as_ref()),
                _ => None,
            };
            if opcode(node) == TK_FUNCTION
                && node.flags.contains(ExprFlags::WIN_FUNC)
                && node.is_window_function()
            {
                if let Some(window) = window {
                    self.link(window)?;
                }
            }
            if node
                .flags
                .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
            {
                return Ok(());
            }
            if let Some(left) = node.left.as_deref() {
                self.visit_expr(left)?;
            }
            if let Some(right) = node.right.as_deref() {
                node = right;
                continue;
            }
            match &node.arguments {
                // Every nested SELECT and compound term owns its own window list.
                ExprArguments::Select(_) => return Ok(()),
                ExprArguments::List(list) => self.visit_list(list)?,
                ExprArguments::None => {}
            }
            if let Some(window) = window {
                self.visit_list(&window.order_by)?;
                self.visit_list(&window.partition)?;
                for expr in [
                    window.filter.as_deref(),
                    bound_expr(&window.start),
                    bound_expr(&window.end),
                ]
                .into_iter()
                .flatten()
                {
                    self.visit_expr(expr)?;
                }
            }
            return Ok(());
        }
    }

    fn visit_list(&mut self, list: &'a ExprList) -> DbResult<()> {
        for item in &list.0 {
            self.visit_expr(&item.expr)?;
        }
        Ok(())
    }
}

fn gather_select_windows(select: &mut Select) -> DbResult<()> {
    let mut windows = GatherWindows::default();
    windows.visit_list(&select.result)?;
    // An ordinal GROUP BY can copy a result window, but that copy must
    // remain unlinked so it is diagnosed as misuse rather than rewritten.
    for expr in [&select.predicate, &select.having].into_iter().flatten() {
        windows.visit_expr(expr)?;
    }
    windows.visit_list(&select.order_by)?;
    if let Some(limit) = &select.limit {
        windows.visit_expr(limit)?;
    }
    for source in &select.source.0 {
        if let SourceArguments::TableFunction(list) = &source.arguments {
            windows.visit_list(list)?;
        }
    }
    let GatherWindows {
        mut owners,
        multi_part,
        ..
    } = windows;
    owners.reverse();
    select.window_exprs = owners;
    if multi_part {
        select.flags.insert(SelectFlags::MULTI_PART);
    }
    Ok(())
}

pub(crate) struct VectorRegister<'a> {
    pub(crate) expr: &'a Expr,
    pub(crate) register: Register,
    pub(crate) temporary: Option<Register>,
    pub(crate) ignore_collation: bool,
}

pub(crate) fn expr_vector_register<'a>(
    expr: &'a Expr,
    index: usize,
    subselect: Option<Register>,
    eval: impl FnOnce(&Expr) -> DbResult<(Register, Option<Register>)>,
) -> DbResult<VectorRegister<'a>> {
    let (field, ignore_collation) = match vector_field_coll_expr(expr, index)? {
        Some(field) => (field, false),
        None => (field(&select(expr)?.result, index)?, true),
    };
    let base = match subselect {
        Some(base) => Some(base),
        None if opcode(expr) == TK_REGISTER => {
            Some(Operand::Int(expr.table_or_register).as_register()?)
        }
        None => None,
    };
    let (register, temporary) = if let Some(base) = base {
        let register = u32::try_from(index)
            .ok()
            .and_then(|index| base.0.checked_add(index))
            .filter(|&register| i32::try_from(register).is_ok())
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "VDBE register range is too large"))?;
        (Register(register), None)
    } else {
        eval(field)?
    };
    Ok(VectorRegister {
        expr: field,
        register,
        temporary,
        ignore_collation,
    })
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::expr::emit::{ExprEmitServices, ExprEmitter};
    use core::malloc::{DbMemory, Heap};
    use core::printf::ErrorOffset;
    use core::sqliteint::SQLITE_NULLEQ;
    use core::sqliteint::{
        AggInfo, AggInfoId, AuthorizerDecision, AuthorizerRequest, CollationRegistry, ConnectionId, ConnectionView,
        DbId, FrameExclude, FunctionResolution, Index, IndexId, IndexSample, InterruptFlag,
        Materialization as CteMaterialization, OpenState, ParseTail, SchemaInitInfo, SelectId,
        SqlHost, StatementId, Trigger, TriggerId, TriggerStepKind, Value, VirtualTableId,
        WindowFrame,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use core::vdbemem::Mem;
    use std::{
        borrow::Cow,
        cell::{Cell, RefCell},
        num::NonZeroU32,
        rc::Rc,
        sync::Arc,
    };
    use syntax::parse::{
        part_01::parser_add_expr_id_list_term, TK_ASTERISK, TK_EQ, TK_IS, TK_ISNOT, TK_LE, TK_LT,
    };
    use vm::vdbe::{HaltContext, HaltOutcome, TriggerCounters};
    use vm::{Opcode, Step, VmHost, VmState};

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
    pub(crate) struct Host {
        offset: ErrorOffset,
        suppress: bool,
        schema_load: SchemaInitInfo,
        interrupt: InterruptFlag,
        pub(crate) registry: CollationRegistry,
        pub(crate) needed: Rc<RefCell<Vec<Box<[u8]>>>>,
    }

    impl DiagnosticHost for Host {
        fn error_msg(&mut self, parse: &mut Parse<'_>, error: DbError) {
            core::util::error_msg(parse, &mut self.offset, self.suppress, false, |_| {
                Ok(Cow::Owned(error.message_bytes().to_vec()))
            })
            .unwrap();
        }

        unused_callbacks! {
            fn report_error(&mut self, _: ResultCode, _: u32, _: &str) -> ResultCode;
            fn corrupt_error(&mut self, _: u32) -> ResultCode;
            fn misuse_error(&mut self, _: u32) -> ResultCode;
            fn cantopen_error(&mut self, _: u32) -> ResultCode;
            fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()>;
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

    impl CollationHost for Host {
        fn find_coll_seq(
            &mut self,
            encoding: Encoding,
            name: Option<&[u8]>,
            mode: CollationLookupMode,
        ) -> DbResult<CollationLookup<'_>> {
            self.registry.find_coll_seq(encoding, name.unwrap_or(b"BINARY"), mode)
        }

        fn locate_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            name: &[u8],
            loading: SchemaLoadState,
        ) -> DbResult<CollationLookup<'_>> {
            self.registry.locate_coll_seq(Encoding::Utf8, name, loading, |_, _, name| {
                self.needed.borrow_mut().push(name.into());
                Ok(())
            })
        }

        fn expr_coll_seq(
            &mut self,
            parse: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<Option<ResolvedCollation<'_>>> {
            expr_coll_seq(parse, self, Encoding::Utf8, Some(expr), no_table)
        }

        fn expr_nn_coll_seq(
            &mut self,
            parse: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            expr_nn_coll_seq(parse, self, Encoding::Utf8, Some(expr), no_table)
        }

        unused_callbacks! {
            fn expr_coll_seq_match(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<bool>;
            fn expr_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare(&self, _: &[u8], _: &[u8]) -> std::cmp::Ordering;
            fn is_binary(&self, _: Option<ResolvedCollation<'_>>) -> bool;
            fn expr_add_collate_token(&mut self, _: &mut Parse<'_>, _: Expr, _: Token<'_>, _: bool) -> DbResult<Expr>;
            fn expr_add_collate_string(&mut self, _: &mut Parse<'_>, _: Expr, _: &[u8]) -> DbResult<Expr>;
        }

        fn expr_skip_collate<'a>(&self, expr: &'a Expr) -> &'a Expr {
            expr_skip_collate(expr)
        }

        fn expr_skip_collate_and_likely<'a>(&self, expr: &'a Expr) -> &'a Expr {
            expr_skip_collate_and_likely(expr)
        }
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

        fn collations(&mut self) -> &mut dyn CollationHost {
            self
        }

        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self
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
            fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()>;
            fn sql_host(&mut self) -> &mut dyn SqlHost;
        }
    }

    impl VmHost for Host {
        fn interrupt_flag(&self) -> &InterruptFlag {
            &self.interrupt
        }
        fn trigger_counters(&self) -> TriggerCounters {
            TriggerCounters::default()
        }
        fn finish_statement(&mut self, _: HaltContext<'_>) -> HaltOutcome {
            HaltOutcome::Complete
        }
        unused_callbacks! {
            fn publish_trigger_changes(&mut self, _: i64);
            fn restore_trigger_counters(&mut self, _: TriggerCounters);
        }
    }

    #[derive(Default)]
    struct Services {
        selects: usize,
    }

    impl ExprEmitServices for Services {
        fn code_subselect(
            &mut self,
            context: &mut CompileContext<'_, '_, '_>,
            expr: &Expr,
        ) -> DbResult<Register> {
            self.selects += 1;
            let fields = &select(expr)?.result.0;
            let width = NonZeroU32::new(fields.len() as u32).unwrap();
            let first = context.alloc_registers(width)?;
            let mut emitter = ExprEmitter::new(context, self);
            for (index, field) in fields.iter().enumerate() {
                emitter.expr_code(Some(&field.expr), Register(first.0 + index as u32))?;
            }
            Ok(first)
        }
        unused_callbacks! {
            fn duplicate_expr(&mut self, _: &Expr) -> DbResult<Expr>;
            fn database_for_table(&self, _: &CompileContext<'_, '_, '_>, _: TableId) -> DbResult<DbId>;
            fn aggregate(&self, _: AggInfoId) -> DbResult<&AggInfo>;
            fn code_in(&mut self, _: &mut CompileContext<'_, '_, '_>, _: &Expr, _: Operand, _: Operand, _: &mut crate::expr::emit::ExprCodeState) -> DbResult<()>;
        }
    }

    fn run_row(
        host: &mut Host,
        width: u16,
        lower: impl FnOnce(&mut CompileContext<'_, '_, '_>, Register) -> DbResult<()>,
    ) -> DbResult<Vec<Value>> {
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 1000);
        let mut context =
            CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
        let first = context.alloc_registers(NonZeroU32::new(width.into()).unwrap())?;
        context.with_vdbe(|vdbe| {
            vdbe.parser().ok_const_factor = false;
            Ok(())
        })?;
        lower(&mut context, first)?;
        context.with_vdbe(|vdbe| {
            vdbe.set_num_columns(width)?;
            vdbe.code()
                .emit_op2(Opcode::ResultRow, first.0 as i32, i32::from(width))?;
            vdbe.code().emit_op0(Opcode::Halt)?;
            Ok(())
        })?;
        let tail = context.into_tail();
        let code = state.finish(b"", tail, false, false, false)?.unwrap();
        let mut vm = VmState::new(code.program, host)?;
        let Step::Row(row) = vm.step(host)? else {
            panic!("expected a result row");
        };
        row.iter_mut()
            .map(|cell| mem::take(cell).into_value())
            .collect()
    }

    fn term(op: u8) -> Expr {
        expr_alloc(ExprOp::Token(op), None, false).unwrap()
    }

    fn terms(items: impl IntoIterator<Item = Expr>) -> ExprList {
        let mut list = ExprList::default();
        for item in items {
            expr_list_append(&mut list, item).unwrap();
        }
        list
    }

    fn vector(items: impl IntoIterator<Item = Expr>) -> Expr {
        let mut result = term(TK_VECTOR);
        result.arguments = ExprArguments::List(terms(items));
        expr_set_height(&mut result);
        result
    }

    fn no_table(_: TableId) -> DbResult<&'static Table> {
        panic!("test expression has no catalog table")
    }

    fn collation_column(id: TableId, index: i16) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.detail = ExprDetail::Table(Some(id));
        expr.column_or_variable = index;
        expr
    }

    #[test]
    fn missing_implicit_comparators_visit_both_operands_and_report_the_last_error() {
        use core::sqliteint::CollSeq;
        let mut host = Host::default();
        let mut table = crate::delete::tests::Host::new().parent;
        for name in [b"x", b"y"] {
            host.registry.register(CollSeq {
                name: name.as_slice().into(),
                encoding: Encoding::Utf8,
                compare: None,
                aligned: false,
                destructor: None,
            }).unwrap();
            let mut column = crate::delete::tests::column(name, Affinity::Text);
            column.collation = Some(name.as_slice().into());
            table.columns.push(column);
        }
        let mut parse = Parse::default();
        let id = TableId(1);
        let left = collation_column(id, 0);
        let right = collation_column(id, 1);
        let lookup = |id| {
            assert_eq!(id, TableId(1));
            Ok(&table)
        };
        let Err(compare_error) =
            binary_compare_coll_seq(&mut parse, &mut host, Encoding::Utf8, &left, Some(&right), lookup)
        else {
            panic!("both comparators are missing");
        };
        let expected = [Box::from(b"x".as_slice()), Box::from(b"y".as_slice())];
        assert_eq!(*host.needed.borrow(), expected);
        host.needed.borrow_mut().clear();
        let match_error = expr_coll_seq_match(&mut parse, &mut host, Encoding::Utf8, &left, &right, lookup)
            .unwrap_err();
        assert_eq!(*host.needed.borrow(), expected);
        host.needed.borrow_mut().clear();

        let error = run_row(&mut host, 1, |context, dest| {
            let table = context.store_transient_table(table)?;
            let base = context.alloc_registers(NonZeroU32::new(2).unwrap())?;
            let reg = |index| {
                let mut expr = collation_column(table, index);
                expr.op = ExprOp::Register;
                expr.op2 = TK_COLUMN;
                expr.table_or_register = base.0 as i32 + i32::from(index);
                expr
            };
            let mut comparison = term(TK_EQ);
            comparison.left = Some(Box::new(reg(0)));
            comparison.right = Some(Box::new(reg(1)));
            ExprEmitter::new(context, &mut Services::default()).expr_code(Some(&comparison), dest)
        }).unwrap_err();
        assert_eq!(*host.needed.borrow(), expected);
        for error in [compare_error, match_error, error] {
            assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
            assert_eq!(error.message_bytes(), b"no such collation sequence: y");
        }
    }

    #[test]
    fn plain_column_recovers_unregistered_native_binary_from_alternate_encoding() {
        use core::sqliteint::CollSeq;
        let mut host = Host::default();
        let binary = |encoding, callable| CollSeq {
            name: b"BINARY".as_slice().into(),
            encoding,
            compare: if callable { Some(Box::new(<[u8]>::cmp)) } else { None },
            aligned: false,
            destructor: None,
        };
        host.registry.register(binary(Encoding::Utf8, false)).unwrap();
        host.registry.register(binary(Encoding::Utf16Le, true)).unwrap();
        let list = terms([expr(ExprOp::Token(TK_STRING), Some(b"x")).unwrap()]);
        run_row(&mut host, 1, |context, _| {
            crate::select::output::key_info_from_expr_list(context, &list, 0, 0)?;
            Ok(())
        })
        .unwrap();
        assert!(host.needed.borrow().is_empty());

        let mut table = crate::delete::tests::Host::new().parent;
        table.columns.push(crate::delete::tests::column(b"text", Affinity::Text));
        let column = collation_column(TableId(1), 0);
        let mut parse = Parse::default();
        let seq = expr_coll_seq(&mut parse, &mut host, Encoding::Utf8, Some(&column), |_| Ok(&table))
            .unwrap().unwrap();
        assert_eq!(seq.encoding, Encoding::Utf16Le);
        assert_eq!((seq.compare)(b"a\0", b"b\0"), std::cmp::Ordering::Less);
        assert_eq!(*host.needed.borrow(), [Box::from(b"BINARY".as_slice())]);

        host.registry.register(binary(Encoding::Utf16Le, false)).unwrap();
        let Err(error) =
            expr_coll_seq(&mut parse, &mut host, Encoding::Utf8, Some(&column), |_| Ok(&table))
        else {
            panic!("BINARY is now missing in every encoding");
        };
        assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
        assert_eq!(error.message_bytes(), b"no such collation sequence: BINARY");
    }

    #[test]
    fn affinity_and_data_type_treat_wrappers_and_case_differently() {
        let mut parse = Parse::default();
        let mut cast = expr(ExprOp::Token(TK_CAST), Some(b"FLOATING POINT")).unwrap();
        cast.left = Some(Box::new(term(TK_STRING)));
        let collate =
            expr_add_collate_string(&mut parse, cast, b"NOCASE", 10, &mut Host::default()).unwrap();
        assert_eq!(expr_affinity(&collate, no_table), Ok(Affinity::Integer));
        assert_eq!(expr_data_type(Some(&collate), no_table), Ok(0x05));
        let mut plus = term(TK_UPLUS);
        plus.left = Some(Box::new(collate));
        assert_eq!(expr_affinity(&plus, no_table), Ok(Affinity::None));
        assert_eq!(expr_data_type(Some(&plus), no_table), Ok(0x05));

        let mut case = term(TK_CASE);
        case.arguments = ExprArguments::List(terms([
            term(TK_INTEGER),
            term(TK_BLOB),
            term(TK_INTEGER),
            term(TK_STRING),
            term(TK_NULL),
        ]));
        assert_eq!(expr_data_type(Some(&case), no_table), Ok(0x06));
        let mut coalesce = term(TK_FUNCTION);
        coalesce.affinity = Affinity::Defer;
        coalesce.arguments = ExprArguments::List(terms([
            expr(ExprOp::Token(TK_CAST), Some(b"DOUBLE")).unwrap(),
            plus,
        ]));
        assert_eq!(expr_affinity(&coalesce, no_table), Ok(Affinity::Numeric));
    }

    #[test]
    fn explicit_collation_beats_implicit_and_subselect_fields_only_supply_affinity() {
        let mut parse = Parse::default();
        let mut host = Host::default();
        let left = term(TK_STRING);
        let cast = expr(ExprOp::Token(TK_CAST), Some(b"TEXT")).unwrap();
        let right = expr_add_collate_token(
            &mut parse,
            cast,
            Token {
                bytes: b"\"no\"\"case\"",
                offset: 0,
            },
            true,
            10,
            &mut host,
        )
        .unwrap();
        assert!(right.flags.contains(ExprFlags::DBL_QUOTED));
        let [first, None] = comparison_candidates(Some(&left), Some(&right)) else {
            panic!("explicit right-hand collation must suppress the left")
        };
        assert!(matches!(
            collation_name(first, &no_table).unwrap(),
            Some(CollationName::Explicit(name)) if name.as_ref() == b"no\"case"
        ));
        let wrapper = vector([left, right]);
        assert!(matches!(
            collation_name(
                vector_field_coll_expr(&wrapper, 1).unwrap(),
                &no_table
            )
            .unwrap(),
            Some(CollationName::Explicit(_))
        ));
        let ExprArguments::List(fields) = wrapper.arguments else {
            unreachable!()
        };
        let mut query = term(TK_SELECT);
        p_expr_add_select(
            &mut parse,
            &mut query,
            Select {
                result: fields,
                ..Select::default()
            },
            10,
            &mut host,
        )
        .unwrap();
        assert!(vector_field_coll_expr(&query, 1).unwrap().is_none());
        query.op = ExprOp::Register;
        query.op2 = TK_SELECT;
        query.table_or_register = 8;
        let cell =
            expr_vector_register(&query, 1, None, |_| panic!("already materialized")).unwrap();
        assert!(cell.ignore_collation);
        assert_eq!(cell.register, Register(9));
        assert_eq!(expr_affinity(cell.expr, no_table), Ok(Affinity::Text));
        assert_eq!(
            binary_compare_p5(Affinity::Text, Affinity::Integer, SQLITE_NULLEQ),
            u16::from(Affinity::Numeric as u8 | SQLITE_NULLEQ)
        );
    }

    #[test]
    fn anonymous_and_numbered_parameters_preserve_first_names_and_validate_bounds() {
        let mut conn = DbMemory::new(Heap::new(false), Arc::default());
        let mut allocator = conn.allocator();
        let mut parse = Parse::default();
        for (name, expected) in [
            (&b"?"[..], 1),
            (b"?001", 1),
            (b"?1", 1),
            (b"?130", 130),
            (b":n", 131),
            (b"$n", 132),
            (b":n", 131),
            (b"?130", 130),
            (b"?", 133),
        ] {
            assert_eq!(
                assign_variable(&mut parse, &mut allocator, name, 133),
                Ok(expected)
            );
        }
        assert_eq!(
            vlist_num_to_name(&parse.tail.variable_names, 1),
            Some(&b"?001"[..])
        );
        assert_eq!(
            vlist_num_to_name(&parse.tail.variable_names, 130),
            Some(&b"?130"[..])
        );
        for invalid in [b"?0".as_slice(), b"?134", b"?9999999999999999999999"] {
            let error = assign_variable(&mut parse, &mut allocator, invalid, 133).unwrap_err();
            assert_eq!(
                error.message_bytes(),
                b"variable number must be between ?1 and ?133"
            );
            assert_eq!(parse.tail.variables, 133);
        }
    }

    #[test]
    fn and_folding_defers_owned_subtrees_but_preserves_functions_and_rename() {
        let mut parse = Parse::default();
        let mut host = Host::default();
        let folded = expr_and(
            &mut parse,
            Some(expr_int32(0).unwrap()),
            Some(term(TK_NULL)),
            2,
            &mut host,
        )
        .unwrap()
        .unwrap();
        assert_eq!(folded.op2, 1);
        assert!(folded.flags.contains(ExprFlags::IS_FALSE));
        assert_eq!(parse.cleanup.len(), 2);

        let name = Token {
            bytes: b"\"F\"",
            offset: 9,
        };
        let func =
            function_node(&mut parse, ExprList::default(), name, false, 3, &mut host).unwrap();
        let preserved = expr_and(
            &mut parse,
            Some(expr_int32(0).unwrap()),
            Some(func),
            2,
            &mut host,
        )
        .unwrap()
        .unwrap();
        assert_eq!(opcode(&preserved), TK_AND);
        assert!(preserved.flags.contains(ExprFlags::HAS_FUNC));

        parse.tail.mode = ParseMode::Rename;
        let err = expr_and(
            &mut parse,
            Some(expr_int32(0).unwrap()),
            Some(term(TK_NULL)),
            1,
            &mut host,
        )
        .unwrap_err();
        assert_eq!(
            err.message_bytes(),
            b"Expression tree is too large (maximum depth 1)"
        );
        assert_eq!(parse.error, Some(err));
        let min = expr_int32(i32::MIN).unwrap();
        assert_eq!(literal(&min), Ok(b"-2147483648".as_slice()));
    }

    #[test]
    fn values_rows_preserve_order_and_reject_scalar_elements() {
        let mut parse = Parse {
            next_select_id: 10,
            ..Parse::default()
        };
        let mut host = Host::default();
        let row = |a, b| vector([expr_int32(a).unwrap(), expr_int32(b).unwrap()]);
        let values =
            expr_list_to_values(&mut parse, 2, terms([row(1, 2), row(3, 4)]), &mut host).unwrap();
        assert_eq!(values.id, Some(SelectId(12)));
        assert_eq!(parse.next_select_id, 12);
        assert!(values.flags.contains(SelectFlags::MULTI_VALUE));
        assert_eq!(values.compound_op, Some(CompoundOp::UnionAll));
        assert!(matches!(
            values.result.0[0].expr.literal,
            ExprLiteral::Integer(3)
        ));
        let prior = values.prior.unwrap();
        assert_eq!(prior.id, Some(SelectId(11)));
        assert!(prior.flags.contains(SelectFlags::VALUES));
        assert!(matches!(
            prior.result.0[0].expr.literal,
            ExprLiteral::Integer(1)
        ));
        let err = expr_list_to_values(&mut parse, 2, terms([row(1, 2), term(TK_NULL)]), &mut host)
            .unwrap_err();
        assert_eq!(
            err.message_bytes(),
            b"IN(...) element has 1 term - expected 2"
        );
    }

    #[test]
    fn no_token_errors_clear_offsets_and_respect_suppression() {
        for suppress in [false, true] {
            let mut host = Host {
                offset: ErrorOffset::Located(17),
                suppress,
                ..Host::default()
            };
            let mut parse = Parse::default();
            parse.tail.with = Some(With::default());
            let error =
                expr_list_check_length(&mut parse, &terms([term(TK_NULL)]), 0, "result", &mut host)
                    .unwrap_err();
            assert_eq!(error.message_bytes(), b"too many columns in result");
            assert_eq!(host.offset, ErrorOffset::Unknown);
            assert_eq!(parse.errors, u32::from(!suppress));
            assert_eq!(parse.error, (!suppress).then_some(error));
            assert_eq!(parse.tail.with.is_some(), suppress);
        }
    }

    fn cast_to(value: i32, declared_type: &[u8]) -> Expr {
        let mut cast = expr(ExprOp::Token(TK_CAST), Some(declared_type)).unwrap();
        expr_attach_subtrees(&mut cast, Some(expr_int32(value).unwrap()), None);
        cast
    }

    fn subquery(fields: ExprList, flags: SelectFlags) -> Expr {
        let mut node = term(TK_SELECT);
        node.flags
            .insert(ExprFlags::X_IS_SELECT.union(ExprFlags::SUBQUERY));
        node.arguments = ExprArguments::Select(Box::new(Select {
            result: fields,
            flags,
            ..Select::default()
        }));
        node
    }

    #[test]
    fn vector_assignment_remaps_quoted_trigger_columns_after_existing_assignments() {
        let sql = b"CREATE TRIGGER tr AFTER INSERT ON s BEGIN UPDATE t SET c=0,(\"a\",\"b\"\"c\")=(1,2); END";
        let from = IdListId(3);
        let to = ExprListId(4);
        let tokens = [b"\"a\"".as_slice(), b"\"b\"\"c\""].map(|name| Token {
            offset: sql
                .windows(name.len())
                .position(|part| part == name)
                .unwrap(),
            bytes: name,
        });
        let fields = || [expr_int32(1).unwrap(), expr_int32(2).unwrap()];
        for rhs in [
            vector(fields()),
            subquery(
                terms(fields()),
                SelectFlags::EXPANDED.union(SelectFlags::RESOLVED),
            ),
        ] {
            let mut host = Host::default();
            let mut shared = Parse::default();
            let mut state = CompileState::new(&mut host, &mut shared, 1000);
            let mut ctx =
                CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
            ctx.tail().mode = ParseMode::Rename;
            let mut names = IdList::default();
            ctx.with_parse(|parse| {
                for token in tokens {
                    parser_add_expr_id_list_term(
                        parse,
                        &mut names,
                        token,
                        false,
                        false,
                        false,
                        Some(from),
                    )?;
                }
                Ok(())
            })
            .unwrap();
            let mut assignments = terms([expr_int32(0).unwrap()]);
            assignments.0[0].name = Some(b"c".as_slice().into());
            let mut retain = |_| unreachable!();
            let mut allocate = || unreachable!();
            let mut copy = AstCopy::new(&mut retain, &mut allocate);
            expr_list_append_vector(
                &mut ctx,
                &mut assignments,
                names,
                rhs,
                &mut copy,
                Some((from, to)),
                |_, _| {},
            )
            .unwrap();
            assert_eq!(
                assignments
                    .0
                    .iter()
                    .map(|item| item.name.as_deref().unwrap())
                    .collect::<Vec<_>>(),
                [b"c".as_slice(), b"a", b"b\"c"]
            );
            for (index, token) in (0..).zip(tokens) {
                assert_eq!(
                    ctx.tail().rename_tokens.lookup(RenameTarget::Identifier {
                        list: from,
                        item: index
                    }),
                    None
                );
                assert_eq!(
                    ctx.tail()
                        .rename_tokens
                        .lookup(RenameTarget::ExpressionListName {
                            list: to,
                            item: index + 1
                        }),
                    Some(token)
                );
            }
        }
    }

    fn assignment_names() -> IdList {
        IdList(
            [b"a", b"b"]
                .into_iter()
                .map(|name| IdListItem {
                    name: name.as_slice().into(),
                })
                .collect(),
        )
    }

    #[test]
    fn vector_assignment_projects_wildcard_only_after_select_preparation() {
        let mut host = Host::default();
        let mut services = Services::default();
        let row = run_row(&mut host, 2, |ctx, out| {
            let mut retain = |_| unreachable!();
            let mut allocate = || unreachable!();
            let mut copy = AstCopy::new(&mut retain, &mut allocate);
            let rhs = subquery(terms([term(TK_ASTERISK)]), SelectFlags::default());
            let mut assignments = ExprList::default();
            expr_list_append_vector(
                ctx,
                &mut assignments,
                assignment_names(),
                rhs,
                &mut copy,
                None,
                |_, _| unreachable!(),
            )?;
            assert!(ctx.select_materializations().is_empty());
            {
                let rhs = assignments.0[0].expr.right.as_mut().unwrap();
                let ExprArguments::Select(query) = &mut rhs.arguments else {
                    unreachable!()
                };
                assert_eq!(query.result.0.len(), 1);
                assert_eq!(opcode(&query.result.0[0].expr), TK_ASTERISK);
                query.result = terms([cast_to(7, b"INTEGER"), cast_to(8, b"TEXT")]);
                query
                    .flags
                    .insert(SelectFlags::EXPANDED.union(SelectFlags::RESOLVED));
            }
            bind_vector_assignments(ctx, &mut assignments, |expr| copy.expr_dup(expr, false))?;
            for (index, affinity) in [Affinity::Integer, Affinity::Text].into_iter().enumerate() {
                let field = &assignments.0[index].expr;
                assert_eq!(expr_affinity(field, no_table)?, affinity);
                ExprEmitter::new(ctx, &mut services)
                    .expr_code(Some(field), Register(out.0 + index as u32))?;
            }
            Ok(())
        })
        .unwrap();
        assert_eq!(
            row,
            [
                Value::Integer(7),
                Value::Text {
                    bytes: b"8".to_vec(),
                    encoding: Encoding::Utf8
                },
            ]
        );
        assert_eq!(services.selects, 1);
    }

    #[test]
    fn trigger_update_select_width_is_checked_when_projection_is_emitted() {
        let mut retain = |_| unreachable!();
        let mut allocate = || unreachable!();
        let mut copy = AstCopy::new(&mut retain, &mut allocate);
        let step = {
            let mut host = Host::default();
            let mut parse = Parse::default();
            let mut state = CompileState::new(&mut host, &mut parse, 1000);
            let mut ctx =
                CompileContext::new(&mut state, Default::default(), ParseTail::default(), 0);
            let mut set = ExprList::default();
            expr_list_append_vector(
                &mut ctx,
                &mut set,
                assignment_names(),
                subquery(terms([expr_int32(1).unwrap()]), SelectFlags::default()),
                &mut copy,
                None,
                |_, _| unreachable!(),
            )
            .unwrap();
            assert!(ctx.select_materializations().is_empty());
            TriggerStepKind::Update {
                set,
                predicate: None,
            }
        };

        let TriggerStepKind::Update { set, .. } = step else {
            unreachable!()
        };
        let mut working_set = copy.expr_list_dup(&set, false).unwrap();
        let mut host = Host::default();
        let mut services = Services::default();
        let error = run_row(&mut host, 1, |ctx, out| {
            {
                let rhs = working_set.0[0].expr.right.as_mut().unwrap();
                let ExprArguments::Select(query) = &mut rhs.arguments else {
                    unreachable!()
                };
                assert!(!query.flags.contains(SelectFlags::RESOLVED));
                assert_eq!(query.result.0.len(), 1);
                query
                    .flags
                    .insert(SelectFlags::EXPANDED.union(SelectFlags::RESOLVED));
            }
            bind_vector_assignments(ctx, &mut working_set, |expr| copy.expr_dup(expr, false))
                .expect("binding the trigger's UPDATE must not check assignment width");
            assert_eq!(
                expr_affinity(&working_set.0[1].expr, no_table)?,
                Affinity::None
            );
            ExprEmitter::new(ctx, &mut services).expr_code(Some(&working_set.0[0].expr), out)
        })
        .unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"2 columns assigned 1 values");
        assert_eq!(services.selects, 1);
    }

    #[test]
    fn vector_comparison_bytecode_short_circuits_and_propagates_null() {
        let int = |value| Some(value);
        let cases = [
            (TK_EQ, [int(1), None], [int(2), int(9)], Value::Integer(0)),
            (TK_EQ, [None, int(1)], [int(9), int(2)], Value::Integer(0)),
            (TK_EQ, [None, int(2)], [int(9), int(2)], Value::Null),
            (TK_IS, [None, int(2)], [None, int(2)], Value::Integer(1)),
            (TK_ISNOT, [None, int(2)], [None, int(2)], Value::Integer(0)),
            (
                TK_ISNOT,
                [None, int(2)],
                [int(9), int(2)],
                Value::Integer(1),
            ),
            (TK_LT, [int(2), None], [int(1), int(9)], Value::Integer(0)),
            (TK_LE, [int(1), int(2)], [int(1), int(3)], Value::Integer(1)),
            (TK_LE, [int(1), int(4)], [int(1), int(3)], Value::Integer(0)),
        ];
        let row = |cells: [Option<i32>; 2]| {
            vector(
                cells.map(|value| value.map_or_else(|| term(TK_NULL), |n| expr_int32(n).unwrap())),
            )
        };
        let mut host = Host::default();
        let mut services = Services::default();
        for (op, left, right, expected) in cases {
            let mut compare = term(op);
            expr_attach_subtrees(&mut compare, Some(row(left)), Some(row(right)));
            let actual = run_row(&mut host, 1, |ctx, out| {
                ExprEmitter::new(ctx, &mut services).expr_code(Some(&compare), out)
            })
            .unwrap();
            assert_eq!(actual, [expected], "operator {op}, {left:?} vs. {right:?}");
        }

        let mut compare = term(TK_EQ);
        expr_attach_subtrees(&mut compare, Some(row([None, None])), Some(term(TK_NULL)));
        host.offset = ErrorOffset::Located(12);
        let error = run_row(&mut host, 1, |ctx, out| {
            let before = ctx.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?;
            let result = ExprEmitter::new(ctx, &mut services).expr_code(Some(&compare), out);
            assert_eq!(ctx.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?, before);
            result
        })
        .unwrap_err();
        assert_eq!(error.message_bytes(), b"row value misused");
        assert_eq!(host.offset, ErrorOffset::Unknown);
    }

    #[test]
    fn select_dup_resets_execution_state_and_reduces_only_eligible_nodes() {
        let count = Cell::new(0);
        let mut retain = |id| {
            assert_eq!(id, CteUseId(2));
            count.set(count.get() + 1);
            Ok(())
        };
        let mut allocate = || unreachable!();
        let mut duplicator = AstCopy::new(&mut retain, &mut allocate);
        let mut aggregate_copy = term(TK_INTEGER);
        aggregate_copy.aggregate_column_source = Some(ExprId(5));
        aggregate_copy.flags.insert(ExprFlags::FULL_SIZE);
        let mut original = Select {
            result: terms([vector([term(TK_NULL), aggregate_copy])]),
            limit_register: Some(Register(5)),
            offset_register: Some(Register(6)),
            source: SrcList(vec![SrcItem {
                cte_use: Some(CteUseId(2)),
                ..SrcItem::default()
            }]),
            with: Some(With {
                outermost_view: true,
                ctes: vec![Cte {
                    name: b"q".as_slice().into(),
                    columns: ExprList::default(),
                    query: Box::new(Select::default()),
                    circular_error: Some(b"busy".as_slice().into()),
                    usage: Some(CteUseId(2)),
                    materialization: CteMaterialization::Yes,
                }],
            }),
            ..Select::default()
        };
        let duplicate = duplicator.select_dup(&original, true).unwrap();
        original.result.0.clear();
        assert_eq!(count.get(), 1);
        assert_eq!(duplicate.limit_register, None);
        assert_eq!(duplicate.offset_register, None);
        let copied_with = duplicate.with.unwrap();
        assert_eq!(copied_with.ctes[0].usage, None);
        assert_eq!(copied_with.ctes[0].circular_error, None);
        let copied_vector = &duplicate.result.0[0].expr;
        assert!(copied_vector.flags.contains(ExprFlags::REDUCED));
        assert!(field(list(copied_vector).unwrap(), 0)
            .unwrap()
            .flags
            .contains(ExprFlags::TOKEN_ONLY));
        let second = field(list(copied_vector).unwrap(), 1).unwrap();
        assert!(second.is_full_size());
        assert_eq!(second.aggregate_column_source, None);
    }

    #[test]
    fn copying_select_assignments_creates_one_fresh_slot_per_rhs() {
        let mut query = term(TK_SELECT);
        query.arguments = ExprArguments::Select(Box::new(Select {
            result: terms([term(TK_NULL), expr_int32(4).unwrap()]),
            ..Select::default()
        }));
        let mut slots = vec![(Rc::new(query), Some((0, Register(8))))];
        let columns = (0..2).map(|field| {
            let mut expr = term(TK_SELECT_COLUMN);
            expr.column_or_variable = field;
            expr.flags
                .insert(ExprFlags::FULL_SIZE.union(ExprFlags::SUBQUERY));
            expr.detail = ExprDetail::RegisterCount(2);
            expr
        });
        let duplicated = AstCopy::new(&mut |_| unreachable!(), &mut || unreachable!())
            .expr_list_dup_with_materializations(&terms(columns), &mut slots)
            .unwrap();
        assert_eq!(slots.len(), 2);
        assert_eq!(slots[1].1, None);
        assert!(!Rc::ptr_eq(&slots[0].0, &slots[1].0));
        assert_eq!(duplicated.0[0].expr.table_or_register, 1);
        assert_eq!(duplicated.0[1].expr.table_or_register, 1);
        assert_eq!(duplicated.0[1].expr.column_or_variable, 1);
    }

    fn window_term(id: u32, partition: i32) -> Expr {
        let mut expr = term(TK_FUNCTION);
        expr.flags
            .insert(ExprFlags::WIN_FUNC.union(ExprFlags::FULL_SIZE));
        expr.detail = ExprDetail::Window(Box::new(Window {
            owner: Some(ExprId(id)),
            partition: terms([expr_int32(partition).unwrap()]),
            order_by: ExprList::default(),
            frame: WindowFrame::Rows,
            start: FrameBound::Unbounded,
            end: FrameBound::Current,
            implicit_frame: false,
            exclude: FrameExclude::NoOthers,
            filter: None,
            name: None,
            base: None,
            function: None,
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
        }));
        expr
    }

    #[test]
    fn copying_a_select_relinks_compatible_windows_without_crossing_subqueries() {
        let mut subquery = term(TK_SELECT);
        subquery.arguments = ExprArguments::Select(Box::new(Select {
            result: terms([window_term(3, 10)]),
            window_exprs: vec![ExprId(3)],
            ..Select::default()
        }));
        let original = Select {
            result: terms([
                window_term(1, 10),
                window_term(2, 20),
                subquery,
                window_term(4, 10),
            ]),
            window_exprs: vec![ExprId(2)],
            ..Select::default()
        };
        let mut ids = (10..).map(ExprId);
        let copy = AstCopy::new(&mut |_| unreachable!(), &mut || Ok(ids.next().unwrap()))
            .select_dup(&original, false)
            .unwrap();
        let owner = |node: &Expr| match &node.detail {
            ExprDetail::Window(window) => window.owner.unwrap(),
            _ => panic!("expected a window"),
        };
        assert_eq!(
            copy.window_exprs,
            [owner(&copy.result.0[3].expr), owner(&copy.result.0[0].expr)]
        );
        assert_ne!(copy.window_exprs[0], ExprId(4));
        assert_ne!(copy.window_exprs[1], ExprId(1));
        assert!(copy.flags.contains(SelectFlags::MULTI_PART));
        let inner = select(&copy.result.0[2].expr).unwrap();
        assert_eq!(inner.window_exprs, [owner(&inner.result.0[0].expr)]);
        assert_ne!(inner.window_exprs[0], ExprId(3));
    }

    #[test]
    fn original_and_copied_window_get_separate_links_in_the_same_select() {
        let mut ids = (1..).map(ExprId);
        let original_owner = ids.next().unwrap();
        let original = window_term(original_owner.0, 10);
        let copied = AstCopy::new(&mut |_| unreachable!(), &mut || Ok(ids.next().unwrap()))
            .expr_dup(&original, false)
            .unwrap();
        let mut select = Select {
            result: terms([original, copied]),
            ..Select::default()
        };
        gather_select_windows(&mut select).unwrap();
        let [copy_owner, first_owner] = select.window_exprs.as_slice() else {
            panic!("both window expressions must be linked");
        };
        assert_eq!(*first_owner, original_owner);
        assert_ne!(copy_owner, first_owner);
        let ExprDetail::Window(window) = &select.result.0[1].expr.detail else {
            panic!("expected a copied window");
        };
        assert_eq!(window.owner, Some(*copy_owner));
    }

    #[test]
    fn aliases_preserve_rename_tokens_and_take_precedence_over_spans() {
        let mut parse = Parse::default();
        let mut terms = terms([term(TK_STRING)]);
        expr_list_set_span(&mut terms, b" \t'hello'\r\n").unwrap();
        assert_eq!(terms.0[0].name.as_deref(), Some(&b"'hello'"[..]));
        assert_eq!(terms.0[0].name_kind, ExprNameKind::Span);

        expr_list_append(&mut terms, term(TK_STRING)).unwrap();
        parse.tail.mode = ParseMode::Rename;
        let alias = Token {
            bytes: b"\"x\"\"y\"",
            offset: 12,
        };
        let id = ExprListId(2);
        expr_list_set_name(&mut parse, &mut terms, alias, true, Some(id)).unwrap();
        expr_list_set_span(&mut terms, b"'ignored'").unwrap();
        assert_eq!(terms.0[1].name.as_deref(), Some(&b"x\"y"[..]));
        assert_eq!(
            parse
                .tail
                .rename_tokens
                .lookup(RenameTarget::ExpressionListName { list: id, item: 1 }),
            Some(alias)
        );
        expr_list_set_sort_order(&mut terms, true, Some(false));
        assert_eq!(
            terms.0[1].sort_flags,
            SortFlags::DESC.union(SortFlags::BIG_NULL)
        );
        assert!(terms.0[1].explicit_nulls_order);
    }
}
