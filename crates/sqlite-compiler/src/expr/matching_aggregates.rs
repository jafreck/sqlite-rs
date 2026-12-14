//! Expression matching, predicate proofs, aggregate analysis and temporary registers.

use core::sqliteint::{
    Affinity, AggInfo, AggInfoColumn, AggInfoFunc, AggInfoId, AggregateAnalysisMode,
    ConnectionFlags, CursorId, DbError, DbResult, Encoding, Expr, ExprArguments, ExprDetail,
    ExprFlags, ExprId, ExprList, ExprListItem, ExprLiteral, ExprOp, FrameBound,
    FunctionImplementation, Index, IndexedColumn, InlineFunction, Parse, Register, ResultCode,
    Select, SrcList, TableId, Value, WalkControl, Walker, Window, SQLITE_FUNC_INLINE,
    SQLITE_FUNC_NEEDCOLL, SQLITE_RESULT_SUBTYPE, SQLITE_SUBTYPE, XN_ROWID,
};
use core::util::get_int32;
use core::vdbemem::{value_from_expr, Mem, ValueRef, ValueSettings};
use std::num::NonZeroU32;
use syntax::parse::{
    TK_AGG_COLUMN, TK_AGG_FUNCTION, TK_AND, TK_BETWEEN, TK_BITAND, TK_BITNOT, TK_BITOR, TK_CASE,
    TK_CAST, TK_COLLATE, TK_COLUMN, TK_CONCAT, TK_EQ, TK_FUNCTION, TK_GE, TK_GT, TK_IF_NULL_ROW,
    TK_IN, TK_INTEGER, TK_IS, TK_ISNOT, TK_ISNULL, TK_LE, TK_LSHIFT, TK_LT, TK_MINUS, TK_NE,
    TK_NOT, TK_NOTNULL, TK_NULL, TK_OR, TK_ORDER, TK_PLUS, TK_RAISE, TK_REGISTER, TK_REM,
    TK_RSHIFT, TK_SLASH, TK_SPAN, TK_STAR, TK_STRING, TK_TRUEFALSE, TK_TRUTH, TK_UMINUS, TK_UPLUS,
    TK_VARIABLE, TK_VECTOR,
};
use vm::vdbeaux::part_02::{blob_compare, int_float_compare, BlobBytes};

use crate::spine::CompileContext;
use crate::walker::{
    walk_expr, walk_expr_list, walk_expr_nn, walker_depth_decrease, walker_depth_increase,
};

use WalkControl::{Abort, Continue, Prune};

fn invalid(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn opcode(expr: &Expr) -> ExprOp {
    match expr.op {
        ExprOp::Token(TK_COLUMN) => ExprOp::Column,
        ExprOp::Token(TK_REGISTER) => ExprOp::Register,
        op => op,
    }
}

fn token(expr: &Expr) -> Option<&[u8]> {
    match &expr.literal {
        ExprLiteral::Token(bytes) => Some(bytes),
        _ => None,
    }
}

fn inline_integer(expr: &Expr) -> Option<u32> {
    match &expr.literal {
        ExprLiteral::Integer(value) => Some(*value),
        ExprLiteral::Token(bytes) if expr.op == ExprOp::Token(TK_INTEGER) => {
            // get_int32 accepts numeric prefixes; only normalize complete integer tokens.
            let (digits, hex) = match bytes.as_ref() {
                [b'0', b'x' | b'X', digits @ ..] => (digits, true),
                [b'+' | b'-', digits @ ..] => (digits, false),
                digits => (digits, false),
            };
            if digits.is_empty()
                || !digits.iter().all(if hex {
                    u8::is_ascii_hexdigit
                } else {
                    u8::is_ascii_digit
                })
            {
                return None;
            }
            get_int32(bytes).map(|value| value as u32)
        }
        _ => None,
    }
}

fn args(expr: &Expr) -> Option<&ExprList> {
    match &expr.arguments {
        ExprArguments::List(args) => Some(args),
        _ => None,
    }
}

fn items(expr: &Expr) -> &[ExprListItem] {
    args(expr).map_or(&[], |args| &args.0)
}

fn order_by(expr: &Expr) -> DbResult<Option<&ExprList>> {
    expr.left
        .as_deref()
        .map(|order| {
            if order.op == ExprOp::Token(TK_ORDER) {
                if let Some(list) = args(order).filter(|list| !list.0.is_empty()) {
                    return Ok(list);
                }
            }
            Err(invalid("expected an aggregate ORDER BY list"))
        })
        .transpose()
}

// Offsets in ConnectionView::limits, as defined by the public SQLite API.
const LENGTH_LIMIT: usize = 0;
const COLUMN_LIMIT: usize = 2;

fn window(expr: &Expr) -> Option<&Window> {
    match &expr.detail {
        ExprDetail::Window(window) => Some(window),
        _ => None,
    }
}

fn cursor_matches(expr: &Expr, cursor: CursorId) -> bool {
    u32::try_from(expr.table_or_register) == Ok(cursor.0)
}

fn references_cursor(sources: &SrcList, expr: &Expr) -> bool {
    sources
        .0
        .iter()
        .filter_map(|source| source.cursor)
        .any(|cursor| cursor_matches(expr, cursor))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ExprComparison {
    Equal = 0,
    CollationDiffers = 1,
    Different = 2,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ExprListComparison {
    Equal = 0,
    Different = 1,
    Indeterminate = 2,
}

/// Compare a resolved expression to another expression, optionally specializing
/// on bound parameters and mapping schema-local columns to a data cursor.
pub(crate) fn expr_compare(
    context: Option<&mut CompileContext<'_, '_, '_>>,
    left: Option<&Expr>,
    right: Option<&Expr>,
    cursor: Option<CursorId>,
) -> DbResult<ExprComparison> {
    Matcher { context }.compare(left, right, cursor)
}

// A synthetic node can borrow its left subtree instead of copying the key.
pub(crate) fn expr_compare_with_rhs_left(
    left: &Expr,
    right: &Expr,
    rhs_left: &Expr,
    cursor: CursorId,
) -> DbResult<ExprComparison> {
    Matcher { context: None }.compare_nodes(left, right, Some(rhs_left), Some(cursor))
}

struct Matcher<'a, 'scope, 'sql, 'draft> {
    context: Option<&'a mut CompileContext<'scope, 'sql, 'draft>>,
}

impl Matcher<'_, '_, '_, '_> {
    fn compare(
        &mut self,
        left: Option<&Expr>,
        right: Option<&Expr>,
        cursor: Option<CursorId>,
    ) -> DbResult<ExprComparison> {
        use ExprComparison::{Different, Equal};
        let (left, right) = match (left, right) {
            (None, None) => return Ok(Equal),
            (Some(left), Some(right)) => (left, right),
            _ => return Ok(Different),
        };
        self.compare_nodes(left, right, right.left.as_deref(), cursor)
    }

    fn compare_nodes(
        &mut self,
        left: &Expr,
        right: &Expr,
        rhs_left: Option<&Expr>,
        cursor: Option<CursorId>,
    ) -> DbResult<ExprComparison> {
        use ExprComparison::{CollationDiffers, Different, Equal};
        let (lop, rop) = (opcode(left), opcode(right));
        if lop == ExprOp::Token(TK_VARIABLE) {
            if let Some(context) = self.context.as_deref_mut() {
                return compare_variable(context, left, right);
            }
        }
        match (inline_integer(left), inline_integer(right)) {
            (Some(a), Some(b)) if a == b => return Ok(Equal),
            (Some(_), _) | (_, Some(_)) => return Ok(Different),
            (None, None) => {}
        }
        let mapped_cursor =
            right.table_or_register < 0 && cursor.is_some_and(|id| cursor_matches(left, id));
        if lop != rop || matches!(lop, ExprOp::Raise(_) | ExprOp::Token(TK_RAISE)) {
            if lop == ExprOp::Token(TK_COLLATE) {
                if let Some(child) = left.left.as_deref() {
                    if self.compare_nodes(child, right, rhs_left, cursor)? != Different {
                        return Ok(CollationDiffers);
                    }
                }
            }
            if rop == ExprOp::Token(TK_COLLATE)
                && self.compare(Some(left), rhs_left, cursor)? != Different
            {
                return Ok(CollationDiffers);
            }
            if !(lop == ExprOp::Token(TK_AGG_COLUMN) && rop == ExprOp::Column && mapped_cursor) {
                return Ok(Different);
            }
        }
        match lop {
            ExprOp::Token(TK_FUNCTION | TK_AGG_FUNCTION | TK_COLLATE) => {
                if !token(left)
                    .zip(token(right))
                    .is_some_and(|(a, b)| a.eq_ignore_ascii_case(b))
                {
                    return Ok(Different);
                }
                if lop != ExprOp::Token(TK_COLLATE) {
                    match (window(left), window(right)) {
                        (None, None)
                            if !left.flags.union(right.flags).contains(ExprFlags::WIN_FUNC) => {}
                        (Some(a), Some(b))
                            if left.flags.contains(ExprFlags::WIN_FUNC)
                                == right.flags.contains(ExprFlags::WIN_FUNC)
                                && self.windows_equal(a, b)? => {}
                        _ => return Ok(Different),
                    }
                }
            }
            ExprOp::Token(TK_NULL) if token(left).is_some() => return Ok(Equal),
            ExprOp::Column | ExprOp::Token(TK_AGG_COLUMN) => {}
            _ if token(left) != token(right) => return Ok(Different),
            _ => {}
        }
        let properties = ExprFlags::DISTINCT.union(ExprFlags::COMMUTED);
        let combined = left.flags.union(right.flags);
        if left.flags.0 & properties.0 != right.flags.0 & properties.0 {
            return Ok(Different);
        }
        if !combined.contains(ExprFlags::TOKEN_ONLY) {
            if combined.contains(ExprFlags::X_IS_SELECT)
                || matches!(left.arguments, ExprArguments::Select(_))
                || matches!(right.arguments, ExprArguments::Select(_))
                || (!combined.contains(ExprFlags::FIXED_COL)
                    && self.compare(left.left.as_deref(), rhs_left, cursor)? != Equal)
                || self.compare(left.right.as_deref(), right.right.as_deref(), cursor)? != Equal
                || expr_list_compare(args(left), args(right), cursor)? != ExprListComparison::Equal
            {
                return Ok(Different);
            }
            if !matches!(lop, ExprOp::Token(TK_STRING | TK_TRUEFALSE))
                && !combined.contains(ExprFlags::REDUCED)
                && (left.column_or_variable != right.column_or_variable
                    || (lop == ExprOp::Token(TK_TRUTH) && left.op2 != right.op2)
                    || (lop != ExprOp::Token(TK_IN)
                        && left.table_or_register != right.table_or_register
                        && !mapped_cursor))
            {
                return Ok(Different);
            }
        }
        Ok(Equal)
    }

    fn windows_equal(&mut self, left: &Window, right: &Window) -> DbResult<bool> {
        if left.frame != right.frame || left.exclude != right.exclude {
            return Ok(false);
        }
        for (a, b) in [(&left.start, &right.start), (&left.end, &right.end)] {
            if std::mem::discriminant(a) != std::mem::discriminant(b)
                || self.compare(bound_expr(a), bound_expr(b), None)? != ExprComparison::Equal
            {
                return Ok(false);
            }
        }
        for (a, b) in [
            (&left.partition, &right.partition),
            (&left.order_by, &right.order_by),
        ] {
            if expr_list_compare(Some(a), Some(b), None)? != ExprListComparison::Equal {
                return Ok(false);
            }
        }
        Ok(
            self.compare(left.filter.as_deref(), right.filter.as_deref(), None)?
                == ExprComparison::Equal,
        )
    }
}

fn compare_variable(
    context: &mut CompileContext<'_, '_, '_>,
    variable: &Expr,
    literal: &Expr,
) -> DbResult<ExprComparison> {
    use ExprComparison::{Different, Equal};
    if literal.op == ExprOp::Token(TK_VARIABLE)
        && variable.column_or_variable == literal.column_or_variable
    {
        return Ok(Equal);
    }
    let connection = context.connection();
    if connection.flags.contains(ConnectionFlags::ENABLE_QPSG) {
        return Ok(Different);
    }
    let settings = ValueSettings {
        length_limit: usize::try_from(connection.limits[LENGTH_LIMIT])
            .map_err(|_| invalid("invalid connection length limit"))?,
        ..ValueSettings::default()
    };
    let Some(literal) = value_from_expr(&settings, Some(literal), Encoding::Utf8, Affinity::Blob)?
    else {
        return Ok(Different);
    };
    let parameter = u32::try_from(variable.column_or_variable)
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or_else(|| invalid("invalid expression parameter number"))?;
    let Some(binding) = context.planning_binding(parameter, false)? else {
        return Ok(Different);
    };
    Ok(if interchangeable(binding, literal, settings)? {
        Equal
    } else {
        Different
    })
}

fn interchangeable(binding: &Mem<'_>, literal: Value, settings: ValueSettings) -> DbResult<bool> {
    let literal = Mem::from_value(literal, settings);
    Ok(match (binding.value_ref()?, literal.value_ref()?) {
        (ValueRef::Integer(a), ValueRef::Integer(b)) => a == b,
        (ValueRef::Real(a), ValueRef::Real(b)) => a == b,
        (ValueRef::IntReal(a), ValueRef::Real(b)) | (ValueRef::Real(b), ValueRef::IntReal(a)) => {
            int_float_compare(a, b).is_eq()
        }
        (ValueRef::IntReal(a), ValueRef::IntReal(b)) => a == b,
        (ValueRef::Text(a, Encoding::Utf8), ValueRef::Text(b, Encoding::Utf8)) => a == b,
        (ValueRef::Text(..), ValueRef::Text(b, Encoding::Utf8)) => {
            let mut text = Mem::new(settings);
            text.shallow_copy_from(binding)?;
            text.value_text(Encoding::Utf8)? == Some(b)
        }
        (
            ValueRef::Blob {
                prefix: a,
                zero_tail: az,
                ..
            },
            ValueRef::Blob {
                prefix: b,
                zero_tail: bz,
                ..
            },
        ) => blob_compare(
            BlobBytes {
                prefix: a,
                zero_tail: az,
            },
            BlobBytes {
                prefix: b,
                zero_tail: bz,
            },
        )
        .is_eq(),
        _ => false,
    })
}

pub(crate) fn expr_list_compare(
    left: Option<&ExprList>,
    right: Option<&ExprList>,
    cursor: Option<CursorId>,
) -> DbResult<ExprListComparison> {
    use ExprListComparison::{Different, Equal, Indeterminate};
    let (left, right) = match (left, right) {
        (None, None) => return Ok(Equal),
        (Some(left), Some(right)) if left.0.len() == right.0.len() => (left, right),
        _ => return Ok(Different),
    };
    // List items never specialize on bindings, even during a contextual comparison.
    for (a, b) in left.0.iter().zip(&right.0) {
        if a.sort_flags != b.sort_flags {
            return Ok(Different);
        }
        match expr_compare(None, Some(&a.expr), Some(&b.expr), cursor)? {
            ExprComparison::Equal => {}
            ExprComparison::CollationDiffers => return Ok(Different),
            ExprComparison::Different => return Ok(Indeterminate),
        }
    }
    Ok(Equal)
}

fn skip_collate(mut expr: Option<&Expr>) -> Option<&Expr> {
    while let Some(node) = expr {
        if node.op != ExprOp::Token(TK_COLLATE) {
            break;
        }
        expr = node.left.as_deref();
    }
    expr
}

pub(crate) fn expr_compare_skip(
    left: Option<&Expr>,
    right: Option<&Expr>,
    cursor: Option<CursorId>,
) -> DbResult<ExprComparison> {
    expr_compare(None, skip_collate(left), skip_collate(right), cursor)
}

impl Matcher<'_, '_, '_, '_> {
    fn implies_not_null(
        &mut self,
        expr: Option<&Expr>,
        non_null: &Expr,
        cursor: Option<CursorId>,
        seen_not: bool,
    ) -> DbResult<bool> {
        let Some(expr) = expr else { return Ok(false) };
        if self.compare(Some(expr), Some(non_null), cursor)? == ExprComparison::Equal {
            return Ok(non_null.op != ExprOp::Token(TK_NULL));
        }
        let left = expr.left.as_deref();
        match expr.op {
            ExprOp::Token(TK_IN) => {
                let nonempty_list = !items(expr).is_empty();
                let subquery = matches!(expr.arguments, ExprArguments::Select(_));
                if !nonempty_list && (seen_not || !subquery) {
                    return Ok(false);
                }
                self.implies_not_null(left, non_null, cursor, true)
            }
            ExprOp::Token(TK_BETWEEN) if !seen_not => {
                let [low, high] = items(expr) else {
                    return Ok(false);
                };
                Ok(
                    self.implies_not_null(Some(&low.expr), non_null, cursor, true)?
                        || self.implies_not_null(Some(&high.expr), non_null, cursor, true)?
                        || self.implies_not_null(left, non_null, cursor, true)?,
                )
            }
            ExprOp::Token(
                TK_EQ | TK_NE | TK_LT | TK_LE | TK_GT | TK_GE | TK_PLUS | TK_MINUS | TK_BITOR
                | TK_LSHIFT | TK_RSHIFT | TK_CONCAT | TK_STAR | TK_REM | TK_BITAND | TK_SLASH,
            ) => {
                let seen_not = seen_not
                    || !matches!(
                        expr.op,
                        ExprOp::Token(TK_STAR | TK_REM | TK_BITAND | TK_SLASH)
                    );
                Ok(
                    self.implies_not_null(expr.right.as_deref(), non_null, cursor, seen_not)?
                        || self.implies_not_null(left, non_null, cursor, seen_not)?,
                )
            }
            ExprOp::Token(TK_SPAN | TK_COLLATE | TK_UPLUS | TK_UMINUS) => {
                self.implies_not_null(left, non_null, cursor, seen_not)
            }
            ExprOp::Token(TK_TRUTH) if !seen_not && expr.op2 == TK_IS => {
                self.implies_not_null(left, non_null, cursor, true)
            }
            ExprOp::Token(TK_BITNOT | TK_NOT) => {
                self.implies_not_null(left, non_null, cursor, true)
            }
            _ => Ok(false),
        }
    }

    fn implies_expr(
        &mut self,
        left: &Expr,
        right: &Expr,
        cursor: Option<CursorId>,
    ) -> DbResult<bool> {
        if self.compare(Some(left), Some(right), cursor)? == ExprComparison::Equal {
            return Ok(true);
        }
        if right.op == ExprOp::Token(TK_OR) {
            for arm in [right.left.as_deref(), right.right.as_deref()]
                .into_iter()
                .flatten()
            {
                if self.implies_expr(left, arm, cursor)? {
                    return Ok(true);
                }
            }
        }
        if right.op == ExprOp::Token(TK_NOTNULL) {
            if let Some(non_null) = right.left.as_deref() {
                if self.implies_not_null(Some(left), non_null, cursor, false)? {
                    return Ok(true);
                }
            }
        }
        match iif_condition(self.context.as_deref(), left) {
            Some(condition) => self.implies_expr(condition, right, cursor),
            None => Ok(false),
        }
    }
}

fn expr_is_not_true(mut expr: &Expr) -> bool {
    match expr.op {
        ExprOp::Token(TK_NULL) => return true,
        ExprOp::Token(TK_TRUEFALSE) => {
            return token(expr).is_some_and(|bytes| bytes.eq_ignore_ascii_case(b"false"));
        }
        _ => {}
    }
    while matches!(expr.op, ExprOp::Token(TK_UPLUS | TK_UMINUS)) {
        let Some(operand) = expr.left.as_deref() else {
            return false;
        };
        expr = operand;
    }
    expr.op == ExprOp::Token(TK_INTEGER) && inline_integer(expr) == Some(0)
}

fn iif_condition<'a>(
    context: Option<&CompileContext<'_, '_, '_>>,
    expr: &'a Expr,
) -> Option<&'a Expr> {
    let args = items(expr);
    let condition = match args {
        [condition, _] => &condition.expr,
        [condition, _, fallback] if expr_is_not_true(&fallback.expr) => &condition.expr,
        _ => return None,
    };
    match expr.op {
        ExprOp::Token(TK_CASE) if expr.left.is_none() => Some(condition),
        ExprOp::Token(TK_FUNCTION) => {
            let context = context?;
            let name = token(expr)?;
            if !matches!(name.first(), Some(b'i' | b'I')) {
                return None;
            }
            let def = context
                .find_function(name, args.len() as i16, context.connection().encoding)
                .callable()?;
            (def.flags & SQLITE_FUNC_INLINE != 0
                && matches!(
                    def.implementation,
                    FunctionImplementation::Inline(InlineFunction::Iif)
                ))
            .then_some(condition)
        }
        _ => None,
    }
}

pub(crate) fn expr_implies_expr(
    context: Option<&mut CompileContext<'_, '_, '_>>,
    left: &Expr,
    right: &Expr,
    cursor: Option<CursorId>,
) -> DbResult<bool> {
    Matcher { context }.implies_expr(left, right, cursor)
}

fn bound_expr(bound: &FrameBound) -> Option<&Expr> {
    match bound {
        FrameBound::Preceding(expr) | FrameBound::Following(expr) => Some(expr),
        FrameBound::Unbounded | FrameBound::Current => None,
    }
}

/// Visit the same expression children as the walker, with SELECT traversal disabled.
fn any_expr_child<E>(
    expr: &Expr,
    mut visit: impl FnMut(&Expr) -> Result<bool, E>,
) -> Result<bool, E> {
    if expr
        .flags
        .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
    {
        return Ok(false);
    }
    if let Some(left) = expr.left.as_deref() {
        if visit(left)? {
            return Ok(true);
        }
    }
    if let Some(right) = expr.right.as_deref() {
        return visit(right);
    }
    if matches!(expr.arguments, ExprArguments::Select(_)) {
        return Ok(false);
    }
    for item in items(expr) {
        if visit(&item.expr)? {
            return Ok(true);
        }
    }
    if let Some(window) = window(expr) {
        for item in window.order_by.0.iter().chain(&window.partition.0) {
            if visit(&item.expr)? {
                return Ok(true);
            }
        }
        for child in [
            window.filter.as_deref(),
            bound_expr(&window.start),
            bound_expr(&window.end),
        ]
        .into_iter()
        .flatten()
        {
            if visit(child)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn expr_child_matches(expr: &Expr, mut visit: impl FnMut(&Expr) -> bool) -> bool {
    any_expr_child(expr, |child| {
        Ok::<_, std::convert::Infallible>(visit(child))
    })
    .unwrap_or_else(|never| match never {})
}

struct NonNullRow<F> {
    cursor: CursorId,
    right_join: bool,
    virtual_table: F,
}

impl<F: Fn(TableId) -> bool> NonNullRow<F> {
    fn excluded(&self, expr: &Expr) -> bool {
        expr.flags.contains(ExprFlags::OUTER_ON)
            || (self.right_join && expr.flags.contains(ExprFlags::INNER_ON))
    }

    fn predicate(&self, mut expr: Option<&Expr>) -> bool {
        while let Some(node) = expr {
            if self.excluded(node) {
                return false;
            }
            if node.flags.contains(ExprFlags::UNLIKELY) {
                expr = items(node).first().map(|item| &item.expr);
            } else if node.op == ExprOp::Token(TK_COLLATE) {
                expr = node.left.as_deref();
            } else {
                break;
            }
        }
        let Some(mut expr) = expr else { return false };
        if expr.op == ExprOp::Token(TK_NOTNULL) {
            return self.walk(expr.left.as_deref());
        }
        while expr.op == ExprOp::Token(TK_AND) && !self.excluded(expr) {
            if self.predicate(expr.left.as_deref()) {
                return true;
            }
            let Some(right) = expr.right.as_deref() else {
                return false;
            };
            expr = right;
        }
        self.walk(Some(expr))
    }

    fn both(&self, left: Option<&Expr>, right: Option<&Expr>) -> bool {
        self.walk(left) && self.walk(right)
    }

    fn walk(&self, expr: Option<&Expr>) -> bool {
        let Some(expr) = expr else { return false };
        if self.excluded(expr) {
            return false;
        }
        let left = expr.left.as_deref();
        let right = expr.right.as_deref();
        match opcode(expr) {
            ExprOp::Token(
                TK_ISNOT | TK_ISNULL | TK_NOTNULL | TK_IS | TK_VECTOR | TK_FUNCTION | TK_TRUTH
                | TK_CASE,
            ) => false,
            ExprOp::Column => cursor_matches(expr, self.cursor),
            ExprOp::Token(TK_AND | TK_OR) => self.both(left, right),
            ExprOp::Token(TK_IN) => !items(expr).is_empty() && self.walk(left),
            ExprOp::Token(TK_BETWEEN) => {
                self.walk(left)
                    || matches!(items(expr), [low, high] if self.both(Some(&low.expr), Some(&high.expr)))
            }
            ExprOp::Token(TK_EQ | TK_NE | TK_LT | TK_LE | TK_GT | TK_GE)
                if [left, right]
                    .into_iter()
                    .flatten()
                    .any(|expr| {
                        opcode(expr) == ExprOp::Column
                            && matches!(expr.detail, ExprDetail::Table(Some(table)) if (self.virtual_table)(table))
                    }) =>
            {
                false
            }
            _ => expr_child_matches(expr, |child| self.walk(Some(child))),
        }
    }
}

pub(crate) fn expr_implies_non_null_row(
    expr: Option<&Expr>,
    cursor: CursorId,
    right_join: bool,
    virtual_table: impl Fn(TableId) -> bool,
) -> bool {
    NonNullRow {
        cursor,
        right_join,
        virtual_table,
    }
    .predicate(expr)
}

struct IdxCover<'a> {
    cursor: CursorId,
    index: &'a Index,
}

impl IdxCover<'_> {
    fn misses_column(&self, expr: &Expr) -> bool {
        if opcode(expr) == ExprOp::Column && cursor_matches(expr, self.cursor) {
            let column = expr.column_or_variable;
            let indexed = self.index.columns.iter().any(|entry| match entry {
                IndexedColumn::Column(indexed) => u16::try_from(column) == Ok(*indexed),
                IndexedColumn::Rowid => column == XN_ROWID,
                IndexedColumn::Expression => false,
            });
            if !indexed {
                return true;
            }
        }
        expr_child_matches(expr, |child| self.misses_column(child))
    }
}

pub(crate) fn expr_covered_by_index(expr: Option<&Expr>, cursor: CursorId, index: &Index) -> bool {
    !expr.is_some_and(|expr| IdxCover { cursor, index }.misses_column(expr))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SrcListReference {
    LocalOnly = -1,
    OtherOuterSource = 0,
    RequestedSource = 1,
}

struct RefSrcList<'a> {
    sources: Option<&'a SrcList>,
    excluded: Vec<CursorId>,
    error: Option<DbError>,
}

fn select_ref_enter(
    walker: &mut Walker<'_, '_, RefSrcList<'_>>,
    select: &mut Select,
) -> WalkControl {
    let excluded = &mut walker.context.excluded;
    if let Err(error) = excluded.try_reserve(select.source.0.len()) {
        walker.context.error = Some(error.into());
        return Abort;
    }
    excluded.extend(select.source.0.iter().filter_map(|item| item.cursor));
    Continue
}

fn select_ref_leave(walker: &mut Walker<'_, '_, RefSrcList<'_>>, select: &mut Select) {
    let count = select
        .source
        .0
        .iter()
        .filter(|item| item.cursor.is_some())
        .count();
    let excluded = &mut walker.context.excluded;
    excluded.truncate(excluded.len() - count);
}

fn expr_ref_to_src_list(
    walker: &mut Walker<'_, '_, RefSrcList<'_>>,
    expr: &mut Expr,
) -> WalkControl {
    if matches!(opcode(expr), ExprOp::Column | ExprOp::Token(TK_AGG_COLUMN)) {
        let context = &walker.context;
        if context
            .sources
            .is_some_and(|sources| references_cursor(sources, expr))
        {
            walker.code |= 1;
        } else if !context.excluded.iter().any(|&id| cursor_matches(expr, id)) {
            walker.code |= 2;
        }
    }
    Continue
}

pub(crate) fn references_src_list(
    parse: &mut Parse<'_>,
    expr: &mut Expr,
    sources: Option<&SrcList>,
) -> DbResult<SrcListReference> {
    if expr.op != ExprOp::Token(TK_AGG_FUNCTION)
        || matches!(expr.arguments, ExprArguments::Select(_))
    {
        return Err(invalid("expected a name-resolved aggregate call"));
    }
    order_by(expr)?;
    let mut walker = Walker {
        parse,
        expr_callback: Some(expr_ref_to_src_list),
        select_callback: Some(select_ref_enter),
        select_exit: Some(select_ref_leave),
        depth: 0,
        code: 0,
        flags: 0,
        context: RefSrcList {
            sources,
            excluded: Vec::new(),
            error: None,
        },
    };
    if let ExprArguments::List(list) = &mut expr.arguments {
        if walk_expr_list(&mut walker, list) == Abort {
            return Err(walker
                .context
                .error
                .expect("source walker abort reports error"));
        }
    }
    if let Some(order) = expr.left.as_deref_mut() {
        if let ExprArguments::List(list) = &mut order.arguments {
            if walk_expr_list(&mut walker, list) == Abort {
                return Err(walker
                    .context
                    .error
                    .expect("source walker abort reports error"));
            }
        }
    }
    if let ExprDetail::Window(window) = &mut expr.detail {
        if walk_expr(&mut walker, window.filter.as_deref_mut()) == Abort {
            return Err(walker
                .context
                .error
                .expect("source walker abort reports error"));
        }
    }
    Ok(if walker.code & 1 != 0 {
        SrcListReference::RequestedSource
    } else if walker.code != 0 {
        SrcListReference::OtherOuterSource
    } else {
        SrcListReference::LocalOnly
    })
}

pub(crate) trait AggregateAst {
    /// Deep-copy the expression without carrying over guarded aggregate column identities.
    fn duplicate_full(&mut self, expr: &Expr) -> DbResult<Expr>;
    fn affinity(&mut self, ctx: &CompileContext<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity>;
}

pub(crate) struct AggregateScope<'a> {
    pub(crate) sources: &'a SrcList,
    pub(crate) id: AggInfoId,
    pub(crate) info: &'a mut AggInfo,
    pub(crate) group_by: Option<&'a ExprList>,
    pub(crate) mode: AggregateAnalysisMode,
}

struct AggregatePass<'a, 'b, 'scope, 'sql, 'draft> {
    compile: &'a mut CompileContext<'scope, 'sql, 'draft>,
    ast: &'a mut dyn AggregateAst,
    scope: &'a mut AggregateScope<'b>,
    limit: usize,
    error: Option<DbError>,
}

pub(crate) fn expr_analyze_aggregates(
    compile: &mut CompileContext<'_, '_, '_>,
    ast: &mut dyn AggregateAst,
    scope: &mut AggregateScope<'_>,
    expr: &mut Expr,
) -> DbResult<()> {
    if scope.info.first_register.is_some() {
        return Err(invalid(
            "cannot analyze aggregate after allocating registers",
        ));
    }
    let limit = u16::try_from(compile.connection().limits[COLUMN_LIMIT])
        .ok()
        .filter(|&n| n <= i16::MAX as u16)
        .ok_or_else(|| invalid("invalid connection column limit"))? as usize;
    let mut parse = Parse::default();
    let mut walker = Walker {
        parse: &mut parse,
        expr_callback: Some(analyze_aggregate),
        select_callback: Some(walker_depth_increase),
        select_exit: Some(walker_depth_decrease),
        depth: 0,
        code: 0,
        flags: 0,
        context: AggregatePass {
            compile,
            ast,
            scope,
            limit,
            error: None,
        },
    };
    walk_expr_nn(&mut walker, expr);
    walker.context.error.map_or(Ok(()), Err)
}

pub(crate) fn expr_analyze_agg_list(
    compile: &mut CompileContext<'_, '_, '_>,
    ast: &mut dyn AggregateAst,
    scope: &mut AggregateScope<'_>,
    list: &mut ExprList,
) -> DbResult<()> {
    for item in &mut list.0 {
        expr_analyze_aggregates(compile, ast, scope, &mut item.expr)?;
    }
    Ok(())
}

pub(crate) fn freeze_aggregate_columns(select: &mut Select) {
    let mut parse = Parse::default();
    let mut walker = Walker {
        parse: &mut parse,
        expr_callback: Some(|_, expr| {
            // The aggregate already owns a copy. Subsequent rewrites of this
            // occurrence must no longer update that saved expression.
            expr.aggregate_column_source = None;
            Continue
        }),
        select_callback: Some(crate::walker::select_walk_noop),
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
        context: (),
    };
    crate::walker::walk_select(&mut walker, Some(select));
}

fn analyze_aggregate(
    walker: &mut Walker<'_, '_, AggregatePass<'_, '_, '_, '_, '_>>,
    expr: &mut Expr,
) -> WalkControl {
    match walker.context.analyze(expr, walker.depth) {
        Ok(control) => control,
        Err(error) => {
            walker.context.error = Some(error);
            Abort
        }
    }
}

fn function_signature(expr: &Expr) -> DbResult<(&[u8], i16)> {
    if matches!(expr.arguments, ExprArguments::Select(_)) {
        return Err(invalid(
            "aggregate or function arguments cannot be a SELECT",
        ));
    }
    let token = token(expr).ok_or_else(|| invalid("resolved function has no name"))?;
    let count = i16::try_from(items(expr).len())
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many function arguments"))?;
    Ok((token, count))
}

fn can_return_subtype(compile: &CompileContext<'_, '_, '_>, expr: &Expr) -> DbResult<bool> {
    match expr.op {
        ExprOp::Token(TK_CASE | TK_UPLUS | TK_COLLATE | TK_CAST) => {}
        ExprOp::Token(TK_FUNCTION | TK_AGG_FUNCTION) => {
            let (name, arity) = function_signature(expr)?;
            let def = compile
                .find_function(name, arity, compile.connection().encoding)
                .callable()
                .ok_or_else(|| invalid("missing resolved function for subtype analysis"))?;
            if def.flags & SQLITE_RESULT_SUBTYPE != 0 {
                return Ok(true);
            }
        }
        _ => return Ok(false),
    }
    any_expr_child(expr, |child| can_return_subtype(compile, child))
}

fn index_affinity_matches(expr: Affinity, index: Affinity) -> bool {
    match expr {
        Affinity::None | Affinity::Blob => index == Affinity::Blob,
        Affinity::Text => index == Affinity::Text,
        _ => index == Affinity::Numeric,
    }
}

fn annotate(expr: &mut Expr, aggregate: AggInfoId, index: i16, rewrite_column: bool) {
    expr.aggregate = Some(aggregate);
    expr.aggregate_index = index;
    if rewrite_column && opcode(expr) == ExprOp::Column {
        expr.op = ExprOp::Token(TK_AGG_COLUMN);
    }
}

fn add_agg_info_column(info: &mut AggInfo, column: AggInfoColumn) -> DbResult<()> {
    crate::build::indexes::array_allocate(&mut info.columns, column).map(|_| ())
}

fn add_agg_info_func(info: &mut AggInfo, func: AggInfoFunc) -> DbResult<()> {
    crate::build::indexes::array_allocate(&mut info.functions, func).map(|_| ())
}

impl AggregatePass<'_, '_, '_, '_, '_> {
    fn index(&self, ordinal: usize) -> DbResult<i16> {
        if ordinal > self.limit {
            return Err(DbError::new(
                ResultCode::ERROR,
                format!("more than {} aggregate terms", self.limit),
            ));
        }
        Ok(ordinal as i16)
    }

    fn retain(&mut self, expr: &Expr, index: i16, rewrite_column: bool) -> DbResult<ExprId> {
        let aggregate = self.scope.id;
        self.compile.retain_expr_copy(expr, |expr| {
            let mut copy = self.ast.duplicate_full(expr)?;
            annotate(&mut copy, aggregate, index, rewrite_column);
            Ok(copy)
        })
    }

    fn analyze(&mut self, expr: &mut Expr, depth: i32) -> DbResult<WalkControl> {
        match opcode(expr) {
            ExprOp::Column | ExprOp::Token(TK_AGG_COLUMN | TK_IF_NULL_ROW) => {
                if let Some((cursor, table)) = self
                    .scope
                    .sources
                    .0
                    .iter()
                    .filter_map(|item| Some((item.cursor?, item.table)))
                    .find(|&(cursor, _)| cursor_matches(expr, cursor))
                {
                    let table = match expr.detail {
                        ExprDetail::Table(Some(table)) => table,
                        _ => {
                            table.ok_or_else(|| invalid("aggregate column has no source table"))?
                        }
                    };
                    if expr.aggregate.is_some_and(|id| id != self.scope.id) {
                        return Err(invalid("aggregate column belongs to a different scope"));
                    }
                    self.find_or_create_column(
                        expr,
                        cursor,
                        table,
                        i32::from(expr.column_or_variable),
                        false,
                    )?;
                }
            }
            ExprOp::Token(TK_AGG_FUNCTION) => {
                if self.scope.mode.discovers_aggregate_functions()
                    && depth == i32::from(expr.op2)
                    && expr.aggregate.is_none()
                {
                    self.analyze_function(expr)?;
                    return Ok(Prune);
                }
            }
            _ if self.scope.mode.allows_indexed_expr_substitution()
                && depth == 0
                && expr.aggregate.is_none()
                && !matches!(
                    expr.detail,
                    ExprDetail::Window(_)
                        | ExprDetail::RegisterCount(_)
                        | ExprDetail::Subroutine { .. }
                )
                && self.substitute_indexed_expr(expr)? =>
            {
                return Ok(Prune);
            }
            _ => {}
        }
        Ok(Continue)
    }

    fn find_or_create_column(
        &mut self,
        expr: &mut Expr,
        cursor: CursorId,
        table: TableId,
        column: i32,
        substitution: bool,
    ) -> DbResult<()> {
        if !expr.is_full_size() {
            return Err(invalid("aggregate analysis requires full-size expressions"));
        }
        let guarded = expr.op == ExprOp::Token(TK_IF_NULL_ROW);
        let columns = &self.scope.info.columns;
        // A rewritten guard can refresh only its own retained snapshot.
        if guarded && expr.aggregate == Some(self.scope.id) {
            if let Some(entry) = usize::try_from(expr.aggregate_index)
                .ok()
                .and_then(|position| columns.get(position))
            {
                if expr.aggregate_column_source == Some(entry.expr) {
                    let copy = self.ast.duplicate_full(expr)?;
                    if !copy.is_full_size() {
                        return Err(invalid("expected a full-size expression copy"));
                    }
                    *self.compile.expr_mut(entry.expr)? = copy;
                    return Ok(());
                }
            }
        }
        if let Some(position) = columns
            .iter()
            .position(|entry| !guarded && entry.cursor == cursor && entry.column == column)
        {
            let index = self.index(position)?;
            if substitution {
                let retained = self.retain(expr, index, false)?;
                self.scope.info.columns[position].expr = retained;
            }
            annotate(expr, self.scope.id, index, !substitution);
            return Ok(());
        }
        let index = self.index(columns.len())?;
        let grouping = if guarded {
            None
        } else {
            self.scope.group_by.and_then(|list| {
                list.0.iter().position(|item| {
                    opcode(&item.expr) == ExprOp::Column
                        && cursor_matches(&item.expr, cursor)
                        && i32::from(item.expr.column_or_variable) == column
                })
            })
        };
        let overflow = || DbError::new(ResultCode::TOOBIG, "too many aggregate sorter columns");
        let mut sorting_columns = self.scope.info.sorting_columns;
        let sorter_column = if let Some(position) = grouping {
            i32::try_from(position).map_err(|_| overflow())?
        } else {
            let column = i32::try_from(sorting_columns).map_err(|_| overflow())?;
            sorting_columns += 1;
            column
        };
        let retained = self.retain(expr, index, !substitution)?;
        add_agg_info_column(
            self.scope.info,
            AggInfoColumn {
                table,
                expr: retained,
                cursor,
                column,
                sorter_column,
            },
        )?;
        self.scope.info.sorting_columns = sorting_columns;
        annotate(expr, self.scope.id, index, !substitution);
        if guarded {
            expr.aggregate_column_source = Some(retained);
        }
        Ok(())
    }

    fn substitute_indexed_expr(&mut self, expr: &mut Expr) -> DbResult<bool> {
        let indexed_expressions = self
            .compile
            .with_parse(|parse| Ok(std::mem::take(&mut parse.indexed_exprs)))?;
        let matched: DbResult<_> = (|| {
            let mut affinity = None;
            for indexed in &indexed_expressions {
                if indexed.maybe_null_row
                    || expr_compare(
                        None,
                        Some(expr),
                        Some(&indexed.expr),
                        Some(indexed.table_cursor),
                    )? != ExprComparison::Equal
                {
                    continue;
                }
                let value = match affinity {
                    Some(value) => value,
                    None => {
                        let value = self.ast.affinity(self.compile, expr)?;
                        affinity = Some(value);
                        value
                    }
                };
                if index_affinity_matches(value, indexed.affinity) {
                    return Ok(Some((
                        indexed.table_cursor,
                        indexed.index_cursor,
                        indexed.index_column,
                    )));
                }
            }
            Ok(None)
        })();
        self.compile.with_parse(|parse| {
            parse.indexed_exprs = indexed_expressions;
            Ok(())
        })?;
        let matched = matched?;
        let Some((data_cursor, index_cursor, index_column)) = matched else {
            return Ok(false);
        };
        let Some(source) = self
            .scope
            .sources
            .0
            .iter()
            .find(|item| item.cursor == Some(data_cursor))
        else {
            return Ok(false);
        };
        if expr.flags.contains(ExprFlags::SUBTYPE_ARG) && can_return_subtype(self.compile, expr)? {
            return Ok(false);
        }
        let table = source
            .table
            .ok_or_else(|| invalid("indexed expression has no source table"))?;
        self.find_or_create_column(expr, index_cursor, table, index_column, true)?;
        Ok(true)
    }

    fn analyze_function(&mut self, expr: &mut Expr) -> DbResult<()> {
        if !expr.is_full_size() {
            return Err(invalid("aggregate analysis requires full-size expressions"));
        }
        for (position, func) in self.scope.info.functions.iter().enumerate() {
            let current = self.compile.expr(func.expr)?;
            let duplicate = current.flags.contains(ExprFlags::SUBTYPE_ARG)
                == expr.flags.contains(ExprFlags::SUBTYPE_ARG)
                && expr_compare(None, Some(current), Some(expr), None)? == ExprComparison::Equal;
            if duplicate {
                annotate(expr, self.scope.id, self.index(position)?, false);
                return Ok(());
            }
        }
        let index = self.index(self.scope.info.functions.len())?;
        let (name, arity) = function_signature(expr)?;
        let (function, definition) = self.compile.retain_aggregate_overload(name, arity)?;
        let flags = definition.flags;
        let distinct = expr.flags.contains(ExprFlags::DISTINCT);
        let order = order_by(expr)?;
        let (mut order_by_payload, mut order_by_unique, mut use_subtype) = (false, false, false);
        let mut needs_order_cursor = false;
        if let Some(order) = order.filter(|_| flags & SQLITE_FUNC_NEEDCOLL == 0) {
            if arity == 0 {
                return Err(invalid("aggregate ORDER BY requires an argument"));
            }
            needs_order_cursor = true;
            let same_key = order.0.len() == 1
                && arity == 1
                && expr_compare(
                    None,
                    Some(&order.0[0].expr),
                    Some(&items(expr)[0].expr),
                    None,
                )? == ExprComparison::Equal;
            order_by_payload = !same_key;
            order_by_unique = same_key && distinct;
            use_subtype = flags & SQLITE_SUBTYPE != 0;
        }
        let needs_distinct_cursor = distinct && !order_by_unique;
        let retained = self.retain(expr, index, false)?;
        self.compile.store_aggregate_definition(retained, definition)?;
        let cursors =
            NonZeroU32::new(u32::from(needs_order_cursor) + u32::from(needs_distinct_cursor))
                .map(|count| self.compile.alloc_cursors(count))
                .transpose()?;
        let order_by_cursor = cursors.filter(|_| needs_order_cursor);
        let distinct_cursor = cursors
            .filter(|_| needs_distinct_cursor)
            .map(|first| CursorId(first.0 + u32::from(needs_order_cursor)));
        add_agg_info_func(
            self.scope.info,
            AggInfoFunc {
                expr: retained,
                function,
                distinct_cursor,
                distinct_open: None,
                order_by_cursor,
                order_by_payload,
                order_by_unique,
                use_subtype,
            },
        )?;
        annotate(expr, self.scope.id, index, false);
        Ok(())
    }
}

fn new_temp_range(parse: &mut Parse<'_>, count: u32) -> DbResult<Register> {
    let end = parse
        .registers
        .checked_add(count)
        .filter(|&end| end <= i32::MAX as u32)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many VDBE registers"))?;
    let first = Register(parse.registers + 1);
    parse.registers = end;
    Ok(first)
}

pub(crate) fn get_temp_reg(parse: &mut Parse<'_>) -> DbResult<Register> {
    let last = parse.temporary_registers.iter().rposition(Option::is_some);
    match last {
        Some(index) => Ok(parse.temporary_registers[index]
            .take()
            .expect("occupied temp register")),
        None => new_temp_range(parse, 1),
    }
}

pub(crate) fn release_temp_reg(parse: &mut Parse<'_>, reg: Register) {
    if reg.0 == 0 {
        return;
    }
    debug_assert!(!parse.temporary_registers.contains(&Some(reg)));
    if let Some(empty) = parse
        .temporary_registers
        .iter_mut()
        .find(|slot| slot.is_none())
    {
        *empty = Some(reg);
    }
}

pub(crate) fn get_temp_range(parse: &mut Parse<'_>, count: u32) -> DbResult<Register> {
    if count == 1 {
        return get_temp_reg(parse);
    }
    if let Some((first, size)) = &mut parse.temporary_range {
        if count <= *size {
            let start = *first;
            first.0 += count;
            *size -= count;
            return Ok(start);
        }
    }
    if count == 0 {
        return Ok(Register(0));
    }
    new_temp_range(parse, count)
}

pub(crate) fn release_temp_range(parse: &mut Parse<'_>, first: Register, count: u32) {
    if count == 1 {
        release_temp_reg(parse, first);
    } else if count > parse.temporary_range.map_or(0, |(_, size)| size) {
        parse.temporary_range = Some((first, count));
    }
}

pub(crate) fn clear_temp_reg_cache(parse: &mut Parse<'_>) {
    parse.temporary_registers.fill(None);
    // The C cache clears the count but preserves the starting register.
    if let Some((_, count)) = &mut parse.temporary_range {
        *count = 0;
    }
}

pub(crate) fn touch_register(parse: &mut Parse<'_>, reg: Register) {
    parse.registers = parse.registers.max(reg.0);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;
    use core::sqliteint::{
        AuthorizerDecision, AuthorizerRequest, CollationHost, ConflictAction, ConnectionId,
        ConnectionView, DbId, DiagnosticHost, ExprListRef, ExprOrigin, FrameExclude, FuncDef,
        FunctionId, FunctionResolution, IndexId, IndexKind, IndexSample, IndexedExpr, OpenState,
        ParseTail, SchemaId, SchemaInitInfo, SchemaRoot, SortFlags, SqlHost, SrcItem, StatementId,
        Table, Trigger, TriggerId, VirtualTableId, WindowFrame, SQLITE_N_LIMIT,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use std::cell::Cell;
    use std::sync::Arc;
    use syntax::parse::{TK_BLOB, TK_FLOAT, TK_SELECT};
    use vm::vdbeaux::part_02::BindReprepare;

    const TABLE: TableId = TableId(44);
    const CURSOR: CursorId = CursorId(3);
    const AGGREGATE: AggInfoId = AggInfoId(7);
    const OLD: StatementId = StatementId(12);

    fn term(op: u8) -> Expr {
        Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0))
    }

    fn named(op: u8, name: &[u8]) -> Expr {
        let mut expr = term(op);
        expr.literal = ExprLiteral::Token(name.into());
        expr
    }

    fn integer(value: u32) -> Expr {
        let mut expr = term(TK_INTEGER);
        expr.literal = ExprLiteral::Integer(value);
        expr.flags.insert(ExprFlags::INT_VALUE);
        expr
    }

    fn column(cursor: i32, column: i16) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.detail = ExprDetail::Table(Some(TABLE));
        expr.table_or_register = cursor;
        expr.column_or_variable = column;
        expr
    }

    fn unary(op: u8, left: Expr) -> Expr {
        let mut expr = term(op);
        expr.left = Some(Box::new(left));
        expr
    }

    fn null_row_guard(cursor: CursorId, value: Expr) -> Expr {
        let mut expr = unary(TK_IF_NULL_ROW, value);
        expr.table_or_register = cursor.0.try_into().unwrap();
        expr
    }

    fn binary(op: u8, left: Expr, right: Expr) -> Expr {
        let mut expr = unary(op, left);
        expr.right = Some(Box::new(right));
        expr
    }

    fn list<const N: usize>(expressions: [Expr; N]) -> ExprList {
        ExprList(
            expressions
                .into_iter()
                .map(|expr| ExprListItem {
                    expr,
                    name: None,
                    name_kind: Default::default(),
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
                })
                .collect(),
        )
    }

    fn select(query: Select) -> Expr {
        let mut expr = term(TK_SELECT);
        expr.arguments = ExprArguments::Select(Box::new(query));
        expr
    }

    fn source(cursor: u32) -> SrcList {
        SrcList(vec![SrcItem {
            cursor: Some(CursorId(cursor)),
            table: Some(TABLE),
            ..SrcItem::default()
        }])
    }

    fn filtered(mut call: Expr, filter: Expr) -> Expr {
        call.flags.insert(ExprFlags::WIN_FUNC);
        call.detail = ExprDetail::Window(Box::new(Window {
            name: None,
            base: None,
            partition: ExprList::default(),
            order_by: ExprList::default(),
            frame: WindowFrame::Filter,
            start: FrameBound::Unbounded,
            end: FrameBound::Current,
            implicit_frame: false,
            exclude: FrameExclude::Unspecified,
            filter: Some(Box::new(filter)),
            function: None,
            owner: None,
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
        call
    }

    fn function<const N: usize>(op: u8, name: &[u8], expressions: [Expr; N]) -> Expr {
        let mut expr = named(op, name);
        expr.arguments = ExprArguments::List(list(expressions));
        expr
    }

    fn ordered(function: Expr, key: Expr) -> Expr {
        let mut function = function;
        let mut order = term(TK_ORDER);
        order.arguments = ExprArguments::List(list([key]));
        function.left = Some(Box::new(order));
        function
    }

    #[test]
    fn compare_distinguishes_collation_scope_list_order_and_schema_cursors() {
        use ExprComparison::*;
        let a = binary(TK_EQ, column(3, 1), integer(7));
        let mut b = named(TK_COLLATE, b"NOCASE");
        b.left = Some(Box::new(binary(TK_EQ, column(-1, 1), integer(7))));
        assert_eq!(
            expr_compare(None, Some(&a), Some(&b), Some(CURSOR)),
            Ok(CollationDiffers)
        );
        assert_eq!(
            expr_compare_skip(Some(&a), Some(&b), Some(CURSOR)),
            Ok(Equal)
        );
        assert_eq!(expr_compare_skip(Some(&a), Some(&b), None), Ok(Different));
        assert_eq!(
            expr_compare(None, Some(&column(3, 1)), Some(&column(4, 1)), Some(CURSOR)),
            Ok(Different)
        );
        let mut a = list([a]);
        let mut b = list([b]);
        assert_eq!(
            expr_list_compare(Some(&a), Some(&b), Some(CURSOR)),
            Ok(ExprListComparison::Different)
        );
        b.0[0].expr = *b.0[0].expr.left.take().unwrap();
        assert_eq!(
            expr_list_compare(Some(&a), Some(&b), Some(CURSOR)),
            Ok(ExprListComparison::Equal)
        );
        a.0[0].sort_flags = SortFlags::DESC;
        assert_eq!(
            expr_list_compare(Some(&a), Some(&b), Some(CURSOR)),
            Ok(ExprListComparison::Different)
        );
        b.0[0].sort_flags = SortFlags::DESC;
        b.0[0].expr.flags.insert(ExprFlags::COMMUTED);
        assert_eq!(
            expr_list_compare(Some(&a), Some(&b), Some(CURSOR)),
            Ok(ExprListComparison::Indeterminate)
        );
    }

    #[test]
    fn compare_normalizes_integer_tokens_and_folded_constants() {
        use ExprComparison::{Different, Equal};
        let one = || named(TK_INTEGER, b"1");
        let mut folded = integer(1);
        folded.op2 = 1; // 2 IS NOT NULL
        let result = binary(TK_PLUS, one(), folded);
        let order = binary(TK_PLUS, one(), one());
        let compare = |a: &Expr, b: &Expr| expr_compare(None, Some(a), Some(b), None);
        assert_eq!(compare(&result, &order), Ok(Equal));
        assert_eq!(compare(&order, &result), Ok(Equal));
        assert_eq!(
            compare(&named(TK_INTEGER, b"0x7fffffff"), &integer(i32::MAX as u32)),
            Ok(Equal)
        );
        assert_eq!(
            compare(&named(TK_INTEGER, b"2147483648"), &integer(i32::MIN as u32)),
            Ok(Different)
        );
        assert_eq!(
            compare(&named(TK_INTEGER, b"1.0"), &integer(1)),
            Ok(Different)
        );
        let large = named(TK_INTEGER, b"2147483648");
        assert_eq!(compare(&large, &large), Ok(Equal));
        assert_eq!(
            compare(&large, &named(TK_INTEGER, b"02147483648")),
            Ok(Different)
        );
    }

    #[test]
    fn compare_uses_window_filter_and_refuses_to_prove_subqueries_equal() {
        let a = filtered(
            function(TK_AGG_FUNCTION, b"sum", [column(3, 0)]),
            integer(1),
        );
        let b = filtered(
            function(TK_AGG_FUNCTION, b"SUM", [column(3, 0)]),
            integer(1),
        );
        let c = filtered(
            function(TK_AGG_FUNCTION, b"sum", [column(3, 0)]),
            integer(0),
        );
        assert_eq!(
            expr_compare(None, Some(&a), Some(&b), None),
            Ok(ExprComparison::Equal)
        );
        assert_eq!(
            expr_compare(None, Some(&a), Some(&c), None),
            Ok(ExprComparison::Different)
        );
        let query = select(Select {
            result: list([integer(1)]),
            ..Select::default()
        });
        assert_eq!(
            expr_compare(None, Some(&query), Some(&query), None),
            Ok(ExprComparison::Different)
        );
    }

    #[test]
    fn implication_does_not_infer_nonnull_from_null_safe_or_negated_subquery() {
        let not_null = unary(TK_NOTNULL, column(3, 1));
        let equality = binary(TK_EQ, column(3, 1), integer(5));
        let null_safe = binary(TK_IS, column(3, 1), integer(5));
        assert_eq!(
            expr_implies_expr(None, &equality, &not_null, None),
            Ok(true)
        );
        assert_eq!(
            expr_implies_expr(None, &null_safe, &not_null, None),
            Ok(false)
        );
        let mut contains = unary(TK_IN, column(3, 1));
        contains.arguments = ExprArguments::Select(Box::default());
        assert_eq!(
            expr_implies_expr(None, &contains, &not_null, None),
            Ok(true)
        );
        assert_eq!(
            expr_implies_expr(None, &unary(TK_NOT, contains), &not_null, None),
            Ok(false)
        );
        let mut case = term(TK_CASE);
        case.arguments = ExprArguments::List(list([
            column(3, 1),
            integer(5),
            unary(TK_UMINUS, named(TK_INTEGER, b"000")),
        ]));
        assert_eq!(
            expr_implies_expr(None, &case, &column(3, 1), None),
            Ok(true)
        );
        case.left = Some(Box::new(integer(1)));
        assert_eq!(
            expr_implies_expr(None, &case, &column(3, 1), None),
            Ok(false)
        );
    }

    #[test]
    fn non_null_row_respects_join_marks_and_virtual_table_comparisons() {
        let check = |expr: &Expr, right_join| {
            expr_implies_non_null_row(Some(expr), CURSOR, right_join, |_| false)
        };
        let nested = |op| binary(op, column(3, 1), integer(1));
        assert!(check(&nested(TK_AND), false));
        assert!(!check(&nested(TK_OR), false));
        assert!(!check(&unary(TK_NOT, nested(TK_AND)), false));
        let mut non_null = unary(TK_NOTNULL, column(3, 1));
        assert!(check(&non_null, false));
        non_null.flags.insert(ExprFlags::INNER_ON);
        assert!(check(&non_null, false));
        assert!(!check(&non_null, true));
        non_null.flags.insert(ExprFlags::OUTER_ON);
        assert!(!check(&non_null, false));
        let equality = binary(TK_EQ, column(3, 1), column(9, 1));
        assert!(check(&equality, false));
        assert!(!expr_implies_non_null_row(
            Some(&equality),
            CURSOR,
            false,
            |id| id == TABLE
        ));
    }

    #[test]
    fn covering_index_requires_the_column_not_an_expression_or_other_cursor() {
        let index = Index {
            name: b"wide".as_slice().into(),
            columns: vec![
                IndexedColumn::Column(71),
                IndexedColumn::Expression,
                IndexedColumn::Rowid,
            ],
            row_estimates: Vec::new(),
            table: TABLE,
            affinities: Vec::new(),
            schema: SchemaId(0),
            sort_orders: Vec::new(),
            collations: Vec::new(),
            predicate: None,
            expressions: ExprList::default(),
            root: SchemaRoot::Page(3),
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
            has_expression: true,
            not_indexed_columns: u64::MAX,
        };
        let mixed = binary(TK_PLUS, column(3, 71), column(9, 400));
        assert!(expr_covered_by_index(Some(&mixed), CURSOR, &index));
        assert!(expr_covered_by_index(
            Some(&column(3, XN_ROWID)),
            CURSOR,
            &index
        ));
        assert!(!expr_covered_by_index(Some(&column(3, 72)), CURSOR, &index));
        let query = select(Select {
            result: list([column(3, 72)]),
            ..Select::default()
        });
        assert!(expr_covered_by_index(Some(&query), CURSOR, &index));
    }

    #[test]
    fn source_references_pop_nested_cursor_scopes_and_inspect_order_and_filter() {
        let requested = source(3);
        let local = || {
            select(Select {
                result: list([column(5, 0)]),
                source: source(5),
                ..Select::default()
            })
        };
        let mut parse = Parse::default();
        let mut call = function(TK_AGG_FUNCTION, b"sum", [local()]);
        assert_eq!(
            references_src_list(&mut parse, &mut call, Some(&requested)),
            Ok(SrcListReference::LocalOnly)
        );
        let mut call = ordered(call, column(5, 0));
        assert_eq!(
            references_src_list(&mut parse, &mut call, Some(&requested)),
            Ok(SrcListReference::OtherOuterSource)
        );
        let mut call = filtered(call, column(3, 0));
        assert_eq!(
            references_src_list(&mut parse, &mut call, Some(&requested)),
            Ok(SrcListReference::RequestedSource)
        );
    }

    struct Host {
        init: SchemaInitInfo,
        limits: [i32; SQLITE_N_LIMIT],
        flags: ConnectionFlags,
        function: Option<FuncDef>,
        binding: Option<Mem<'static>>,
        binding_reads: Cell<usize>,
    }

    impl Default for Host {
        fn default() -> Self {
            Self {
                init: SchemaInitInfo::default(),
                limits: HARD_LIMITS,
                flags: ConnectionFlags::default(),
                function: None,
                binding: None,
                binding_reads: Cell::new(0),
            }
        }
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(1),
                databases: &[],
                encoding: Encoding::Utf8,
                flags: self.flags,
                db_flags: Default::default(),
                disabled_optimizations: 0,
                limits: &self.limits,
                schema_load: &self.init,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }
        fn retained_binding(
            &self,
            statement: StatementId,
            parameter: NonZeroU32,
        ) -> DbResult<Option<&Mem<'_>>> {
            assert_eq!((statement, parameter.get()), (OLD, 1));
            self.binding_reads.set(self.binding_reads.get() + 1);
            Ok(self.binding.as_ref())
        }
        fn find_function(
            &self,
            name: &[u8],
            arity: i16,
            _: Encoding,
            _: bool,
        ) -> FunctionResolution<'_> {
            self.function
                .as_ref()
                .filter(|function| {
                    function.name.eq_ignore_ascii_case(name) && function.arity == arity
                })
                .map_or(FunctionResolution::Missing, FunctionResolution::Callable)
        }
        fn function_id(&self, _: &FuncDef) -> DbResult<FunctionId> {
            Ok(FunctionId(17))
        }
        fn schema(&self, _: DbId) -> DbResult<CatalogSchema<'_>> {
            unreachable!()
        }
        fn table(&self, _: TableId) -> DbResult<&Table> {
            unreachable!()
        }
        fn index(&self, _: IndexId) -> DbResult<&Index> {
            unreachable!()
        }
        fn trigger(&self, _: TriggerId) -> DbResult<&Trigger> {
            unreachable!()
        }
        fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]> {
            unreachable!()
        }
        fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()> {
            unreachable!()
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            unreachable!()
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            unreachable!()
        }
        fn authorize(&mut self, _: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            unreachable!()
        }
        fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId> {
            unreachable!()
        }
        fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan> {
            unreachable!()
        }
        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            unreachable!()
        }
        fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            unreachable!()
        }
        fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()> {
            unreachable!()
        }
        fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()> {
            unreachable!()
        }
        fn sql_host(&mut self) -> &mut dyn SqlHost {
            unreachable!()
        }
    }

    fn in_context<T>(
        host: &mut Host,
        test: impl FnOnce(&mut CompileContext<'_, '_, '_>) -> T,
    ) -> T {
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 100);
        let tail = ParseTail {
            reprepare: Some(OLD),
            ..ParseTail::default()
        };
        test(&mut CompileContext::new(
            &mut state,
            Default::default(),
            tail,
            0,
        ))
    }

    #[test]
    fn binding_specialization_distinguishes_storage_class_and_honors_qpsg() {
        let mut variable = term(TK_VARIABLE);
        variable.column_or_variable = 1;
        let mut host = Host {
            binding: Some(Mem::from_bound_value(
                Value::Integer(1),
                ValueSettings::default(),
            )),
            ..Host::default()
        };
        in_context(&mut host, |context| {
            assert_eq!(
                expr_compare(Some(context), Some(&variable), Some(&integer(1)), None),
                Ok(ExprComparison::Equal)
            );
            let real = named(TK_FLOAT, b"1.0");
            assert_eq!(
                expr_compare(Some(context), Some(&variable), Some(&real), None),
                Ok(ExprComparison::Different)
            );
            assert_eq!(
                context.with_vdbe(|code| code.reprepare_on_bind().policy(1)),
                Ok(BindReprepare::Any)
            );
        });
        assert_eq!(host.binding_reads.get(), 2);
        host.flags.insert(ConnectionFlags::ENABLE_QPSG);
        in_context(&mut host, |context| {
            assert_eq!(
                expr_compare(Some(context), Some(&variable), Some(&integer(1)), None),
                Ok(ExprComparison::Different)
            );
            assert_eq!(
                expr_compare(Some(context), Some(&variable), Some(&variable), None),
                Ok(ExprComparison::Equal)
            );
            assert_eq!(
                context.with_vdbe(|code| code.reprepare_on_bind().policy(1)),
                Ok(BindReprepare::None)
            );
        });
        assert_eq!(host.binding_reads.get(), 2);
    }

    #[test]
    fn binding_specialization_compares_utf16_text_without_its_terminator() {
        use ExprComparison::{Different, Equal};
        let mut variable = term(TK_VARIABLE);
        variable.column_or_variable = 1;
        let plain = named(TK_STRING, b"A");
        let mut with_nul = named(TK_CAST, b"TEXT");
        with_nul.left = Some(Box::new(named(TK_BLOB, b"x'4100'")));
        for (encoding, bytes) in [
            (Encoding::Utf16Le, [b'A', 0, 0, 0]),
            (Encoding::Utf16Be, [0, b'A', 0, 0]),
        ] {
            for (len, expected) in [(2, [Equal, Different]), (4, [Different, Equal])] {
                let mut host = Host {
                    binding: Some(Mem::from_bound_value(
                        Value::Text {
                            bytes: bytes[..len].to_vec(),
                            encoding,
                        },
                        ValueSettings::default(),
                    )),
                    ..Host::default()
                };
                in_context(&mut host, |context| {
                    for (literal, comparison) in [&plain, &with_nul].into_iter().zip(expected) {
                        assert_eq!(
                            expr_compare(Some(context), Some(&variable), Some(literal), None),
                            Ok(comparison)
                        );
                    }
                });
            }
        }
    }

    #[test]
    fn only_the_inline_iif_overload_proves_its_condition() {
        let call = function(
            TK_FUNCTION,
            b"IIF",
            [column(3, 0), integer(7), named(TK_INTEGER, b"0x0")],
        );
        let mut host = Host {
            function: Some(FuncDef {
                name: Arc::from(&b"iif"[..]),
                arity: 3,
                encoding: Encoding::Utf8,
                flags: SQLITE_FUNC_INLINE,
                implementation: FunctionImplementation::Inline(InlineFunction::Iif),
                destructor: None,
            }),
            ..Host::default()
        };
        let prove = |context: &mut CompileContext<'_, '_, '_>| {
            expr_implies_expr(Some(context), &call, &column(3, 0), None)
        };
        assert_eq!(in_context(&mut host, prove), Ok(true));
        host.function.as_mut().unwrap().implementation =
            FunctionImplementation::Scalar(Arc::new(|_, _| {}));
        assert_eq!(in_context(&mut host, prove), Ok(false));
    }

    fn fixture_copy(expr: &Expr) -> DbResult<Expr> {
        let mut copy = Expr::new(expr.op, expr.origin);
        copy.affinity = expr.affinity;
        copy.op2 = expr.op2;
        copy.flags = expr.flags;
        copy.literal = match &expr.literal {
            ExprLiteral::None => ExprLiteral::None,
            ExprLiteral::Integer(value) => ExprLiteral::Integer(*value),
            ExprLiteral::Token(bytes) => ExprLiteral::Token(bytes.clone()),
        };
        copy.left = expr
            .left
            .as_deref()
            .map(fixture_copy)
            .transpose()?
            .map(Box::new);
        copy.right = expr
            .right
            .as_deref()
            .map(fixture_copy)
            .transpose()?
            .map(Box::new);
        copy.arguments = match &expr.arguments {
            ExprArguments::None => ExprArguments::None,
            ExprArguments::List(list) => ExprArguments::List(ExprList(
                list.0
                    .iter()
                    .map(|item| {
                        let mut copy = self::list([fixture_copy(&item.expr)?]).0.remove(0);
                        copy.sort_flags = item.sort_flags;
                        Ok(copy)
                    })
                    .collect::<DbResult<_>>()?,
            )),
            ExprArguments::Select(_) => panic!("unexpected fixture copy of SELECT"),
        };
        copy.detail = match expr.detail {
            ExprDetail::None => ExprDetail::None,
            ExprDetail::Table(id) => ExprDetail::Table(id),
            _ => panic!("unexpected fixture expression detail"),
        };
        copy.table_or_register = expr.table_or_register;
        copy.column_or_variable = expr.column_or_variable;
        copy.aggregate = expr.aggregate;
        copy.aggregate_index = expr.aggregate_index;
        Ok(copy)
    }

    struct Ast;

    impl AggregateAst for Ast {
        fn duplicate_full(&mut self, expr: &Expr) -> DbResult<Expr> {
            fixture_copy(expr)
        }
        fn affinity(&mut self, _: &CompileContext<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity> {
            Ok(expr.affinity)
        }
    }

    fn aggregate_host(flags: u32) -> Host {
        Host {
            function: Some(FuncDef {
                name: Arc::from(&b"combine"[..]),
                arity: 1,
                encoding: Encoding::Utf8,
                flags,
                implementation: FunctionImplementation::Aggregate {
                    step: Arc::new(|_, _| {}),
                    finalize: Arc::new(|_| {}),
                    window: None,
                },
                destructor: None,
            }),
            ..Host::default()
        }
    }

    #[test]
    fn aggregate_discovery_deduplicates_by_subtype_and_select_depth() {
        let mut host = aggregate_host(SQLITE_SUBTYPE);
        let sources = source(3);
        let mut info = AggInfo::default();
        let aggregate = || {
            let mut call = ordered(
                function(TK_AGG_FUNCTION, b"combine", [column(3, 0)]),
                column(3, 0),
            );
            call.flags.insert(ExprFlags::DISTINCT);
            call
        };
        in_context(&mut host, |context| {
            let mut root = aggregate();
            let mut scope = AggregateScope {
                sources: &sources,
                id: AGGREGATE,
                info: &mut info,
                group_by: None,
                mode: AggregateAnalysisMode::Discover,
            };
            expr_analyze_aggregates(context, &mut Ast, &mut scope, &mut root).unwrap();
            let mut outer_call = aggregate();
            outer_call.op2 = 1;
            outer_call.flags.insert(ExprFlags::SUBTYPE_ARG);
            let local = function(TK_AGG_FUNCTION, b"combine", [column(5, 0)]);
            let sub = select(Select {
                result: list([local, outer_call]),
                source: source(5),
                ..Select::default()
            });
            let mut expressions = list([aggregate(), sub]);
            expr_analyze_agg_list(context, &mut Ast, &mut scope, &mut expressions).unwrap();
            let ExprArguments::Select(sub) = &expressions.0[1].expr.arguments else {
                unreachable!()
            };
            assert_eq!(expressions.0[0].expr.aggregate_index, 0);
            assert_eq!(sub.result.0[0].expr.aggregate, None);
            assert_eq!(sub.result.0[1].expr.aggregate_index, 1);
            assert_eq!(root.aggregate, Some(AGGREGATE));
            assert!(info.columns.is_empty());
            assert_eq!(info.functions.len(), 2);
            assert_eq!(
                expr_compare(
                    None,
                    Some(context.expr(info.functions[0].expr).unwrap()),
                    Some(&root),
                    None,
                ),
                Ok(ExprComparison::Equal)
            );
            for (index, function) in info.functions.iter().enumerate() {
                assert_eq!(function.function, FunctionId(17));
                assert_eq!(function.order_by_cursor, Some(CursorId(index as u32)));
                assert_eq!(function.distinct_cursor, None);
                assert!(!function.order_by_payload);
                assert!(function.order_by_unique && function.use_subtype);
            }
        });
    }

    #[test]
    fn aggregate_limit_aborts_the_list_and_collation_sensitive_order_is_ignored() {
        let mut host = aggregate_host(SQLITE_FUNC_NEEDCOLL);
        host.limits[COLUMN_LIMIT] = 0;
        let mut info = AggInfo::default();
        let sources = source(3);
        let mut scope = AggregateScope {
            sources: &sources,
            id: AGGREGATE,
            info: &mut info,
            group_by: None,
            mode: AggregateAnalysisMode::Discover,
        };
        let mut first = ordered(
            function(TK_AGG_FUNCTION, b"combine", [integer(1)]),
            integer(2),
        );
        first.flags.insert(ExprFlags::DISTINCT);
        let mut expressions = list([
            first,
            function(TK_AGG_FUNCTION, b"combine", [integer(2)]),
            column(3, 0),
        ]);
        let error = in_context(&mut host, |context| {
            expr_analyze_agg_list(context, &mut Ast, &mut scope, &mut expressions).unwrap_err()
        });
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"more than 0 aggregate terms");
        assert_eq!(expressions.0[2].expr.op, ExprOp::Column);
        assert!(info.columns.is_empty());
        assert_eq!(info.functions.len(), 1);
        assert_eq!(info.functions[0].order_by_cursor, None);
        assert_eq!(info.functions[0].distinct_cursor, Some(CursorId(0)));
    }

    #[test]
    fn aggregate_passes_refresh_a_rewritten_detached_guard_without_merging_its_copy() {
        in_context(&mut Host::default(), |context| {
            let sources = source(3);
            let group_by = list([column(3, 0)]);
            let mut info = AggInfo {
                sorting_columns: 1,
                ..AggInfo::default()
            };
            let mut scope = AggregateScope {
                sources: &sources,
                id: AGGREGATE,
                info: &mut info,
                group_by: Some(&group_by),
                mode: AggregateAnalysisMode::Discover,
            };
            let mut tree = unary(TK_UPLUS, null_row_guard(CURSOR, integer(7)));
            expr_analyze_aggregates(context, &mut Ast, &mut scope, &mut tree).unwrap();
            let retained = scope.info.columns[0].expr;
            assert_eq!(
                tree.left.as_ref().unwrap().aggregate_column_source,
                Some(retained)
            );
            assert_eq!(
                context.expr(retained).unwrap().aggregate_column_source,
                None
            );

            scope.mode = AggregateAnalysisMode::Arguments;
            let copy = fixture_copy(&tree).unwrap();
            tree.left.as_mut().unwrap().left = Some(Box::new(integer(9)));
            let mut expressions = list([copy, tree]);
            expr_analyze_agg_list(context, &mut Ast, &mut scope, &mut expressions).unwrap();
            let copy = expressions.0[0].expr.left.as_ref().unwrap();
            let original = expressions.0[1].expr.left.as_ref().unwrap();
            assert_eq!(copy.aggregate_index, 1);
            assert_eq!(copy.aggregate_column_source, Some(info.columns[1].expr));
            assert_ne!(copy.aggregate_column_source, Some(retained));
            assert_eq!(original.aggregate_index, 0);
            assert_eq!(original.aggregate_column_source, Some(retained));
            assert_eq!(info.columns.len(), 2);
            assert_eq!(info.columns[0].sorter_column, 1);
            assert_eq!(info.columns[1].sorter_column, 2);
            for (entry, value) in info.columns.iter().zip([9, 7]) {
                let saved = context.expr(entry.expr).unwrap();
                assert!(matches!(
                    saved.left.as_ref().unwrap().literal,
                    ExprLiteral::Integer(n) if n == value
                ));
            }
        });
    }

    #[test]
    fn argument_pass_substitutes_only_safe_expression_index_entries() {
        let sources = source(3);
        let group_by = list([column(3, 0)]);
        let indexed = |cursor| binary(TK_PLUS, column(cursor, 0), integer(1));
        let mut host = Host::default();
        in_context(&mut host, |context| {
            context
                .with_parse(|parse| {
                    for (index_cursor, maybe_null_row, affinity) in [
                        (4, true, Affinity::Blob),
                        (5, false, Affinity::Text),
                        (6, false, Affinity::Blob),
                    ] {
                        parse.indexed_exprs.push(IndexedExpr {
                            expr: indexed(-1),
                            table_cursor: CURSOR,
                            index_cursor: CursorId(index_cursor),
                            index_column: 2,
                            maybe_null_row,
                            affinity,
                        });
                    }
                    Ok(())
                })
                .unwrap();
            let mut info = AggInfo {
                sorting_columns: 1,
                ..AggInfo::default()
            };
            let mut scope = AggregateScope {
                sources: &sources,
                id: AGGREGATE,
                info: &mut info,
                group_by: Some(&group_by),
                mode: AggregateAnalysisMode::Arguments,
            };
            let sub = select(Select {
                result: list([indexed(3)]),
                ..Select::default()
            });
            let mut expressions = list([indexed(3), sub, column(3, 0)]);
            expr_analyze_agg_list(context, &mut Ast, &mut scope, &mut expressions).unwrap();
            assert_eq!(expressions.0[0].expr.op, ExprOp::Token(TK_PLUS));
            assert_eq!(expressions.0[0].expr.aggregate, Some(AGGREGATE));
            assert_eq!(
                expressions.0[0].expr.left.as_ref().unwrap().op,
                ExprOp::Column
            );
            assert_eq!(expressions.0[2].expr.op, ExprOp::Token(TK_AGG_COLUMN));
            assert_eq!(info.columns.len(), 2);
            let projections: Vec<_> = info
                .columns
                .iter()
                .map(|column| (column.cursor, column.column, column.sorter_column))
                .collect();
            assert_eq!(projections, [(CursorId(6), 2, 1), (CURSOR, 0, 0)]);
        });
    }

    struct FailingCopy;

    impl AggregateAst for FailingCopy {
        fn duplicate_full(&mut self, _: &Expr) -> DbResult<Expr> {
            Err(DbError::new(ResultCode::NOMEM, "copy failed"))
        }

        fn affinity(&mut self, _: &CompileContext<'_, '_, '_>, _: &Expr) -> DbResult<Affinity> {
            unreachable!()
        }
    }

    #[test]
    fn aggregate_guard_refresh_preserves_other_snapshots_and_propagates_copy_failure() {
        in_context(&mut Host::default(), |context| {
            let mut live = null_row_guard(CURSOR, integer(7));
            let mut info = AggInfo::default();
            let sources = source(3);
            let mut scope = AggregateScope {
                sources: &sources,
                id: AGGREGATE,
                info: &mut info,
                group_by: None,
                mode: AggregateAnalysisMode::Discover,
            };
            expr_analyze_aggregates(context, &mut Ast, &mut scope, &mut live).unwrap();
            let id = scope.info.columns[0].expr;
            assert_eq!(live.aggregate_column_source, Some(id));
            let mut sibling = fixture_copy(&live).unwrap();
            live.left = Some(Box::new(integer(9)));
            let error = expr_analyze_aggregates(context, &mut FailingCopy, &mut scope, &mut live)
                .unwrap_err();
            assert_eq!(error.code, ResultCode::NOMEM);
            assert_eq!(scope.info.columns[0].expr, id);
            let preserved = context.expr(id).unwrap();
            assert_eq!(preserved.aggregate_column_source, None);
            assert!(matches!(
                preserved.left.as_ref().unwrap().literal,
                ExprLiteral::Integer(7)
            ));

            expr_analyze_aggregates(context, &mut Ast, &mut scope, &mut sibling).unwrap();
            let saved = scope.info.columns[1].expr;
            assert_ne!(id, saved);
            assert_eq!(sibling.aggregate_index, 1);
            assert_eq!(sibling.aggregate_column_source, Some(saved));
            expr_analyze_aggregates(context, &mut Ast, &mut scope, &mut live).unwrap();
            assert_eq!(info.columns.len(), 2);
            assert_eq!(info.columns[0].expr, id);
            assert_eq!(info.columns[1].expr, saved);
            assert!(matches!(
                context.expr(id).unwrap().left.as_ref().unwrap().literal,
                ExprLiteral::Integer(9)
            ));
            assert!(matches!(
                context.expr(saved).unwrap().left.as_ref().unwrap().literal,
                ExprLiteral::Integer(7)
            ));
        });
    }

    #[test]
    fn temp_cache_reuses_single_registers_and_the_largest_contiguous_range() {
        let mut parse = Parse::default();
        let first = get_temp_reg(&mut parse).unwrap();
        let second = get_temp_range(&mut parse, 1).unwrap();
        let short = get_temp_range(&mut parse, 2).unwrap();
        let long = get_temp_range(&mut parse, 4).unwrap();
        release_temp_reg(&mut parse, first);
        release_temp_range(&mut parse, second, 1);
        release_temp_range(&mut parse, long, 4);
        release_temp_range(&mut parse, short, 2);
        assert_eq!(get_temp_reg(&mut parse), Ok(second));
        assert_eq!(get_temp_reg(&mut parse), Ok(first));
        assert_eq!(get_temp_range(&mut parse, 2), Ok(long));
        assert_eq!(get_temp_range(&mut parse, 0), Ok(Register(long.0 + 2)));
        assert_eq!(get_temp_range(&mut parse, 2), Ok(Register(long.0 + 2)));
        release_temp_reg(&mut parse, second);
        release_temp_range(&mut parse, long, 4);
        clear_temp_reg_cache(&mut parse);
        touch_register(&mut parse, Register(20));
        assert_eq!(get_temp_reg(&mut parse), Ok(Register(21)));
        assert_eq!(get_temp_range(&mut parse, 2), Ok(Register(22)));
        touch_register(&mut parse, Register(i32::MAX as u32));
        assert_eq!(
            get_temp_range(&mut parse, 2).unwrap_err().code,
            ResultCode::TOOBIG
        );
        assert_eq!(parse.registers, i32::MAX as u32);
    }
}
