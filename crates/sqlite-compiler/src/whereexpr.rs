//! Analyze resolved WHERE terms before loop selection.

use std::{
    num::{NonZeroU16, NonZeroU32},
    rc::Rc,
    sync::atomic::{AtomicU64, Ordering},
};

use core::sqliteint::{
    Affinity, Bitmask, ConflictAction, CursorId, DbError, DbResult, Encoding, Expr, ExprArguments,
    ExprDetail, ExprFlags, ExprList, ExprListItem, ExprListRef, ExprLiteral, ExprOp, ExprOrigin,
    Index, IndexedColumn, JoinType, KeyCollation, LikeFunction, OnClauseKind, OnOrUsing,
    Optimization, Register, ResultCode, Select, SelectFlags, SortFlags, SourceArguments,
    SourceBinding, SrcItem, SrcList, Table, TableId, BMS, SQLITE_FUNC_CASE, SQLITE_FUNC_LIKE,
    XN_EXPR,
};
use core::utf::utf8_read;
use core::util::{atof, get_int32, log_est};
use core::vdbemem::{Mem, ValueEnvironment, ValueRef, ValueSettings};
use syntax::parse::{
    TK_AGG_COLUMN, TK_AGG_FUNCTION, TK_AND, TK_BETWEEN, TK_BLOB, TK_CAST, TK_COLUMN, TK_EQ,
    TK_EXISTS, TK_FLOAT, TK_FUNCTION, TK_GE, TK_GT, TK_ID, TK_IF_NULL_ROW, TK_IN, TK_INTEGER,
    TK_IS, TK_ISNOT, TK_ISNULL, TK_LE, TK_LIMIT, TK_LT, TK_MATCH, TK_NE, TK_NOTNULL, TK_NULL,
    TK_OR, TK_REGISTER, TK_SELECT, TK_SELECT_COLUMN, TK_STRING, TK_TRUEFALSE, TK_UMINUS, TK_UPLUS,
    TK_VARIABLE, TK_VECTOR,
};
use vm::{Instruction, Opcode, Operand};

use crate::expr::emit::ExprEmitServices;
use crate::expr::matching_aggregates::{
    expr_compare, expr_compare_skip, get_temp_reg, release_temp_reg, ExprComparison,
};
use crate::select::output::set_join_expr;
use crate::spine::{select_row, CompileContext};
use crate::whereint::{
    WhereAndInfo, WhereClause, WhereLoop, WhereLoopDetail, WhereMaskSet, WhereOrInfo,
    WherePredicateId, WhereTerm, WhereTermDetail, WhereTermId, TERM_ANDINFO, TERM_CODED,
    TERM_COPIED, TERM_DYNAMIC, TERM_IS, TERM_LIKE, TERM_LIKEOPT, TERM_OK, TERM_ORINFO, TERM_SLICE,
    TERM_VARSELECT, TERM_VIRTUAL, TERM_VNULL, WHERE_INDEXED, WHERE_IPK, WO_ALL, WO_AND, WO_AUX,
    WO_EQ, WO_EQUIV, WO_GE, WO_GT, WO_IN, WO_IS, WO_ISNULL, WO_LE, WO_LT, WO_OR, WO_ROWVAL,
    WO_SINGLE,
};

const INDEX_CONSTRAINT_MATCH: u8 = 64;
const INDEX_CONSTRAINT_LIKE: u8 = 65;
const INDEX_CONSTRAINT_GLOB: u8 = 66;
const INDEX_CONSTRAINT_REGEXP: u8 = 67;
const INDEX_CONSTRAINT_NE: u8 = 68;
const INDEX_CONSTRAINT_ISNOT: u8 = 69;
const INDEX_CONSTRAINT_ISNOTNULL: u8 = 70;
const INDEX_CONSTRAINT_LIMIT: u8 = 73;
const INDEX_CONSTRAINT_OFFSET: u8 = 74;
const INDEX_CONSTRAINT_FUNCTION: i32 = 150;
const JOIN_FLAGS: ExprFlags = ExprFlags::OUTER_ON.union(ExprFlags::INNER_ON);
const EXPR_DEPTH_LIMIT: usize = 3;

static NEXT_PREDICATE_ID: AtomicU64 = AtomicU64::new(0);

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn sql_error(message: impl Into<std::borrow::Cow<'static, str>>) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn opcode(expr: &Expr) -> u8 {
    match expr.op {
        ExprOp::Token(op) => op,
        ExprOp::Column => TK_COLUMN,
        ExprOp::Register => TK_REGISTER,
        ExprOp::Raise(_) => syntax::parse::TK_RAISE,
    }
}

fn token(expr: &Expr) -> DbResult<&[u8]> {
    match &expr.literal {
        ExprLiteral::Token(bytes) => Ok(bytes),
        _ => Err(internal("missing WHERE expression token")),
    }
}

fn list(expr: &Expr) -> &[ExprListItem] {
    match &expr.arguments {
        ExprArguments::List(list) => &list.0,
        _ => &[],
    }
}

fn select(expr: &Expr) -> DbResult<&Select> {
    match &expr.arguments {
        ExprArguments::Select(query) => Ok(query),
        _ => Err(internal("missing WHERE subquery")),
    }
}

fn left(expr: &Expr) -> DbResult<&Expr> {
    expr.left
        .as_deref()
        .ok_or_else(|| internal("missing WHERE left operand"))
}

fn right(expr: &Expr) -> DbResult<&Expr> {
    expr.right
        .as_deref()
        .ok_or_else(|| internal("missing WHERE right operand"))
}

fn cursor(expr: &Expr) -> Option<CursorId> {
    u32::try_from(expr.table_or_register).ok().map(CursorId)
}

fn table_id(expr: &Expr) -> Option<TableId> {
    match expr.detail {
        ExprDetail::Table(id) => id,
        _ => None,
    }
}

fn skip_collate(mut expr: &Expr) -> DbResult<&Expr> {
    while expr.flags.contains(ExprFlags::SKIP) {
        expr = left(expr)?;
    }
    Ok(expr)
}

fn skip_collate_and_likely(mut expr: &Expr) -> DbResult<&Expr> {
    loop {
        if expr.flags.contains(ExprFlags::UNLIKELY) {
            expr = &list(expr)
                .first()
                .ok_or_else(|| internal("missing likelihood argument"))?
                .expr;
        } else if expr.flags.contains(ExprFlags::SKIP) && opcode(expr) == syntax::parse::TK_COLLATE
        {
            expr = left(expr)?;
        } else {
            return Ok(expr);
        }
    }
}

fn bytes_copy(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn simplified_and_or(expr: &Expr) -> DbResult<Option<&Expr>> {
    let and = match opcode(expr) {
        TK_AND => true,
        TK_OR => false,
        _ => return Ok(None),
    };
    let (lhs, rhs) = (left(expr)?, right(expr)?);
    let lhs = simplified_and_or(lhs)?.unwrap_or(lhs);
    let rhs = simplified_and_or(rhs)?.unwrap_or(rhs);
    if lhs.always_true() || rhs.always_false() {
        Ok(Some(if and { rhs } else { lhs }))
    } else if rhs.always_true() || lhs.always_false() {
        Ok(Some(if and { lhs } else { rhs }))
    } else {
        Ok(None)
    }
}

fn allowed_op(op: u8) -> bool {
    matches!(op, TK_EQ..=TK_GE | TK_IN | TK_ISNULL | TK_IS)
}

fn operator_mask(op: u8) -> u16 {
    match op {
        TK_EQ..=TK_GE => WO_EQ << (op - TK_EQ),
        TK_IN => WO_IN,
        TK_ISNULL => WO_ISNULL,
        TK_IS => WO_IS,
        _ => unreachable!("invalid index constraint operator"),
    }
}

fn binary(op: u8, origin: ExprOrigin, lhs: Option<Expr>, rhs: Option<Expr>) -> Expr {
    let mut expr = Expr::new(ExprOp::Token(op), origin);
    for operand in [&lhs, &rhs].into_iter().flatten() {
        expr.flags
            .insert(ExprFlags(operand.flags.0 & ExprFlags::PROPAGATE.0));
        expr.height = expr.height.max(operand.height.saturating_add(1));
    }
    expr.left = lhs.map(Box::new);
    expr.right = rhs.map(Box::new);
    expr
}

fn transfer_join_markings(derived: &mut Expr, base: &Expr) {
    if base.flags.intersects(JOIN_FLAGS) {
        derived.flags.insert(ExprFlags(base.flags.0 & JOIN_FLAGS.0));
        derived.origin = base.origin;
    }
}

pub fn where_clause_init() -> WhereClause {
    WhereClause::default()
}

fn where_clause_insert(
    clause: &mut WhereClause,
    expr: Rc<Expr>,
    flags: u16,
    truth_prob: i16,
) -> DbResult<WhereTermId> {
    clause.terms.try_reserve(1)?;
    let id = clause.terms.len();
    clause.terms.push(WhereTerm {
        expr,
        predicate_id: None,
        truth_prob,
        flags,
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
        prereq_all: 0,
    });
    if flags & TERM_VIRTUAL == 0 {
        clause.base_terms = clause.terms.len();
    }
    Ok(id)
}

fn mark_term_as_child(
    clause: &mut WhereClause,
    child: WhereTermId,
    parent: WhereTermId,
) -> DbResult<()> {
    let parent_term = &mut clause.terms[parent];
    parent_term.children = parent_term
        .children
        .checked_add(1)
        .ok_or_else(|| internal("WHERE term has too many children"))?;
    let truth_prob = parent_term.truth_prob;
    clause.terms[child].parent = Some(parent);
    clause.terms[child].truth_prob = truth_prob;
    Ok(())
}

pub fn where_split(
    clause: &mut WhereClause,
    expr: Option<&Expr>,
    op: u8,
    duplicate: &mut impl FnMut(&Expr) -> DbResult<Expr>,
) -> DbResult<()> {
    split_terms(clause, expr, op, duplicate, &mut |_, _| Ok(()))
}

/// Bridges the query walk and analyzed terms without confusing copies for
/// the same occurrence. The input tree remains borrowed for the walk.
pub struct WherePredicateOccurrences<'expr>(Vec<(&'expr Expr, WherePredicateId)>);

impl WherePredicateOccurrences<'_> {
    pub fn id_of(&self, expr: &Expr) -> Option<WherePredicateId> {
        self.0
            .iter()
            .find_map(|&(original, id)| std::ptr::eq(original, expr).then_some(id))
    }
}

pub fn where_split_with_occurrences<'expr>(
    clause: &mut WhereClause,
    expr: Option<&'expr Expr>,
    op: u8,
    duplicate: &mut impl FnMut(&Expr) -> DbResult<Expr>,
) -> DbResult<WherePredicateOccurrences<'expr>> {
    let mut occurrences = Vec::new();
    split_terms(clause, expr, op, duplicate, &mut |expr, id| {
        occurrences.try_reserve(1)?;
        occurrences.push((expr, id));
        Ok(())
    })?;
    Ok(WherePredicateOccurrences(occurrences))
}

fn split_terms<'expr>(
    clause: &mut WhereClause,
    expr: Option<&'expr Expr>,
    op: u8,
    duplicate: &mut impl FnMut(&Expr) -> DbResult<Expr>,
    record: &mut impl FnMut(&'expr Expr, WherePredicateId) -> DbResult<()>,
) -> DbResult<()> {
    clause.op = op;
    if let Some(original) = expr {
        let expr = skip_collate_and_likely(original)?;
        if opcode(expr) == op {
            split_terms(clause, Some(left(expr)?), op, duplicate, record)?;
            split_terms(clause, Some(right(expr)?), op, duplicate, record)?;
        } else {
            let truth_prob = if original.flags.contains(ExprFlags::UNLIKELY) {
                log_est(u64::from(original.table_or_register as u32)) - 270
            } else {
                1
            };
            let id = NEXT_PREDICATE_ID
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
                .map(WherePredicateId)
                .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many WHERE predicates"))?;
            let index = where_clause_insert(clause, Rc::new(duplicate(expr)?), 0, truth_prob)?;
            clause.terms[index].predicate_id = Some(id);
            record(original, id)?;
        }
    }
    Ok(())
}

fn expr_select_usage(
    context: &mut CompileContext<'_, '_, '_>,
    masks: &mut WhereMaskSet,
    mut query: &Select,
) -> DbResult<Bitmask> {
    let mut usage = 0;
    loop {
        for list in [&query.result, &query.group_by, &query.order_by] {
            usage |= where_expr_list_usage(context, masks, Some(list))?;
        }
        usage |= where_expr_usage(context, masks, query.predicate.as_ref())?;
        usage |= where_expr_usage(context, masks, query.having.as_ref())?;
        for source in &query.source.0 {
            if let SourceBinding::Subquery(subquery) = &source.binding {
                usage |= expr_select_usage(context, masks, &subquery.select)?;
            }
            if let OnOrUsing::On(expr) = &source.on_or_using {
                usage |= where_expr_usage_nn(context, masks, expr)?;
            }
            if let SourceArguments::TableFunction(args) = &source.arguments {
                usage |= where_expr_list_usage(context, masks, Some(args))?;
            }
        }
        match query.prior.as_deref() {
            Some(prior) => query = prior,
            None => return Ok(usage),
        }
    }
}

/// Measure dependencies using the same draft that owns any projected SELECT rows.
pub fn where_expr_usage(
    context: &mut CompileContext<'_, '_, '_>,
    masks: &mut WhereMaskSet,
    expr: Option<&Expr>,
) -> DbResult<Bitmask> {
    expr.map_or(Ok(0), |expr| where_expr_usage_nn(context, masks, expr))
}

pub fn where_expr_usage_nn(
    context: &mut CompileContext<'_, '_, '_>,
    masks: &mut WhereMaskSet,
    expr: &Expr,
) -> DbResult<Bitmask> {
    let op = opcode(expr);
    if op == TK_COLUMN && !expr.flags.contains(ExprFlags::FIXED_COL) {
        Ok(cursor(expr).map_or(0, |id| masks.bit_for(id)))
    } else if op == TK_SELECT_COLUMN {
        // The projection's left child holds affinity information only. Code
        // generation evaluates the whole SELECT, including its correlated WHERE.
        let ExprDetail::RegisterCount(expected) = expr.detail else {
            return Err(internal("missing split SELECT assignment width"));
        };
        let slot = usize::try_from(expr.table_or_register)
            .map_err(|_| internal("invalid split SELECT materialization slot"))?;
        let (subquery, _) = context
            .select_materializations()
            .get(slot)
            .ok_or_else(|| internal("unknown split SELECT materialization slot"))?;
        let actual = select(subquery)?.result.0.len();
        if usize::try_from(expected) != Ok(actual) {
            return Err(select_row::width_error(expected, actual));
        }
        if !usize::try_from(expr.column_or_variable).is_ok_and(|field| field < actual) {
            return Err(internal("SELECT result column out of range"));
        }
        let subquery = Rc::clone(subquery);
        where_expr_usage_nn(context, masks, &subquery)
    } else if expr
        .flags
        .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
    {
        Ok(0)
    } else {
        where_expr_usage_full(context, masks, expr)
    }
}

fn where_expr_usage_full(
    context: &mut CompileContext<'_, '_, '_>,
    masks: &mut WhereMaskSet,
    expr: &Expr,
) -> DbResult<Bitmask> {
    let mut usage = if opcode(expr) == TK_IF_NULL_ROW {
        cursor(expr).map_or(0, |id| masks.bit_for(id))
    } else {
        0
    };
    usage |= where_expr_usage(context, masks, expr.left.as_deref())?;
    if let Some(right) = expr.right.as_deref() {
        usage |= where_expr_usage_nn(context, masks, right)?;
    } else {
        usage |= match &expr.arguments {
            ExprArguments::Select(query) => {
                masks.var_select |= expr.flags.contains(ExprFlags::VAR_SELECT);
                expr_select_usage(context, masks, query)?
            }
            ExprArguments::List(list) => where_expr_list_usage(context, masks, Some(list))?,
            ExprArguments::None => 0,
        };
    }
    if matches!(opcode(expr), TK_FUNCTION | TK_AGG_FUNCTION) {
        if let ExprDetail::Window(window) = &expr.detail {
            usage |= where_expr_list_usage(context, masks, Some(&window.partition))?;
            usage |= where_expr_list_usage(context, masks, Some(&window.order_by))?;
            usage |= where_expr_usage(context, masks, window.filter.as_deref())?;
        }
    }
    Ok(usage)
}

pub fn where_expr_list_usage(
    context: &mut CompileContext<'_, '_, '_>,
    masks: &mut WhereMaskSet,
    list: Option<&ExprList>,
) -> DbResult<Bitmask> {
    list.into_iter()
        .flat_map(|list| &list.0)
        .try_fold(0, |usage, item| {
            Ok(usage | where_expr_usage_nn(context, masks, &item.expr)?)
        })
}

pub fn expr_is_like_operator(expr: &Expr) -> DbResult<u8> {
    let name = token(expr)?;
    Ok([
        (&b"match"[..], INDEX_CONSTRAINT_MATCH),
        (b"glob", INDEX_CONSTRAINT_GLOB),
        (b"like", INDEX_CONSTRAINT_LIKE),
        (b"regexp", INDEX_CONSTRAINT_REGEXP),
    ]
    .into_iter()
    .find(|(operator, _)| name.eq_ignore_ascii_case(operator))
    .map_or(0, |(_, op)| op))
}

pub(crate) fn where_loop_bloomable(plan: &WhereLoop, index: Option<&Index>) -> bool {
    if plan.plan.flags & WHERE_IPK != 0 {
        return true;
    }
    let WhereLoopDetail::Btree(btree) = &plan.plan.detail else {
        return false;
    };
    if plan.plan.flags & WHERE_INDEXED == 0 {
        return false;
    }
    index
        .and_then(|index| index.collations.get(..usize::from(btree.equalities)))
        .is_some_and(|prefix| {
            prefix.iter().all(|collation| match collation {
                KeyCollation::IntrinsicBinary => true,
                KeyCollation::Named(name) => name.eq_ignore_ascii_case(b"BINARY"),
            })
        })
}

/// Catalog and AST services are the same ones used by the expression emitter.
pub struct WhereExprAnalyzer<'a, 'scope, 'sql, 'draft> {
    pub(crate) context: &'a mut CompileContext<'scope, 'sql, 'draft>,
    pub(crate) services: &'a mut dyn ExprEmitServices,
}

type Auxiliary<'a> = (u8, &'a Expr, Option<&'a Expr>);

impl WhereExprAnalyzer<'_, '_, '_, '_> {
    fn is_auxiliary_vtab_operator<'a>(
        &mut self,
        expr: &'a Expr,
    ) -> DbResult<[Option<Auxiliary<'a>>; 2]> {
        let opcode = opcode(expr);
        if opcode == TK_FUNCTION {
            let [first, second] = list(expr) else {
                return Ok([None, None]);
            };
            if self.is_vtab(&second.expr)? {
                let op = expr_is_like_operator(expr)?;
                if op != 0 {
                    return Ok([Some((op, &second.expr, Some(&first.expr))), None]);
                }
            }
            if self.is_vtab(&first.expr)? {
                let op = self
                    .context
                    .vtab_function_constraint(token(expr)?, 2, &first.expr)?;
                if op >= INDEX_CONSTRAINT_FUNCTION {
                    return Ok([Some((op as u8, &first.expr, Some(&second.expr))), None]);
                }
            }
            return Ok([None, None]);
        }
        let op = match opcode {
            TK_NE => INDEX_CONSTRAINT_NE,
            TK_ISNOT => INDEX_CONSTRAINT_ISNOT,
            TK_NOTNULL => INDEX_CONSTRAINT_ISNOTNULL,
            _ => return Ok([None, None]),
        };
        let lhs = left(expr)?;
        let rhs = expr.right.as_deref();
        let lhs_term = self.is_vtab(lhs)?.then_some((op, lhs, rhs));
        if let Some(rhs) = rhs {
            if self.is_vtab(rhs)? {
                return Ok([Some((op, rhs, Some(lhs))), lhs_term]);
            }
        }
        Ok([lhs_term, None])
    }

    fn add_auxiliary_vtab_terms(
        &mut self,
        masks: &mut WhereMaskSet,
        clause: &mut WhereClause,
        id: WhereTermId,
        expr: &Expr,
        prereq_all: Bitmask,
        extra_right: Bitmask,
    ) -> DbResult<()> {
        for (op, lhs, rhs) in self.is_auxiliary_vtab_operator(expr)?.into_iter().flatten() {
            let prereq_rhs = where_expr_usage(self.context, masks, rhs)?;
            if prereq_rhs & where_expr_usage_nn(self.context, masks, lhs)? != 0 {
                continue;
            }
            let rhs = rhs
                .map(|rhs| self.services.duplicate_expr(rhs))
                .transpose()?;
            let mut derived = binary(TK_MATCH, expr.origin, None, rhs);
            if expr.flags.contains(ExprFlags::OUTER_ON) {
                derived.flags.insert(ExprFlags::OUTER_ON);
            }
            let child = self.insert_derived(clause, derived, TERM_VIRTUAL | TERM_DYNAMIC)?;
            let term = &mut clause.terms[child];
            term.operator = WO_AUX;
            term.match_op = op;
            term.prereq_right = prereq_rhs | extra_right;
            term.prereq_all = prereq_all;
            term.left_cursor = cursor(lhs);
            term.detail = WhereTermDetail::Column {
                column: lhs.column_or_variable,
                field: 0,
            };
            mark_term_as_child(clause, child, id)?;
            clause.terms[id].flags |= TERM_COPIED;
        }
        Ok(())
    }

    fn limit_constant(&mut self, mut expr: &Expr) -> DbResult<Option<u32>> {
        let mut negative = false;
        let mut wrapped = false;
        loop {
            match opcode(expr) {
                TK_UPLUS | TK_UMINUS => {
                    negative ^= opcode(expr) == TK_UMINUS;
                    wrapped = true;
                    expr = left(expr)?;
                }
                TK_INTEGER => {
                    let val = match &expr.literal {
                        ExprLiteral::Integer(n) => i32::try_from(*n).ok(),
                        ExprLiteral::Token(bytes) => get_int32(bytes),
                        ExprLiteral::None => return Err(internal("missing LIMIT integer")),
                    };
                    return Ok(val.and_then(|value| {
                        let value = if negative {
                            value.checked_neg()?
                        } else {
                            value
                        };
                        u32::try_from(value).ok()
                    }));
                }
                TK_VARIABLE if !wrapped => {
                    let Some(value) = self.context.planning_binding(parameter(expr)?, false)?
                    else {
                        return Ok(None);
                    };
                    return Ok(match value.value_ref()? {
                        ValueRef::Integer(value) if (0..=i64::from(i32::MAX)).contains(&value) => {
                            Some(value as u32)
                        }
                        _ => None,
                    });
                }
                _ => return Ok(None),
            }
        }
    }

    fn where_add_limit_expr(
        &mut self,
        clause: &mut WhereClause,
        reg: Register,
        expr: &Expr,
        cursor: CursorId,
        match_op: u8,
    ) -> DbResult<()> {
        let rhs = if let Some(value) = self.limit_constant(expr)? {
            let mut rhs = Expr::new(ExprOp::Token(TK_INTEGER), expr.origin);
            rhs.flags.insert(ExprFlags::INT_VALUE);
            rhs.literal = ExprLiteral::Integer(value);
            rhs
        } else {
            let mut rhs = Expr::new(ExprOp::Register, expr.origin);
            rhs.table_or_register = Operand::Register(reg).as_i32()?;
            rhs
        };
        let derived = binary(TK_MATCH, expr.origin, None, Some(rhs));
        let id = self.insert_derived(clause, derived, TERM_VIRTUAL | TERM_DYNAMIC)?;
        let term = &mut clause.terms[id];
        term.left_cursor = Some(cursor);
        term.operator = WO_AUX;
        term.match_op = match_op;
        Ok(())
    }

    pub fn where_add_limit(&mut self, clause: &mut WhereClause, query: &Select) -> DbResult<()> {
        let Some(limit) = &query.limit else {
            return Ok(());
        };
        if !query.group_by.0.is_empty()
            || query
                .flags
                .intersects(SelectFlags::DISTINCT.union(SelectFlags::AGGREGATE))
        {
            return Ok(());
        }
        let [source] = query.source.0.as_slice() else {
            return Ok(());
        };
        let table = source
            .table
            .ok_or_else(|| internal("missing LIMIT source table"))?;
        if !self.table(table)?.is_virtual() {
            return Ok(());
        }
        let cur = source
            .cursor
            .ok_or_else(|| internal("missing LIMIT source cursor"))?;
        let applicable = |term: &WhereTerm| term.left_cursor == Some(cur) && term.prereq_right == 0;
        for term in &clause.terms {
            if term.flags & TERM_CODED != 0 || term.children != 0 || applicable(term) {
                continue;
            }
            if !term.parent.is_some_and(|id| {
                let parent = &clause.terms[id];
                parent.children == 1 && applicable(parent)
            }) {
                return Ok(());
            }
        }
        if query.order_by.0.iter().any(|item| {
            opcode(&item.expr) != TK_COLUMN
                || cursor(&item.expr) != Some(cur)
                || item.sort_flags.contains(SortFlags::BIG_NULL)
        }) {
            return Ok(());
        }
        if opcode(limit) != TK_LIMIT {
            return Err(internal("invalid LIMIT expression"));
        }
        if let Some(offset) = query.offset_register {
            if query.flags.contains(SelectFlags::COMPOUND) {
                return Ok(());
            }
            self.where_add_limit_expr(clause, offset, right(limit)?, cur, INDEX_CONSTRAINT_OFFSET)?;
        }
        let register = query
            .limit_register
            .ok_or_else(|| internal("missing LIMIT register"))?;
        self.where_add_limit_expr(clause, register, left(limit)?, cur, INDEX_CONSTRAINT_LIMIT)
    }

    pub fn where_tab_func_args(
        &mut self,
        source: &mut SrcItem,
        clause: &mut WhereClause,
    ) -> DbResult<()> {
        let SourceArguments::TableFunction(args) = &source.arguments else {
            return Ok(());
        };
        let id = source
            .table
            .ok_or_else(|| internal("missing table-valued function table"))?;
        let cur = source
            .cursor
            .ok_or_else(|| internal("missing table-valued function cursor"))?;
        let table = self.table(id)?;
        if !table.is_virtual() {
            let name = source.name.as_deref().unwrap_or(&table.name);
            return Err(named_error(b"'", name, b"' is not a function")?);
        }
        let mut columns = Vec::new();
        columns.try_reserve_exact(args.0.len())?;
        let mut hidden = table
            .columns
            .iter()
            .enumerate()
            .filter(|(_, c)| c.is_hidden());
        for i in 0..args.0.len() {
            let Some((column, _)) = hidden.next() else {
                let suffix = format!("() - max {i}");
                return Err(named_error(
                    b"too many arguments on ",
                    &table.name,
                    suffix.as_bytes(),
                )?);
            };
            columns.push(
                i16::try_from(column)
                    .map_err(|_| internal("table-valued function column out of range"))?,
            );
        }
        let join = if source
            .join
            .intersects(JoinType::LEFT.union(JoinType::RIGHT))
        {
            OnClauseKind::Outer
        } else {
            OnClauseKind::Inner
        };
        for (&column, arg) in columns.iter().zip(&args.0) {
            let mut lhs = Expr::new(ExprOp::Column, arg.expr.origin);
            lhs.table_or_register = Operand::Cursor(cur).as_i32()?;
            lhs.column_or_variable = column;
            lhs.detail = ExprDetail::Table(Some(id));
            source.col_used |= 1 << (column as u32).min(BMS - 1);
            let rhs = binary(
                TK_UPLUS,
                arg.expr.origin,
                Some(self.services.duplicate_expr(&arg.expr)?),
                None,
            );
            let mut constraint = binary(TK_EQ, arg.expr.origin, Some(lhs), Some(rhs));
            set_join_expr(&mut constraint, cur, join);
            self.insert_derived(clause, constraint, TERM_DYNAMIC)?;
        }
        Ok(())
    }
}

fn named_error(prefix: &[u8], name: &[u8], suffix: &[u8]) -> DbResult<DbError> {
    let mut msg = Vec::new();
    msg.try_reserve_exact(
        prefix
            .len()
            .saturating_add(name.len())
            .saturating_add(suffix.len()),
    )?;
    for part in [prefix, name, suffix] {
        msg.extend_from_slice(part);
    }
    Ok(DbError::from_bytes(ResultCode::ERROR, msg))
}

impl WhereExprAnalyzer<'_, '_, '_, '_> {
    fn table(&mut self, id: TableId) -> DbResult<&Table> {
        if CompileContext::is_transient_table_id(id) {
            return self.context.transient_table(id);
        }
        let db = self.services.database_for_table(self.context, id)?;
        self.context.catalog_table(db, id)
    }

    fn is_vtab(&mut self, expr: &Expr) -> DbResult<bool> {
        if let Some(id) = table_id(expr).filter(|_| opcode(expr) == TK_COLUMN) {
            Ok(self.table(id)?.is_virtual())
        } else {
            Ok(false)
        }
    }

    fn affinity(&mut self, expr: &Expr) -> DbResult<Affinity> {
        let op = if opcode(expr) == TK_REGISTER {
            expr.op2
        } else {
            opcode(expr)
        };
        match op {
            TK_COLUMN | TK_AGG_COLUMN if table_id(expr).is_some() => {
                if expr.column_or_variable < 0 {
                    Ok(Affinity::Integer)
                } else {
                    Ok(self
                        .table(table_id(expr).unwrap())?
                        .columns
                        .get(expr.column_or_variable as usize)
                        .ok_or_else(|| internal("WHERE column is out of range"))?
                        .affinity)
                }
            }
            TK_CAST => Ok(ValueSettings::default().cast_affinity(token(expr)?)),
            TK_SELECT_COLUMN => self.affinity(left(expr)?),
            TK_SELECT => {
                let first = select(expr)?
                    .result
                    .0
                    .first()
                    .ok_or_else(|| internal("empty SELECT result"))?;
                self.affinity(&first.expr)
            }
            TK_VECTOR | TK_FUNCTION if op == TK_VECTOR || expr.affinity == Affinity::Defer => {
                let first = list(expr)
                    .first()
                    .ok_or_else(|| internal("missing expression list"))?;
                let affinity = self.affinity(&first.expr)?;
                Ok(if op == TK_FUNCTION && affinity == Affinity::Real {
                    Affinity::Numeric
                } else {
                    affinity
                })
            }
            _ if expr
                .flags
                .intersects(ExprFlags::SKIP.union(ExprFlags::IF_NULL_ROW)) =>
            {
                self.affinity(left(expr)?)
            }
            _ => Ok(expr.affinity),
        }
    }

    fn can_be_null(&mut self, mut expr: &Expr) -> DbResult<bool> {
        while matches!(opcode(expr), TK_UPLUS | TK_UMINUS) {
            expr = left(expr)?;
        }
        match if opcode(expr) == TK_REGISTER {
            expr.op2
        } else {
            opcode(expr)
        } {
            TK_INTEGER | TK_STRING | TK_FLOAT | TK_BLOB => Ok(false),
            TK_COLUMN if !expr.flags.contains(ExprFlags::CAN_BE_NULL) => {
                let Some(id) = table_id(expr) else {
                    return Ok(true);
                };
                if expr.column_or_variable < 0 {
                    return Ok(false);
                }
                let column = self
                    .table(id)?
                    .columns
                    .get(expr.column_or_variable as usize)
                    .ok_or_else(|| internal("WHERE column is out of range"))?;
                Ok(column.not_null == ConflictAction::None)
            }
            _ => Ok(true),
        }
    }

    fn checked_expr(&self, expr: Expr) -> DbResult<Expr> {
        let limit = self.context.connection().limits[EXPR_DEPTH_LIMIT];
        if limit > 0 && expr.height > limit {
            Err(sql_error(format!(
                "Expression tree is too large (maximum depth {limit})"
            )))
        } else {
            Ok(expr)
        }
    }

    fn insert_derived(
        &mut self,
        clause: &mut WhereClause,
        expr: Expr,
        flags: u16,
    ) -> DbResult<WhereTermId> {
        where_clause_insert(clause, Rc::new(self.checked_expr(expr)?), flags, 1)
    }

    fn expr_commute(&mut self, expr: &mut Expr) -> DbResult<()> {
        let (lhs, rhs) = (left(expr)?, right(expr)?);
        let different = if opcode(lhs) == TK_VECTOR || opcode(rhs) == TK_VECTOR {
            true
        } else {
            self.context.with_collations(|parse, collations| {
                let seq = collations.binary_compare_coll_seq(parse, lhs, rhs)?;
                let (name, encoding) = (bytes_copy(seq.name)?, seq.encoding);
                let seq = collations.binary_compare_coll_seq(parse, rhs, lhs)?;
                Ok(!name.eq_ignore_ascii_case(seq.name) || encoding != seq.encoding)
            })?
        };
        if different {
            expr.flags = ExprFlags(expr.flags.0 ^ ExprFlags::COMMUTED.0);
        }

        std::mem::swap(&mut expr.left, &mut expr.right);
        if let Some(op) = match opcode(expr) {
            TK_GT => Some(TK_LT),
            TK_GE => Some(TK_LE),
            TK_LT => Some(TK_GT),
            TK_LE => Some(TK_GE),
            _ => None,
        } {
            expr.op = ExprOp::Token(op);
        }
        Ok(())
    }

    fn comparison_collation(&mut self, expr: &Expr) -> DbResult<Option<(Vec<u8>, Encoding)>> {
        let (mut lhs, mut rhs) = (left(expr)?, right(expr)?);
        if expr.flags.contains(ExprFlags::COMMUTED) {
            std::mem::swap(&mut lhs, &mut rhs);
        }
        self.context.with_collations(|parse, collations| {
            if rhs.flags.contains(ExprFlags::COLLATE) && !lhs.flags.contains(ExprFlags::COLLATE) {
                std::mem::swap(&mut lhs, &mut rhs);
            }
            if let Some(seq) = collations.expr_coll_seq(parse, lhs)? {
                return Ok(Some((bytes_copy(seq.name)?, seq.encoding)));
            }
            if lhs.flags.contains(ExprFlags::COLLATE) {
                return Ok(None);
            }
            collations
                .expr_coll_seq(parse, rhs)?
                .map(|seq| Ok((bytes_copy(seq.name)?, seq.encoding)))
                .transpose()
        })
    }

    fn term_is_equivalence(&mut self, expr: &Expr, sources: &SrcList) -> DbResult<bool> {
        let op = opcode(expr);
        if !Optimization::Transitive.enabled(self.context.connection().disabled_optimizations)
            || !matches!(op, TK_EQ | TK_IS)
            || expr
                .flags
                .intersects(ExprFlags::OUTER_ON.union(ExprFlags::COLLATE))
            || (op == TK_IS
                && sources.0.len() >= 2
                && sources.0[0].join.contains(JoinType::LEFT_OF_RIGHT_JOIN))
        {
            return Ok(false);
        }
        let (lhs, rhs) = (left(expr)?, right(expr)?);
        let (a, b) = (self.affinity(lhs)?, self.affinity(rhs)?);
        if a != b && !(a.is_numeric() && b.is_numeric()) {
            return Ok(false);
        }
        self.context
            .with_collations(|parse, collations| collations.expr_coll_seq_match(parse, lhs, rhs))
    }

    fn expr_might_be_indexed(
        &mut self,
        sources: &SrcList,
        mut expr: &Expr,
        op: u8,
    ) -> DbResult<Option<(CursorId, i16)>> {
        if opcode(expr) == TK_VECTOR && matches!(op, TK_GT..=TK_GE) {
            expr = &list(expr)
                .first()
                .ok_or_else(|| internal("empty WHERE row value"))?
                .expr;
        }
        if opcode(expr) == TK_COLUMN {
            return Ok(cursor(expr).map(|cursor| (cursor, expr.column_or_variable)));
        }
        self.expr_might_be_indexed2(sources, expr)
    }

    fn expr_might_be_indexed2(
        &mut self,
        sources: &SrcList,
        expr: &Expr,
    ) -> DbResult<Option<(CursorId, i16)>> {
        for source in &sources.0 {
            let (Some(id), Some(cursor)) = (source.table, source.cursor) else {
                continue;
            };
            if CompileContext::is_transient_table_id(id) {
                continue;
            }
            let db = self.services.database_for_table(self.context, id)?;
            let indexes = &self.context.catalog_table(db, id)?.indexes;
            let mut owned = Vec::new();
            owned.try_reserve_exact(indexes.len())?;
            owned.extend_from_slice(indexes);
            for id in owned {
                let index = self.context.catalog_index(db, id)?;
                for (i, column) in index
                    .columns
                    .iter()
                    .take(usize::from(index.key_columns))
                    .enumerate()
                {
                    if *column != IndexedColumn::Expression {
                        continue;
                    }
                    let key = &index
                        .expressions
                        .0
                        .get(i)
                        .ok_or_else(|| internal("missing expression index key"))?
                        .expr;
                    if expr_compare_skip(Some(expr), Some(key), Some(cursor))?
                        == ExprComparison::Equal
                        && !is_constant_index_key(key)
                    {
                        return Ok(Some((cursor, XN_EXPR)));
                    }
                }
            }
        }
        Ok(None)
    }
}

fn is_constant_index_key(expr: &Expr) -> bool {
    match opcode(expr) {
        TK_COLUMN | TK_AGG_COLUMN | TK_AGG_FUNCTION
            if !expr.flags.contains(ExprFlags::FIXED_COL) =>
        {
            return false
        }
        TK_ID => {
            return token(expr).is_ok_and(|name| {
                name.eq_ignore_ascii_case(b"true") || name.eq_ignore_ascii_case(b"false")
            })
        }
        TK_IF_NULL_ROW
        | TK_SELECT
        | TK_EXISTS
        | TK_REGISTER
        | syntax::parse::TK_DOT
        | syntax::parse::TK_RAISE => return false,
        TK_FUNCTION
            if !expr.flags.contains(ExprFlags::CONST_FUNC)
                || expr.flags.contains(ExprFlags::WIN_FUNC) =>
        {
            return false
        }
        _ => {}
    }
    if expr
        .flags
        .intersects(ExprFlags::LEAF.union(ExprFlags::TOKEN_ONLY))
    {
        return true;
    }
    expr.left.as_deref().is_none_or(is_constant_index_key)
        && if let Some(right) = expr.right.as_deref() {
            is_constant_index_key(right)
        } else {
            match &expr.arguments {
                ExprArguments::Select(_) => false,
                ExprArguments::List(list) => {
                    list.0.iter().all(|item| is_constant_index_key(&item.expr))
                }
                ExprArguments::None => true,
            }
        }
}

fn vector_size(expr: &Expr) -> DbResult<usize> {
    match opcode(expr) {
        TK_VECTOR => Ok(list(expr).len()),
        TK_SELECT => Ok(select(expr)?.result.0.len()),
        _ => Ok(1),
    }
}

fn in_width_diagnostic(expr: &Expr) -> DbResult<Option<DbError>> {
    let lhs = left(expr)?;
    let width = vector_size(lhs)?;
    if let ExprArguments::Select(query) = &expr.arguments {
        let actual = query.result.0.len();
        if width != actual {
            return Ok(Some(sql_error(format!(
                "sub-select returns {actual} columns - expected {width}"
            ))));
        }
    } else if width != 1 {
        return Ok(Some(match &lhs.arguments {
            ExprArguments::Select(query) => {
                let actual = query.result.0.len();
                sql_error(format!("sub-select returns {actual} columns - expected 1"))
            }
            _ => sql_error("row value misused"),
        }));
    }
    Ok(None)
}

impl WhereExprAnalyzer<'_, '_, '_, '_> {
    pub fn where_expr_analyze(
        &mut self,
        sources: &SrcList,
        masks: &mut WhereMaskSet,
        clause: &mut WhereClause,
    ) -> DbResult<()> {
        self.analyze_terms(sources, masks, clause)?;
        self.context.with_parse(|parse| match &parse.error {
            Some(error) => Err(error.clone()),
            None => Ok(()),
        })
    }

    fn analyze_terms(
        &mut self,
        sources: &SrcList,
        masks: &mut WhereMaskSet,
        clause: &mut WhereClause,
    ) -> DbResult<()> {
        for id in (0..clause.terms.len()).rev() {
            self.expr_analyze(sources, masks, clause, id)?;
        }
        Ok(())
    }

    fn expr_analyze(
        &mut self,
        sources: &SrcList,
        masks: &mut WhereMaskSet,
        clause: &mut WhereClause,
        id: WhereTermId,
    ) -> DbResult<()> {
        let mut expr = Rc::clone(&clause.terms[id].expr);
        let mut simplified = None;
        loop {
            let current = simplified.unwrap_or(expr.as_ref());
            if opcode(current) != TK_OR || current.flags.contains(ExprFlags::COLLATE) {
                break;
            }
            let Some(simpler) = simplified_and_or(current)? else {
                break;
            };
            simplified = Some(skip_collate_and_likely(simpler)?);
        }
        if let Some(simplified) = simplified {
            expr = Rc::new(self.services.duplicate_expr(simplified)?);
            clause.terms[id].expr = Rc::clone(&expr);
        }
        let op = opcode(&expr);
        let field = clause.terms[id].vector_field();

        masks.var_select = false;
        let prereq_left = where_expr_usage(self.context, masks, expr.left.as_deref())?;
        let prereq_right = if op == TK_IN {
            if let Some(error) = in_width_diagnostic(&expr)? {
                // This stops the current term, not the reverse clause walk.
                return crate::auth::record_error(self.context, error);
            }
            match &expr.arguments {
                ExprArguments::Select(query) => expr_select_usage(self.context, masks, query)?,
                ExprArguments::List(list) => {
                    where_expr_list_usage(self.context, masks, Some(list))?
                }
                ExprArguments::None => 0,
            }
        } else {
            where_expr_usage(self.context, masks, expr.right.as_deref())?
        };
        let mut prereq_all = if op != TK_IN
            && (expr.left.is_none()
                || expr.flags.contains(ExprFlags::IF_NULL_ROW)
                || !matches!(expr.arguments, ExprArguments::None))
        {
            where_expr_usage_nn(self.context, masks, &expr)?
        } else {
            prereq_left | prereq_right
        };
        let mut extra_right = 0;
        if expr.flags.intersects(JOIN_FLAGS) {
            let ExprOrigin::Join(cursor) = expr.origin else {
                return Err(internal("missing WHERE join origin"));
            };
            let join = masks.bit_for(cursor);
            if expr.flags.contains(ExprFlags::OUTER_ON) {
                prereq_all |= join;
                extra_right = join.wrapping_sub(1);
            } else if (prereq_all >> 1) >= join {
                let mut copy = self.services.duplicate_expr(&expr)?;
                copy.flags.remove(ExprFlags::INNER_ON);
                expr = Rc::new(copy);
                clause.terms[id].expr = Rc::clone(&expr);
            }
        }
        let term = &mut clause.terms[id];
        term.prereq_all = prereq_all;
        term.prereq_right = prereq_right;
        term.left_cursor = None;
        term.parent = None;
        term.operator = 0;
        if masks.var_select {
            term.flags |= TERM_VARSELECT;
        }
        if allowed_op(op) {
            let mut lhs = skip_collate(left(&expr)?)?;
            let rhs = expr.right.as_deref().map(skip_collate).transpose()?;
            let op_mask = if prereq_left & prereq_right == 0 {
                WO_ALL
            } else {
                WO_EQUIV
            };
            if field > 0 {
                lhs = &list(lhs)
                    .get(usize::from(field - 1))
                    .ok_or_else(|| internal("WHERE IN field out of range"))?
                    .expr;
            }
            if let Some((cursor, column)) = self.expr_might_be_indexed(sources, lhs, op)? {
                term.left_cursor = Some(cursor);
                term.detail = WhereTermDetail::Column { column, field };
                term.operator = operator_mask(op) & op_mask;
            }
            if op == TK_IS {
                term.flags |= TERM_IS;
            }
            let indexed_rhs = match rhs {
                Some(rhs) if !rhs.flags.contains(ExprFlags::FIXED_COL) => {
                    self.expr_might_be_indexed(sources, rhs, op)?
                }
                _ => None,
            };
            if let Some((cursor, column)) = indexed_rhs {
                let mut commuted = self.services.duplicate_expr(&expr)?;
                let mut equivalence = 0;
                let copied = term.left_cursor.is_some();
                if copied && self.term_is_equivalence(&expr, sources)? {
                    equivalence = WO_EQUIV;
                    clause.terms[id].operator |= equivalence;
                }
                self.expr_commute(&mut commuted)?;
                let commuted = Rc::new(commuted);
                let target = if copied {
                    let child = where_clause_insert(
                        clause,
                        Rc::clone(&commuted),
                        TERM_DYNAMIC | TERM_VIRTUAL,
                        1,
                    )?;
                    mark_term_as_child(clause, child, id)?;
                    clause.terms[id].flags |= TERM_COPIED;
                    if op == TK_IS {
                        clause.terms[child].flags |= TERM_IS;
                    }
                    child
                } else {
                    expr = Rc::clone(&commuted);
                    id
                };
                let target = &mut clause.terms[target];
                target.operator = (operator_mask(opcode(&commuted)) | equivalence) & op_mask;
                target.expr = commuted;
                target.left_cursor = Some(cursor);
                target.detail = WhereTermDetail::Column { column, field };
                target.prereq_right = prereq_left | extra_right;
                target.prereq_all = prereq_all;
            } else if op == TK_ISNULL
                && !expr.flags.contains(ExprFlags::OUTER_ON)
                && !self.can_be_null(lhs)?
            {
                let mut folded = self.services.duplicate_expr(&expr)?;
                folded.op = ExprOp::Token(TK_TRUEFALSE);
                folded.literal = ExprLiteral::Token(bytes_copy(b"false")?.into_boxed_slice());
                folded.flags.insert(ExprFlags::IS_FALSE);
                let term = &mut clause.terms[id];
                term.expr = Rc::new(folded);
                term.prereq_all = 0;
                term.operator = 0;
            }
        } else if op == TK_BETWEEN && clause.op == TK_AND {
            let [low, high] = list(&expr) else {
                return Err(internal("invalid BETWEEN bounds"));
            };
            for (operator, bound) in [(TK_GE, low), (TK_LE, high)] {
                let lhs = self.services.duplicate_expr(left(&expr)?)?;
                let rhs = self.services.duplicate_expr(&bound.expr)?;
                let mut derived = binary(operator, expr.origin, Some(lhs), Some(rhs));
                transfer_join_markings(&mut derived, &expr);
                let child = self.insert_derived(clause, derived, TERM_VIRTUAL | TERM_DYNAMIC)?;
                self.expr_analyze(sources, masks, clause, child)?;
                mark_term_as_child(clause, child, id)?;
            }
        } else if op == TK_OR && !expr.flags.contains(ExprFlags::COLLATE) && clause.op == TK_AND {
            self.expr_analyze_or_term(sources, masks, clause, id, &expr)?;
        } else if op == TK_NOTNULL {
            let lhs = left(&expr)?;
            if opcode(lhs) == TK_COLUMN
                && lhs.column_or_variable >= 0
                && !expr.flags.contains(ExprFlags::OUTER_ON)
            {
                let rhs = Expr::new(ExprOp::Token(TK_NULL), expr.origin);
                let derived = binary(
                    TK_GT,
                    expr.origin,
                    Some(self.services.duplicate_expr(lhs)?),
                    Some(rhs),
                );
                let child =
                    self.insert_derived(clause, derived, TERM_VIRTUAL | TERM_DYNAMIC | TERM_VNULL)?;
                let target = &mut clause.terms[child];
                target.left_cursor = cursor(lhs);
                target.detail = WhereTermDetail::Column {
                    column: lhs.column_or_variable,
                    field: 0,
                };
                target.operator = WO_GT;
                target.prereq_all = prereq_all;
                mark_term_as_child(clause, child, id)?;
                clause.terms[id].flags |= TERM_COPIED;
            }
        } else if op == TK_FUNCTION && clause.op == TK_AND {
            if let Some(prefix) = self.is_like_or_glob(&expr)? {
                self.add_like_terms(sources, masks, clause, id, &expr, prefix)?;
            }
        }

        let op = opcode(&expr);
        if matches!(op, TK_EQ | TK_IS)
            && clause.op == TK_AND
            && self.slice_vector_compare(sources, masks, clause, id, &expr)?
        {
            // Both replacements are real conjuncts, not extra index constraints.
        } else if op == TK_IN
            && field == 0
            && clause.op == TK_AND
            && self.slice_vector_in(sources, masks, clause, id, &expr)?
        {
            // Slices share the same IN expression and are linked to its original term.
        } else if clause.op == TK_AND {
            self.add_auxiliary_vtab_terms(masks, clause, id, &expr, prereq_all, extra_right)?;
        }
        clause.terms[id].prereq_right |= extra_right;
        Ok(())
    }

    fn vector_fields(&mut self, expr: &Expr, count: usize) -> DbResult<Vec<Expr>> {
        if opcode(expr) == TK_SELECT {
            let width = u16::try_from(count)
                .ok()
                .and_then(NonZeroU16::new)
                .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many columns in row value"))?;
            return self.context.project_select_row(expr, width);
        }
        let mut fields = Vec::new();
        fields.try_reserve_exact(count)?;
        for item in list(expr) {
            fields.push(self.services.duplicate_expr(&item.expr)?);
        }
        Ok(fields)
    }

    fn slice_vector_compare(
        &mut self,
        sources: &SrcList,
        masks: &mut WhereMaskSet,
        clause: &mut WhereClause,
        id: WhereTermId,
        expr: &Expr,
    ) -> DbResult<bool> {
        let (lhs, rhs) = (left(expr)?, right(expr)?);
        let count = vector_size(lhs)?;
        if count <= 1
            || vector_size(rhs)? != count
            || (matches!(lhs.arguments, ExprArguments::Select(_))
                && matches!(rhs.arguments, ExprArguments::Select(_)))
        {
            return Ok(false);
        }
        let lhs = self.vector_fields(lhs, count)?;
        let rhs = self.vector_fields(rhs, count)?;
        for (lhs, rhs) in lhs.into_iter().zip(rhs) {
            let mut slice = binary(opcode(expr), expr.origin, Some(lhs), Some(rhs));
            transfer_join_markings(&mut slice, expr);
            let child = self.insert_derived(clause, slice, TERM_DYNAMIC | TERM_SLICE)?;
            self.expr_analyze(sources, masks, clause, child)?;
        }
        clause.terms[id].flags |= TERM_CODED | TERM_VIRTUAL;
        clause.terms[id].operator = WO_ROWVAL;
        Ok(true)
    }

    fn slice_vector_in(
        &mut self,
        sources: &SrcList,
        masks: &mut WhereMaskSet,
        clause: &mut WhereClause,
        id: WhereTermId,
        expr: &Rc<Expr>,
    ) -> DbResult<bool> {
        if opcode(left(expr)?) != TK_VECTOR {
            return Ok(false);
        }
        let ExprArguments::Select(query) = &expr.arguments else {
            return Ok(false);
        };
        let count = query.result.0.len();
        if (query.prior.is_some() && !query.flags.contains(SelectFlags::VALUES))
            || !query.window_exprs.is_empty()
            || query.flags.contains(SelectFlags::MIN_MAX_AGG)
            || query.limit.is_some()
            || count > usize::from(u8::MAX)
        {
            return Ok(false);
        }
        for field in 1..=count as u16 {
            let child = where_clause_insert(clause, Rc::clone(expr), TERM_VIRTUAL | TERM_SLICE, 1)?;
            clause.terms[child].detail = WhereTermDetail::Column { column: 0, field };
            self.expr_analyze(sources, masks, clause, child)?;
            mark_term_as_child(clause, child, id)?;
        }
        Ok(true)
    }
}

fn where_nth_subterm(term: &WhereTerm, n: usize) -> Option<&WhereTerm> {
    match &term.detail {
        WhereTermDetail::And(info) => info.clause.terms.get(n),
        _ => (n == 0).then_some(term),
    }
}

fn term_mask(masks: &WhereMaskSet, term: &WhereTerm) -> Bitmask {
    term.left_cursor.map_or(0, |id| masks.bit_for(id))
}

impl WhereExprAnalyzer<'_, '_, '_, '_> {
    fn where_combine_disjuncts(
        &mut self,
        sources: &SrcList,
        masks: &mut WhereMaskSet,
        clause: &mut WhereClause,
        one: &WhereTerm,
        two: &WhereTerm,
    ) -> DbResult<()> {
        const LESS: u16 = WO_EQ | WO_LT | WO_LE;
        const GREATER: u16 = WO_EQ | WO_GT | WO_GE;
        let ops = one.operator | two.operator;
        if (one.flags | two.flags) & (TERM_VNULL | TERM_LIKEOPT) != 0
            || one.operator & (LESS | GREATER) == 0
            || two.operator & (LESS | GREATER) == 0
            || (ops & LESS != ops && ops & GREATER != ops)
        {
            return Ok(());
        }
        let (a, b) = (&one.expr, &two.expr);
        if a.flags.contains(ExprFlags::COMMUTED) != b.flags.contains(ExprFlags::COMMUTED)
            || expr_compare(None, a.left.as_deref(), b.left.as_deref(), None)?
                != ExprComparison::Equal
            || expr_compare(None, a.right.as_deref(), b.right.as_deref(), None)?
                != ExprComparison::Equal
        {
            return Ok(());
        }
        let op = if ops.is_power_of_two() {
            opcode(a)
        } else if ops & (WO_LT | WO_LE) != 0 {
            TK_LE
        } else {
            TK_GE
        };
        let mut combined = self.services.duplicate_expr(a)?;
        combined.op = ExprOp::Token(op);
        let id = self.insert_derived(clause, combined, TERM_VIRTUAL | TERM_DYNAMIC)?;
        self.expr_analyze(sources, masks, clause, id)
    }

    fn expr_analyze_or_term(
        &mut self,
        sources: &SrcList,
        masks: &mut WhereMaskSet,
        clause: &mut WhereClause,
        id: WhereTermId,
        expr: &Expr,
    ) -> DbResult<()> {
        let mut disjuncts = where_clause_init();
        where_split(&mut disjuncts, Some(expr), TK_OR, &mut |e| {
            self.services.duplicate_expr(e)
        })?;
        self.analyze_terms(sources, masks, &mut disjuncts)?;
        let mut indexable = Bitmask::MAX;
        let mut to_in = Bitmask::MAX;
        for i in 0..disjuncts.terms.len() {
            if indexable == 0 {
                break;
            }
            let term = &disjuncts.terms[i];
            if term.operator & WO_SINGLE == 0 {
                to_in = 0;
                let mut and = where_clause_init();
                where_split(&mut and, Some(&term.expr), TK_AND, &mut |e| {
                    self.services.duplicate_expr(e)
                })?;
                self.analyze_terms(sources, masks, &mut and)?;
                and.uses_outer = true;
                indexable &= and
                    .terms
                    .iter()
                    .filter(|term| allowed_op(opcode(&term.expr)) || term.operator == WO_AUX)
                    .fold(0, |bits, term| bits | term_mask(masks, term));
                let term = &mut disjuncts.terms[i];
                term.operator = WO_AND;
                term.flags |= TERM_ANDINFO;
                term.left_cursor = None;
                term.detail = WhereTermDetail::And(Box::new(WhereAndInfo { clause: and }));
            } else if term.flags & TERM_COPIED == 0 {
                let mut bits = term_mask(masks, term);
                if term.flags & TERM_VIRTUAL != 0 {
                    if let Some(parent) = term.parent {
                        bits |= term_mask(masks, &disjuncts.terms[parent]);
                    }
                }
                indexable &= bits;
                to_in &= if term.operator & WO_EQ == 0 { 0 } else { bits };
            }
        }

        clause.terms[id].operator = WO_OR;
        clause.terms[id].flags |= TERM_ORINFO;
        clause.has_or |= indexable != 0;
        if indexable != 0 && disjuncts.terms.len() == 2 {
            for i in 0.. {
                let Some(one) = where_nth_subterm(&disjuncts.terms[0], i) else {
                    break;
                };
                for j in 0.. {
                    let Some(two) = where_nth_subterm(&disjuncts.terms[1], j) else {
                        break;
                    };
                    self.where_combine_disjuncts(sources, masks, clause, one, two)?;
                }
            }
        }
        if indexable != 0 && to_in != 0 {
            if let Some(in_expr) = self.or_to_in(masks, &mut disjuncts, expr, to_in)? {
                let child = self.insert_derived(clause, in_expr, TERM_VIRTUAL | TERM_DYNAMIC)?;
                self.expr_analyze(sources, masks, clause, child)?;
                mark_term_as_child(clause, child, id)?;
            }
        }
        clause.terms[id].detail = WhereTermDetail::Or(Box::new(WhereOrInfo {
            clause: disjuncts,
            indexable,
        }));
        Ok(())
    }

    fn or_to_in(
        &mut self,
        masks: &WhereMaskSet,
        disjuncts: &mut WhereClause,
        parent: &Expr,
        to_in: Bitmask,
    ) -> DbResult<Option<Expr>> {
        let mut previous = None;
        for _ in 0..2 {
            for term in &mut disjuncts.terms {
                term.flags &= !TERM_OK;
            }
            let Some(first) = disjuncts
                .terms
                .iter()
                .find(|term| term.left_cursor != previous && term_mask(masks, term) & to_in != 0)
            else {
                break;
            };
            let cursor = first.left_cursor;
            previous = cursor;
            let column = first.left_column();
            let first_expr = Rc::clone(&first.expr);
            let first_left = left(&first_expr)?;
            let mut all_compatible = true;
            for term in &mut disjuncts.terms {
                if term.left_cursor != cursor {
                    continue;
                }
                let lhs = left(&term.expr)?;
                if term.left_column() != column
                    || (column == Some(XN_EXPR)
                        && expr_compare(Some(self.context), Some(lhs), Some(first_left), None)?
                            != ExprComparison::Equal)
                {
                    all_compatible = false;
                    break;
                }
                let rhs_affinity = self.affinity(right(&term.expr)?)?;
                if rhs_affinity != Affinity::None && rhs_affinity != self.affinity(lhs)? {
                    all_compatible = false;
                    break;
                }
                term.flags |= TERM_OK;
            }
            if !all_compatible {
                continue;
            }
            let collation = self.comparison_collation(&first_expr)?;
            let mut args = Vec::new();
            for term in disjuncts
                .terms
                .iter()
                .filter(|term| term.flags & TERM_OK != 0)
            {
                let other = self.comparison_collation(&term.expr)?;
                let matches = match (&collation, &other) {
                    (Some((a, a_enc)), Some((b, b_enc))) => {
                        a_enc == b_enc && a.eq_ignore_ascii_case(b)
                    }
                    (None, None) => true,
                    _ => false,
                };
                if !matches {
                    return Ok(None);
                }
                args.try_reserve(1)?;
                args.push(list_item(self.services.duplicate_expr(right(&term.expr)?)?));
            }
            let mut lhs = self.services.duplicate_expr(first_left)?;
            if let Some((name, encoding)) = collation {
                lhs = self.context.with_collations(|parse, collations| {
                    if collations.expr_coll_seq(parse, &lhs)?.is_some_and(|seq| {
                        seq.name.eq_ignore_ascii_case(&name) && seq.encoding == encoding
                    }) {
                        Ok(lhs)
                    } else {
                        collations.expr_add_collate_string(parse, lhs, &name)
                    }
                })?;
            }
            let mut expr = binary(TK_IN, parent.origin, Some(lhs), None);
            for arg in &args {
                expr.height = expr.height.max(arg.expr.height.saturating_add(1));
                expr.flags
                    .insert(ExprFlags(arg.expr.flags.0 & ExprFlags::PROPAGATE.0));
            }
            expr.arguments = ExprArguments::List(ExprList(args));
            transfer_join_markings(&mut expr, parent);
            return Ok(Some(expr));
        }
        Ok(None)
    }
}

fn list_item(expr: Expr) -> ExprListItem {
    ExprListItem {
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
    }
}

#[derive(Debug)]
struct LikePrefix {
    bytes: Vec<u8>,
    complete: bool,
    no_case: bool,
}

fn parameter(expr: &Expr) -> DbResult<NonZeroU32> {
    u32::try_from(expr.column_or_variable)
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or_else(|| internal("invalid WHERE variable number"))
}

fn is_numeric_prefix(prefix: &mut Vec<u8>, has_space: bool) -> DbResult<bool> {
    if atof(prefix).1 > 0 {
        return Ok(true);
    }
    if has_space {
        prefix.try_reserve(1)?;
        prefix.push(b'0');
        let numeric = atof(prefix).1 > 0;
        prefix.pop();
        if numeric {
            return Ok(true);
        }
    }
    let rest = prefix.strip_prefix(b"-").unwrap_or(prefix);
    Ok(!rest.is_empty()
        && b"inf"
            .get(..rest.len())
            .is_some_and(|inf| rest.eq_ignore_ascii_case(inf)))
}

fn pattern_prefix(
    pattern: &[u8],
    function: LikeFunction,
    encoding: Encoding,
    numeric_possible: bool,
) -> DbResult<Option<LikePrefix>> {
    let pattern = pattern.split(|&b| b == 0).next().unwrap_or_default();
    let mut count = 0;
    let mut stop = None;
    while let Some(&byte) = pattern.get(count) {
        stop = Some(byte);
        if byte == function.any || byte == function.one || Some(byte) == function.set {
            break;
        }
        let previous = count;
        count += 1;
        if Some(byte) == function.escape && pattern.get(count).is_some_and(u8::is_ascii) {
            count += 1;
        } else if byte >= 0x80 {
            let mut rest = &pattern[previous..];
            let code = utf8_read(&mut rest).ok_or_else(|| internal("missing pattern byte"))?;
            if byte == 0xff
                || code >= 0xfffd
                || matches!(code, 0x7ff | 0xd7ff)
                || encoding == Encoding::Utf16Le
            {
                count = previous;
                break;
            }
            count = pattern.len() - rest.len();
        }
    }
    if count == 0
        || (count == 1 && Some(pattern[0]) == function.escape)
        || pattern[count - 1] == 0xff
    {
        return Ok(None);
    }
    let complete =
        stop == Some(function.any) && pattern.len() == count + 1 && encoding != Encoding::Utf16Le;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(count)?;
    let mut i = 0;
    while i < count {
        if Some(pattern[i]) == function.escape {
            i += 1;
        }
        bytes.push(pattern[..count].get(i).copied().unwrap_or(0));
        i += 1;
    }
    if numeric_possible {
        let has_space = bytes.len() < pattern.len();
        if is_numeric_prefix(&mut bytes, has_space)? {
            return Ok(None);
        }
        let last = bytes.len() - 1;
        bytes[last] += 1;
        if is_numeric_prefix(&mut bytes, has_space)? {
            return Ok(None);
        }
        bytes[last] -= 1;
    }
    bytes.truncate(
        bytes
            .iter()
            .position(|&byte| byte == 0)
            .unwrap_or(bytes.len()),
    );
    Ok(Some(LikePrefix {
        bytes,
        complete,
        no_case: function.case_insensitive,
    }))
}

impl WhereExprAnalyzer<'_, '_, '_, '_> {
    fn like_function(&self, expr: &Expr) -> DbResult<Option<LikeFunction>> {
        let args = list(expr);
        if !matches!(args.len(), 2 | 3) {
            return Ok(None);
        }
        let name = token(expr)?;
        let Some(function) = self
            .context
            .find_function(name, args.len() as i16, Encoding::Utf8)
            .callable()
        else {
            return Ok(None);
        };
        if function.flags & SQLITE_FUNC_LIKE == 0 {
            return Ok(None);
        }
        let (any, one, set) = if function.name.eq_ignore_ascii_case(b"glob") {
            (b'*', b'?', Some(b'['))
        } else {
            (b'%', b'_', None)
        };
        let escape = if let Some(item) = args.get(2) {
            if opcode(&item.expr) != TK_STRING {
                return Ok(None);
            }
            let &[escape] = token(&item.expr)?
                .split(|&b| b == 0)
                .next()
                .unwrap_or_default()
            else {
                return Ok(None);
            };
            if escape == any || escape == one {
                return Ok(None);
            }
            Some(escape)
        } else {
            None
        };
        Ok(Some(LikeFunction {
            any,
            one,
            set,
            escape,
            case_insensitive: function.flags & SQLITE_FUNC_CASE == 0,
        }))
    }

    fn is_like_or_glob(&mut self, expr: &Expr) -> DbResult<Option<LikePrefix>> {
        let Some(function) = self.like_function(expr)? else {
            return Ok(None);
        };
        let args = list(expr);
        let pattern = skip_collate(&args[0].expr)?;
        let target = &args[1].expr;
        let encoding = self.context.connection().encoding;
        let owned;
        let bytes = match opcode(pattern) {
            TK_STRING => token(pattern)?,
            TK_VARIABLE => {
                let Some(value) = self.context.planning_binding(parameter(pattern)?, false)? else {
                    return Ok(None);
                };
                let ValueRef::Text(bytes, enc) = value.value_ref()? else {
                    return Ok(None);
                };
                owned = if enc == Encoding::Utf8 {
                    bytes_copy(bytes)?
                } else {
                    let mut text = Mem::new(ValueSettings::default());
                    text.copy_from(value)?;
                    bytes_copy(
                        text.value_text(Encoding::Utf8)?
                            .ok_or_else(|| internal("non-null LIKE binding lost its text"))?,
                    )?
                };
                &owned
            }
            _ => return Ok(None),
        };
        let numeric_possible = opcode(target) != TK_COLUMN
            || self.affinity(target)? != Affinity::Text
            || self.is_vtab(target)?;
        let prefix = pattern_prefix(bytes, function, encoding, numeric_possible)?;
        if prefix.as_ref().is_some_and(|prefix| prefix.complete)
            && opcode(pattern) == TK_VARIABLE
            && token(pattern)?.len() > 1
        {
            // Retain a named parameter even when the LIKE predicate is fully
            // covered by its bounds and does not emit an OP_Variable itself.
            let reg = self.context.with_parse(get_temp_reg)?;
            let emit = self.context.with_vdbe(|v| {
                v.code().emit(Instruction {
                    opcode: Opcode::Variable,
                    p1: Operand::Int(i32::from(pattern.column_or_variable)),
                    p2: Operand::Register(reg),
                    p3: Operand::Int(0),
                    p4: vm::P4::None,
                    p5: 0,
                })?;
                Ok(())
            });
            let release = self.context.with_parse(|parse| {
                release_temp_reg(parse, reg);
                Ok(())
            });
            emit.and(release)?;
        }
        Ok(prefix)
    }

    fn add_like_terms(
        &mut self,
        sources: &SrcList,
        masks: &mut WhereMaskSet,
        clause: &mut WhereClause,
        id: WhereTermId,
        expr: &Expr,
        prefix: LikePrefix,
    ) -> DbResult<()> {
        let LikePrefix {
            bytes: mut lower,
            mut complete,
            no_case,
        } = prefix;
        let mut upper = bytes_copy(&lower)?;
        let collation: &[u8] = if no_case {
            clause.terms[id].flags |= TERM_LIKE;
            lower.make_ascii_uppercase();
            upper.make_ascii_lowercase();
            b"NOCASE"
        } else {
            b"BINARY"
        };
        let mut last = upper
            .len()
            .checked_sub(1)
            .ok_or_else(|| internal("empty LIKE prefix"))?;
        if no_case && upper[last] == b'@' {
            complete = false;
        }
        while upper[last] == 0xbf && last > 0 {
            upper[last] = 0x80;
            last -= 1;
        }
        upper[last] += 1;
        let mut ids = [0; 2];
        for ((operator, bytes), child) in [(TK_GE, lower), (TK_LT, upper)].into_iter().zip(&mut ids)
        {
            let operand = self.services.duplicate_expr(&list(expr)[1].expr)?;
            let lhs = self.context.with_collations(|parse, collations| {
                collations.expr_add_collate_string(parse, operand, collation)
            })?;
            let mut rhs = Expr::new(ExprOp::Token(TK_STRING), expr.origin);
            rhs.literal = ExprLiteral::Token(bytes.into_boxed_slice());
            let mut term = binary(operator, expr.origin, Some(lhs), Some(rhs));
            transfer_join_markings(&mut term, expr);
            *child =
                self.insert_derived(clause, term, TERM_VIRTUAL | TERM_DYNAMIC | TERM_LIKEOPT)?;
        }
        for child in ids {
            self.expr_analyze(sources, masks, clause, child)?;
            if complete {
                mark_term_as_child(clause, child, id)?;
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;
    use core::sqliteint::{
        AggInfo, AggInfoId, AuthorizerDecision, AuthorizerRequest, BuiltinFunction, CollationHost,
        CollationLookup, CollationLookupMode, Column, ColumnFlags, ConnectionFlags, ConnectionId,
        ConnectionView, DbId, DiagnosticHost, FuncDef, FunctionImplementation, FunctionResolution,
        IndexId, IndexSample, OpenState, Parse, Pc, ResolvedCollation, Schema, SchemaId,
        SchemaInitInfo, SchemaLoadState, SchemaRoot, SqlHost, StatementId, TableKind, Token,
        Trigger, TriggerId, Value, VirtualTableId,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use syntax::parse::{TK_COLLATE, TK_PLUS};
    use vm::vdbeaux::part_02::BindReprepare;

    const VIRTUAL: TableId = TableId(2);
    const SCHEMA: SchemaId = SchemaId(3);
    const ORIGIN: ExprOrigin = ExprOrigin::Offset(0);
    const TEST_INDEX: IndexId = IndexId(17);

    #[derive(Default)]
    struct Host {
        schema: Schema,
        init: SchemaInitInfo,
        virtual_table: Option<Table>,
        expression_index: Option<Index>,
        function_constraint: Option<DbResult<i32>>,
        flags: ConnectionFlags,
        function: Option<FuncDef>,
        binding: Option<Mem<'static>>,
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
                limits: &HARD_LIMITS,
                schema_load: &self.init,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }

        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            assert_eq!(db, DbId::MAIN);
            Ok(CatalogSchema {
                id: SCHEMA,
                schema: &self.schema,
                shared_cache: false,
            })
        }

        fn table(&self, id: TableId) -> DbResult<&Table> {
            assert_eq!(id, VIRTUAL);
            Ok(self
                .virtual_table
                .as_ref()
                .expect("no virtual table in fixture"))
        }

        fn index(&self, id: IndexId) -> DbResult<&Index> {
            assert_eq!(id, TEST_INDEX);
            Ok(self.expression_index.as_ref().expect("no index in fixture"))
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
        fn retained_binding(
            &self,
            statement: StatementId,
            parameter: NonZeroU32,
        ) -> DbResult<Option<&Mem<'_>>> {
            assert_eq!((statement, parameter.get()), (StatementId(1), 1));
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
        fn collations(&mut self) -> &mut dyn CollationHost {
            self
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
        fn vtab_function_constraint(
            &mut self,
            name: &[u8],
            arity: i16,
            column: &Expr,
        ) -> DbResult<i32> {
            assert_eq!(
                (name, arity, table_id(column)),
                (&b"CuStOm"[..], 2, Some(VIRTUAL))
            );
            self.function_constraint
                .take()
                .expect("unexpected xFindFunction")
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

    fn collation(name: &[u8]) -> ResolvedCollation<'_> {
        ResolvedCollation {
            name,
            encoding: Encoding::Utf8,
            aligned: false,
            compare: &|left, right| left.cmp(right),
        }
    }

    impl CollationHost for Host {
        fn find_coll_seq(
            &mut self,
            _: Encoding,
            _: Option<&[u8]>,
            _: CollationLookupMode,
        ) -> DbResult<CollationLookup<'_>> {
            unreachable!()
        }
        fn locate_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &[u8],
            _: SchemaLoadState,
        ) -> DbResult<CollationLookup<'_>> {
            unreachable!()
        }
        fn expr_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<Option<ResolvedCollation<'_>>> {
            Ok(if opcode(expr) == TK_COLLATE {
                Some(collation(b"NOCASE"))
            } else {
                None
            })
        }
        fn expr_nn_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            unreachable!()
        }
        fn expr_coll_seq_match(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<bool> {
            Ok(true)
        }
        fn expr_compare_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            unreachable!()
        }
        fn binary_compare_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            lhs: &Expr,
            rhs: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            let name: &[u8] = if [lhs, rhs].iter().any(|expr| opcode(expr) == TK_COLLATE) {
                b"NOCASE"
            } else {
                b"BINARY"
            };
            Ok(collation(name))
        }
        fn binary_compare(&self, left: &[u8], right: &[u8]) -> std::cmp::Ordering {
            left.cmp(right)
        }
        fn is_binary(&self, _: Option<ResolvedCollation<'_>>) -> bool {
            unreachable!()
        }
        fn expr_add_collate_token(
            &mut self,
            _: &mut Parse<'_>,
            _: Expr,
            _: Token<'_>,
            _: bool,
        ) -> DbResult<Expr> {
            unreachable!()
        }
        fn expr_add_collate_string(
            &mut self,
            _: &mut Parse<'_>,
            expr: Expr,
            name: &[u8],
        ) -> DbResult<Expr> {
            let mut wrapper = binary(TK_COLLATE, expr.origin, Some(expr), None);
            wrapper.literal = ExprLiteral::Token(name.into());
            wrapper
                .flags
                .insert(ExprFlags::SKIP.union(ExprFlags::COLLATE));
            Ok(wrapper)
        }
        fn expr_skip_collate<'a>(&self, _: &'a Expr) -> &'a Expr {
            unreachable!()
        }
        fn expr_skip_collate_and_likely<'a>(&self, _: &'a Expr) -> &'a Expr {
            unreachable!()
        }
    }

    struct Services;

    impl ExprEmitServices for Services {
        fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
            Ok(copy(expr))
        }
        fn database_for_table(&self, _: &CompileContext<'_, '_, '_>, table: TableId) -> DbResult<DbId> {
            assert_eq!(table, VIRTUAL);
            Ok(DbId::MAIN)
        }
        fn aggregate(&self, _: AggInfoId) -> DbResult<&AggInfo> {
            unreachable!()
        }
        fn code_subselect(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &Expr,
        ) -> DbResult<Register> {
            unreachable!()
        }
        fn code_in(
            &mut self,
            _: &mut CompileContext<'_, '_, '_>,
            _: &Expr,
            _: Operand,
            _: Operand,
        ) -> DbResult<()> {
            unreachable!()
        }
    }

    fn copy(expr: &Expr) -> Expr {
        let mut out = Expr::new(expr.op, expr.origin);
        out.flags = expr.flags;
        out.affinity = expr.affinity;
        out.height = expr.height;
        out.table_or_register = expr.table_or_register;
        out.column_or_variable = expr.column_or_variable;
        out.literal = match &expr.literal {
            ExprLiteral::Token(bytes) => ExprLiteral::Token(bytes.clone()),
            ExprLiteral::Integer(n) => ExprLiteral::Integer(*n),
            ExprLiteral::None => ExprLiteral::None,
        };
        out.detail = match expr.detail {
            ExprDetail::Table(id) => ExprDetail::Table(id),
            ExprDetail::RegisterCount(count) => ExprDetail::RegisterCount(count),
            ExprDetail::None => ExprDetail::None,
            _ => unreachable!(),
        };
        out.left = expr.left.as_deref().map(|expr| Box::new(copy(expr)));
        out.right = expr.right.as_deref().map(|expr| Box::new(copy(expr)));
        let list = |list: &ExprList| {
            ExprList(
                list.0
                    .iter()
                    .map(|item| list_item(copy(&item.expr)))
                    .collect(),
            )
        };
        out.arguments = match &expr.arguments {
            ExprArguments::List(args) => ExprArguments::List(list(args)),
            ExprArguments::Select(query) => ExprArguments::Select(Box::new(Select {
                result: list(&query.result),
                predicate: query.predicate.as_ref().map(copy),
                limit: query.limit.as_ref().map(copy),
                flags: query.flags,
                ..Select::default()
            })),
            ExprArguments::None => ExprArguments::None,
        };
        out
    }

    fn with_analyzer<T>(
        host: &mut Host,
        run: impl FnOnce(&mut WhereExprAnalyzer<'_, '_, '_, '_>) -> T,
    ) -> T {
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 10_000);
        let mut context =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        run(&mut WhereExprAnalyzer {
            context: &mut context,
            services: &mut Services,
        })
    }

    fn sources(ids: &[u32]) -> SrcList {
        SrcList(
            ids.iter()
                .map(|&id| SrcItem {
                    cursor: Some(CursorId(id)),
                    ..SrcItem::default()
                })
                .collect(),
        )
    }

    fn analyze(
        analyzer: &mut WhereExprAnalyzer<'_, '_, '_, '_>,
        from: &SrcList,
        expr: &Expr,
    ) -> DbResult<WhereClause> {
        let mut clause = where_clause_init();
        let mut masks = WhereMaskSet::from_sources(from)?;
        where_split(&mut clause, Some(expr), TK_AND, &mut |expr| Ok(copy(expr)))?;
        analyzer.where_expr_analyze(from, &mut masks, &mut clause)?;
        Ok(clause)
    }

    fn col(id: i32, position: i16) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ORIGIN);
        expr.table_or_register = id;
        expr.column_or_variable = position;
        expr
    }

    fn integer(n: u32) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), ORIGIN);
        expr.literal = ExprLiteral::Integer(n);
        expr.flags.insert(ExprFlags::INT_VALUE);
        expr
    }

    fn pair(op: u8, lhs: Expr, rhs: Expr) -> Expr {
        binary(op, ORIGIN, Some(lhs), Some(rhs))
    }

    fn with_args(op: u8, exprs: impl IntoIterator<Item = Expr>) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(op), ORIGIN);
        expr.arguments = ExprArguments::List(ExprList(exprs.into_iter().map(list_item).collect()));
        expr
    }

    #[test]
    fn outer_on_commuted_terms_keep_the_left_join_barrier() {
        with_analyzer(&mut Host::default(), |analyzer| {
            let mut expr = pair(TK_GT, col(13, 3), col(52, 7));
            expr.mark_on_origin(CursorId(52), OnClauseKind::Outer);
            let clause = analyze(analyzer, &sources(&[13, 52]), &expr).unwrap();
            let [original, commuted] = &clause.terms[..] else {
                panic!("expected a commuted term")
            };
            assert_eq!(
                (
                    original.operator,
                    original.prereq_right,
                    original.prereq_all
                ),
                (WO_GT, 3, 3)
            );
            assert_eq!(
                (
                    commuted.operator,
                    commuted.prereq_right,
                    commuted.prereq_all
                ),
                (WO_LT, 1, 3)
            );
            assert_eq!(
                (
                    commuted.left_cursor,
                    commuted.left_column(),
                    commuted.parent
                ),
                (Some(CursorId(52)), Some(7), Some(0))
            );
            assert_eq!(original.children, 1);
            assert!(commuted.expr.flags.contains(ExprFlags::OUTER_ON));
        });
    }

    #[test]
    fn predicate_occurrences_distinguish_copies_and_survive_commutation() {
        with_analyzer(&mut Host::default(), |analyzer| {
            let predicate = || pair(TK_EQ, integer(1), col(5, 1));
            let conjunction = pair(
                TK_AND,
                pair(TK_AND, predicate(), predicate()),
                pair(TK_EQ, col(5, 1), col(5, 2)),
            );
            let repeated = left(&conjunction).unwrap();
            let mut clause = where_clause_init();
            let originals =
                where_split_with_occurrences(&mut clause, Some(&conjunction), TK_AND, &mut |e| {
                    Ok(copy(e))
                })
                .unwrap();
            let first = originals.id_of(left(repeated).unwrap()).unwrap();
            let second = originals.id_of(right(repeated).unwrap()).unwrap();
            assert_ne!(first, second);
            assert_eq!(originals.id_of(&predicate()), None);

            let sources = sources(&[5]);
            let mut masks = WhereMaskSet::from_sources(&sources).unwrap();
            analyzer
                .where_expr_analyze(&sources, &mut masks, &mut clause)
                .unwrap();
            assert_eq!(clause.terms[0].predicate_id, Some(first));
            assert_eq!(clause.terms[1].predicate_id, Some(second));
            assert_eq!(clause.terms[0].left_cursor, Some(CursorId(5)));
            assert_eq!(originals.id_of(&clause.terms[0].expr), None);
            assert_eq!(clause.terms[3].parent, Some(2));
            assert_eq!(clause.terms[3].predicate_id, None);
        });
    }

    #[test]
    fn or_rewrites_to_in_or_a_range_without_disabling_the_residual() {
        with_analyzer(&mut Host::default(), |analyzer| {
            let from = sources(&[5]);
            let equality = |n| pair(TK_EQ, col(5, 1), integer(n));
            let or = pair(TK_OR, equality(1), pair(TK_EQ, integer(2), col(5, 1)));
            let clause = analyze(analyzer, &from, &or).unwrap();
            assert!(clause.has_or);
            let [original, in_term] = &clause.terms[..] else {
                panic!("missing IN term")
            };
            assert_eq!(
                (original.operator, in_term.operator, in_term.parent),
                (WO_OR, WO_IN, Some(0))
            );
            assert!(matches!(
                list(&in_term.expr)[0].expr.literal,
                ExprLiteral::Integer(1)
            ));
            assert!(matches!(
                list(&in_term.expr)[1].expr.literal,
                ExprLiteral::Integer(2)
            ));

            let range_or = pair(
                TK_OR,
                pair(TK_GT, col(5, 1), integer(3)),
                pair(TK_AND, equality(3), pair(TK_GE, col(5, 2), integer(4))),
            );
            let clause = analyze(analyzer, &from, &range_or).unwrap();
            let [original, derived] = &clause.terms[..] else {
                panic!("missing range term")
            };
            assert_eq!(
                (original.operator, derived.operator, derived.parent),
                (WO_OR, WO_GE, None)
            );
            let WhereTermDetail::Or(or) = &original.detail else {
                panic!("missing OR metadata")
            };
            assert_eq!(or.indexable, 1);
            let WhereTermDetail::And(and) = &or.clause.terms[1].detail else {
                panic!("missing AND metadata")
            };
            assert!(and.clause.uses_outer);
        });
    }

    #[test]
    fn select_row_slices_share_a_materialization_and_keep_correlated_prerequisites() {
        with_analyzer(&mut Host::default(), |analyzer| {
            let from = sources(&[5, 32]);
            let lhs = || with_args(TK_VECTOR, [col(5, 0), col(5, 1)]);
            let mut subquery = Expr::new(ExprOp::Token(TK_SELECT), ORIGIN);
            subquery.flags.insert(ExprFlags::VAR_SELECT);
            subquery.arguments = ExprArguments::Select(Box::new(Select {
                result: ExprList(vec![list_item(integer(3)), list_item(integer(8))]),
                predicate: Some(col(32, 0)),
                ..Select::default()
            }));
            let clause = analyze(analyzer, &from, &pair(TK_IS, lhs(), copy(&subquery))).unwrap();
            assert_eq!(clause.base_terms, 3);
            assert_eq!(clause.terms[0].operator, WO_ROWVAL);
            assert_eq!(
                clause.terms[0].flags & (TERM_CODED | TERM_VIRTUAL),
                TERM_CODED | TERM_VIRTUAL
            );
            let mut registers = None;
            for (position, term) in clause.terms[1..].iter().enumerate() {
                assert_eq!((term.operator, term.prereq_right), (WO_IS, 2));
                assert_ne!(term.flags & TERM_VARSELECT, 0);
                let field = right(&term.expr).unwrap();
                assert_eq!(field.column_or_variable, position as i16);
                assert_eq!(
                    registers.get_or_insert(field.table_or_register),
                    &field.table_or_register
                );
            }

            let mut in_expr = binary(TK_IN, ORIGIN, Some(lhs()), None);
            in_expr.arguments = subquery.arguments;
            let clause = analyze(analyzer, &from, &in_expr).unwrap();
            assert_eq!(clause.terms[0].children, 2);
            assert!(Rc::ptr_eq(&clause.terms[0].expr, &clause.terms[1].expr));
            assert_eq!(
                (
                    clause.terms[1].vector_field(),
                    clause.terms[2].vector_field()
                ),
                (1, 2)
            );
            let ExprArguments::Select(query) = &mut in_expr.arguments else {
                unreachable!()
            };
            query.limit = Some(integer(1));
            assert_eq!(analyze(analyzer, &from, &in_expr).unwrap().terms.len(), 1);
            let ExprArguments::Select(query) = &mut in_expr.arguments else {
                unreachable!()
            };
            query.result.0.pop();
            assert_eq!(
                analyze(analyzer, &from, &in_expr)
                    .unwrap_err()
                    .message_bytes(),
                b"sub-select returns 1 columns - expected 2"
            );
        });
    }

    #[test]
    fn projection_usage_resolves_the_drafts_select_with_fresh_cursor_masks() {
        let mut host = Host::default();
        let from = sources(&[5, 32]);
        let fields = with_analyzer(&mut host, |analyzer| {
            let mut query = Expr::new(ExprOp::Token(TK_SELECT), ORIGIN);
            query.flags.insert(ExprFlags::VAR_SELECT);
            query.arguments = ExprArguments::Select(Box::new(Select {
                result: ExprList(vec![list_item(integer(1)), list_item(integer(2))]),
                predicate: Some(col(32, 0)),
                ..Select::default()
            }));
            let fields = analyzer
                .context
                .project_select_row(&query, NonZeroU16::new(2).unwrap())
                .unwrap();
            let mut masks = WhereMaskSet::from_sources(&from).unwrap();
            assert_eq!(
                where_expr_usage_nn(analyzer.context, &mut masks, &fields[0]).unwrap(),
                2
            );
            assert!(masks.var_select);

            let list = ExprList(vec![list_item(col(5, 0)), list_item(copy(&fields[1]))]);
            let mut masks = WhereMaskSet::from_sources(&from).unwrap();
            assert_eq!(
                where_expr_list_usage(analyzer.context, &mut masks, Some(&list)).unwrap(),
                3
            );
            assert!(masks.var_select);
            fields
        });

        with_analyzer(&mut host, |analyzer| {
            let mut masks = WhereMaskSet::from_sources(&from).unwrap();
            let error = where_expr_usage(analyzer.context, &mut masks, fields.first()).unwrap_err();
            assert_eq!(
                error.message_bytes(),
                b"unknown split SELECT materialization slot"
            );
        });
    }

    #[test]
    fn in_list_diagnostics_distinguish_selects_and_literal_row_values() {
        let mut subquery = Expr::new(ExprOp::Token(TK_SELECT), ORIGIN);
        subquery.arguments = ExprArguments::Select(Box::new(Select {
            result: ExprList(vec![list_item(integer(1)), list_item(integer(2))]),
            ..Select::default()
        }));
        let mut expr = with_args(TK_IN, [integer(1), integer(2)]);

        expr.left = Some(Box::new(subquery));
        with_analyzer(&mut Host::default(), |analyzer| {
            let error = analyze(analyzer, &SrcList::default(), &expr).unwrap_err();
            assert_eq!(
                error.message_bytes(),
                b"sub-select returns 2 columns - expected 1"
            );
        });

        expr.left = Some(Box::new(with_args(TK_VECTOR, [integer(1), integer(2)])));
        with_analyzer(&mut Host::default(), |analyzer| {
            let error = analyze(analyzer, &SrcList::default(), &expr).unwrap_err();
            assert_eq!(error.message_bytes(), b"row value misused");
        });

        expr.left = Some(Box::new(col(5, 0)));
        with_analyzer(&mut Host::default(), |analyzer| {
            let clause = analyze(analyzer, &sources(&[5]), &expr).unwrap();
            assert_eq!(clause.terms[0].operator, WO_IN);
        });
    }

    #[test]
    fn like_prefix_keeps_escape_utf16_and_numeric_boundary_semantics() {
        let like = LikeFunction {
            any: b'%',
            one: b'_',
            set: None,
            escape: Some(b'!'),
            case_insensitive: true,
        };
        for pattern in [&b"-%"[..], b"-In%", b"1.0e%", b"/%"] {
            assert!(pattern_prefix(pattern, like, Encoding::Utf8, true)
                .unwrap()
                .is_none());
        }
        let escaped = pattern_prefix(b"a!%Bc%", like, Encoding::Utf8, false)
            .unwrap()
            .unwrap();
        assert_eq!(escaped.bytes, b"a%Bc");
        assert!(escaped.complete);
        let broken = pattern_prefix(b"abc\xff%", like, Encoding::Utf8, false)
            .unwrap()
            .unwrap();
        assert_eq!(broken.bytes, b"abc");
        assert!(!broken.complete);
        let prefix = pattern_prefix(b"abc\xc3\xa9%", like, Encoding::Utf16Le, false)
            .unwrap()
            .unwrap();
        assert_eq!(prefix.bytes, b"abc");
        assert!(!prefix.complete);
    }

    #[test]
    fn bound_like_range_records_reprepare_and_keeps_the_named_variable() {
        for qpsg in [false, true] {
            let mut host = Host {
                flags: if qpsg {
                    ConnectionFlags::ENABLE_QPSG
                } else {
                    ConnectionFlags::default()
                },
                function: Some(FuncDef::builtin(
                    b"like".as_slice().into(),
                    2,
                    BuiltinFunction::Like {
                        flags: SQLITE_FUNC_LIKE,
                    },
                    FunctionImplementation::Scalar(std::sync::Arc::new(|_, _| unreachable!())),
                )),
                binding: Some(Mem::from_value(
                    Value::Text {
                        bytes: b"aBc%".to_vec(),
                        encoding: Encoding::Utf8,
                    },
                    ValueSettings::default(),
                )),
                ..Host::default()
            };
            with_analyzer(&mut host, |analyzer| {
                analyzer.context.tail().reprepare = Some(StatementId(1));
                let mut pattern = Expr::new(ExprOp::Token(TK_VARIABLE), ORIGIN);
                pattern.column_or_variable = 1;
                pattern.literal = ExprLiteral::Token(b":p".as_slice().into());
                let mut subject = col(5, 0);
                subject.affinity = Affinity::Text;
                let mut expr = with_args(TK_FUNCTION, [pattern, subject]);
                expr.literal = ExprLiteral::Token(b"like".as_slice().into());
                let clause = analyze(analyzer, &sources(&[5]), &expr).unwrap();
                let (policy, next) = analyzer
                    .context
                    .with_vdbe(|v| Ok((v.reprepare_on_bind().policy(1)?, v.code().next_pc())))
                    .unwrap();
                if qpsg {
                    assert_eq!(
                        (policy, next, clause.terms.len()),
                        (BindReprepare::None, Pc(1), 1)
                    );
                } else {
                    assert_eq!((policy, next), (BindReprepare::Any, Pc(2)));
                    let [original, lower, upper] = &clause.terms[..] else {
                        panic!("missing LIKE range")
                    };
                    assert_eq!(
                        (original.children, lower.operator, upper.operator),
                        (2, WO_GE, WO_LT)
                    );
                    assert_eq!(token(right(&lower.expr).unwrap()).unwrap(), b"ABC");
                    assert_eq!(token(right(&upper.expr).unwrap()).unwrap(), b"abd");
                }
            });
        }
    }

    #[test]
    fn expression_index_keys_map_schema_cursors_and_bloom_checks_only_the_equality_prefix() {
        let key = |id| pair(TK_PLUS, col(id, 0), integer(3));
        let index = Index {
            name: b"key".as_slice().into(),
            columns: vec![IndexedColumn::Expression, IndexedColumn::Column(0)],
            collations: vec![
                KeyCollation::Named(b"binary".as_slice().into()),
                KeyCollation::Named(b"NOCASE".as_slice().into()),
            ],
            expressions: ExprList(vec![list_item(key(-1))]),
            key_columns: 1,
            table: VIRTUAL,
            schema: SCHEMA,
            row_estimates: Vec::new(),
            affinities: Vec::new(),
            sort_orders: Vec::new(),
            predicate: None,
            root: SchemaRoot::Unassigned,
            row_size_estimate: 0,
            on_error: ConflictAction::None,
            kind: core::sqliteint::IndexKind::Application,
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
            not_indexed_columns: 0,
        };
        let mut plan = WhereLoop::default();
        plan.plan.flags = WHERE_INDEXED;
        let btree = |count| {
            WhereLoopDetail::Btree(crate::whereint::WhereBtreeLoop {
                equalities: count,
                index: Some(TEST_INDEX),
                ..Default::default()
            })
        };
        plan.plan.detail = btree(1);
        assert!(where_loop_bloomable(&plan, Some(&index)));
        plan.plan.detail = btree(2);
        assert!(!where_loop_bloomable(&plan, Some(&index)));
        plan.plan.flags = WHERE_IPK;
        assert!(where_loop_bloomable(&plan, None));

        let mut host = Host {
            virtual_table: Some(Table {
                indexes: vec![TEST_INDEX],
                kind: TableKind::Ordinary {
                    add_column_offset: 0,
                    foreign_keys: Vec::new(),
                    defaults: ExprList::default(),
                },
                ..vtab()
            }),
            expression_index: Some(index),
            ..Host::default()
        };
        with_analyzer(&mut host, |analyzer| {
            let mut from = sources(&[5]);
            from.0[0].table = Some(VIRTUAL);
            let clause = analyze(analyzer, &from, &pair(TK_EQ, key(5), integer(9))).unwrap();
            let term = &clause.terms[0];
            assert_eq!(
                (term.operator, term.left_cursor, term.left_column()),
                (WO_EQ, Some(CursorId(5)), Some(XN_EXPR))
            );
            let clause = analyze(analyzer, &from, &pair(TK_EQ, key(6), integer(9))).unwrap();
            assert_eq!(clause.terms[0].operator, 0);
        });
    }

    fn vtab() -> Table {
        Table {
            name: b"v".as_slice().into(),
            columns: vec![Column {
                name: b"input".as_slice().into(),
                flags: ColumnFlags::HIDDEN,
                declared_type: None,
                standard_type: Default::default(),
                collation: None,
                affinity: Affinity::Text,
                not_null: ConflictAction::None,
                size_estimate: 0,
                name_hash: 0,
                default_index: None,
            }],
            indexes: Vec::new(),
            affinities: Vec::new(),
            checks_or_view_column_names: ExprList::default(),
            root: SchemaRoot::Unassigned,
            flags: Default::default(),
            integer_primary_key_column: None,
            non_virtual_columns: 1,
            row_estimate: 0,
            row_size_estimate: 0,
            key_conflict: ConflictAction::None,
            kind: TableKind::Virtual {
                arguments: Vec::new(),
            },
            triggers: Vec::new(),
            schema: SCHEMA,
            column_hashes: [0; 16],
        }
    }

    #[test]
    fn vtab_auxiliary_function_uses_the_raw_callback_code_and_propagates_errors() {
        let error = DbError::new(ResultCode::IOERR_NOMEM, "xFindFunction failed");
        for result in [Ok(1), Ok(300), Err(error.clone())] {
            let mut host = Host {
                virtual_table: Some(vtab()),
                function_constraint: Some(result.clone()),
                ..Host::default()
            };
            with_analyzer(&mut host, |analyzer| {
                let mut column = col(12, 0);
                column.detail = ExprDetail::Table(Some(VIRTUAL));
                let mut expr = with_args(TK_FUNCTION, [column, integer(4)]);
                expr.literal = ExprLiteral::Token(b"CuStOm".as_slice().into());
                let got = analyze(analyzer, &sources(&[12]), &expr);
                match result {
                    Ok(1) => assert_eq!(got.unwrap().terms.len(), 1),
                    Ok(300) => {
                        let clause = got.unwrap();
                        let child = &clause.terms[1];
                        assert_eq!(
                            (child.operator, child.match_op, child.parent),
                            (WO_AUX, 44, Some(0))
                        );
                    }
                    Err(error) => assert_eq!(got.unwrap_err(), error),
                    _ => unreachable!(),
                }
            });
        }
    }

    #[test]
    fn vtab_limit_tracks_constants_registers_and_ordering_restrictions() {
        let mut host = Host {
            virtual_table: Some(vtab()),
            ..Host::default()
        };
        with_analyzer(&mut host, |analyzer| {
            let mut from = sources(&[7]);
            from.0[0].table = Some(VIRTUAL);
            from.0[0].arguments =
                SourceArguments::TableFunction(ExprList(vec![list_item(integer(3))]));
            let mut clause = where_clause_init();
            analyzer
                .where_tab_func_args(&mut from.0[0], &mut clause)
                .unwrap();
            let mut masks = WhereMaskSet::from_sources(&from).unwrap();
            analyzer
                .where_expr_analyze(&from, &mut masks, &mut clause)
                .unwrap();
            let term = &clause.terms[0];
            assert_eq!(
                (term.operator, term.left_column(), from.0[0].col_used),
                (WO_EQ, Some(0), 1)
            );
            assert_eq!(opcode(right(&term.expr).unwrap()), TK_UPLUS);
            let mut query = Select {
                source: from,
                limit: Some(pair(
                    TK_LIMIT,
                    integer(5),
                    pair(TK_PLUS, integer(2), integer(3)),
                )),
                limit_register: Some(Register(4)),
                offset_register: Some(Register(5)),
                order_by: ExprList(vec![list_item(col(7, 0))]),
                ..Select::default()
            };
            query.order_by.0[0].sort_flags = SortFlags::BIG_NULL;
            analyzer.where_add_limit(&mut clause, &query).unwrap();
            assert_eq!(clause.terms.len(), 1);
            query.order_by.0[0].sort_flags = SortFlags::DESC;
            analyzer.where_add_limit(&mut clause, &query).unwrap();
            let (offset, limit) = (&clause.terms[1], &clause.terms[2]);
            assert_eq!(
                (offset.match_op, limit.match_op),
                (INDEX_CONSTRAINT_OFFSET, INDEX_CONSTRAINT_LIMIT)
            );
            assert_eq!(right(&offset.expr).unwrap().op, ExprOp::Register);
            assert_eq!(right(&offset.expr).unwrap().table_or_register, 5);
            assert!(matches!(
                right(&limit.expr).unwrap().literal,
                ExprLiteral::Integer(5)
            ));
        });
    }
}
