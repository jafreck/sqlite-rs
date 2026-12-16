//! Compound SELECT, recursive queues, and expression rewrites for flattening.

use std::{mem, num::NonZeroU32, sync::Arc};

use core::global::SQLITE3_STR_BINARY;
use core::sqliteint::{
    Affinity, AuthorizerDecision, Bitmask, CompoundOp, CursorId, DbError, DbResult, Expr,
    ExprArguments, ExprDetail, ExprFlags, ExprList, ExprListItem, ExprListRef, ExprLiteral, ExprOp,
    ExprOrigin, KeyCollation, KeyInfo, OnClauseKind, Optimization, Parse, Pc, Register, ResultCode,
    Select, SelectDest, SelectDestKind, SelectFlags, SourceArguments, SourceBinding, SrcList, Table,
    WalkControl, Walker, OPFLAG_APPEND, OPFLAG_PERMUTE,
};
use core::util::{log_est, log_est_add};
use syntax::parse::{
    TK_AGG_FUNCTION, TK_COLLATE, TK_COLUMN, TK_IF_NULL_ROW, TK_INTEGER, TK_NULL, TK_TRUEFALSE,
};
use vm::{Instruction, Label, Opcode, Operand, P4};
use Operand::{Address, Cursor, Int, Label as Target, Register as Reg};

use super::emit::{select_with_stream_parent, sqlite3_select, SelectEmission, SelectEmitServices};
use super::output::{
    code_offset, compute_limit_registers, key_info_alloc, multi_select_coll_seq, select_dest_init,
    select_inner_loop, select_op_name, set_join_expr, SelectLoop,
};
use crate::auth::auth_check;
use crate::expr::analysis_subqueries::{expr_is_integer, expr_truth_value, vector_error_msg};
use crate::expr::ast_affinity::{expr_int32, expr_is_vector, expr_list_append, with_expr_collation};
use crate::expr::emit::ExprEmitServices;
use crate::expr::matching_aggregates::{get_temp_range, release_temp_range};
use crate::resolve::expr_col_used;
use crate::spine::CompileContext;
use crate::walker::{select_walk_noop, walk_select};
use crate::wherecode::WhereLowerer;
use crate::window::WindowAst;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const ZERO: Operand = Int(0);
const ONE: NonZeroU32 = NonZeroU32::MIN;
const COLUMN_LIMIT: usize = 2;
const SQLITE_RECURSIVE: i32 = 33;
const JOIN_ORIGIN: ExprFlags = ExprFlags::OUTER_ON.union(ExprFlags::INNER_ON);

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn count(n: usize) -> DbResult<i32> {
    i32::try_from(n).map_err(|_| DbError::new(ResultCode::TOOBIG, "too many compound SELECT terms"))
}

fn register_at(first: Register, field: usize) -> DbResult<Register> {
    first
        .0
        .checked_add(count(field)? as u32)
        .filter(|&reg| reg <= i32::MAX as u32)
        .map(Register)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "compound SELECT register out of range"))
}

fn emit(
    ctx: &mut Context<'_, '_, '_>,
    opcode: Opcode,
    [p1, p2, p3]: [Operand; 3],
    p4: P4,
    p5: u16,
) -> DbResult<Pc> {
    ctx.with_vdbe(|vdbe| {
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

fn op(ctx: &mut Context<'_, '_, '_>, opcode: Opcode, args: [Operand; 3]) -> DbResult<Pc> {
    emit(ctx, opcode, args, P4::None, 0)
}

fn label(ctx: &mut Context<'_, '_, '_>) -> DbResult<Label> {
    ctx.with_vdbe(|vdbe| vdbe.new_label())
}

fn here(ctx: &mut Context<'_, '_, '_>) -> DbResult<Pc> {
    ctx.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))
}

fn goto(ctx: &mut Context<'_, '_, '_>, target: Operand) -> DbResult<()> {
    ctx.with_vdbe(|vdbe| vdbe.code().emit_goto(target).map(|_| ()))
}

fn explain(ctx: &mut Context<'_, '_, '_>, push: bool, detail: &[u8]) -> DbResult<()> {
    if ctx.explain_mode() == 2 {
        ctx.with_vdbe(|vdbe| vdbe.explain(push, false, Arc::from(detail)))?;
    }
    Ok(())
}

fn explain_select<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    dest: &mut SelectDest,
    detail: &[u8],
) -> DbResult<SelectEmission> {
    let parent = ctx.explain_parent();
    explain(ctx, true, detail)?;
    let result = sqlite3_select(ctx, lowerer, select, dest);
    ctx.tail().explain_pc = parent;
    result
}

fn predecessors(select: &Select) -> impl Iterator<Item = &Select> {
    std::iter::successors(Some(select), |term| term.prior.as_deref())
}

pub(crate) fn sqlite3_select_wrong_num_terms_error(select: &Select) -> DbError {
    if select.flags.contains(SelectFlags::VALUES) {
        DbError::new(
            ResultCode::ERROR,
            "all VALUES must have the same number of terms",
        )
    } else {
        let name = match select.compound_op {
            Some(CompoundOp::Union) => "UNION",
            Some(CompoundOp::UnionAll) => "UNION ALL",
            Some(CompoundOp::Except) => "EXCEPT",
            Some(CompoundOp::Intersect) => "INTERSECT",
            None => "SELECT",
        };
        DbError::new(ResultCode::ERROR, format!("SELECTs to the left and right of {name} do not have the same number of result columns"))
    }
}

fn validate_widths(select: &Select) -> DbResult<()> {
    for arm in predecessors(select) {
        if arm
            .prior
            .as_ref()
            .is_some_and(|left| arm.result.0.len() != left.result.0.len())
        {
            return Err(sqlite3_select_wrong_num_terms_error(arm));
        }
    }
    Ok(())
}

fn has_anchor(select: &Select) -> bool {
    predecessors(select).any(|arm| !arm.flags.contains(SelectFlags::RECURSIVE))
}

fn select_is_union_all(select: &Select) -> bool {
    predecessors(select)
        .take_while(|arm| arm.prior.is_some())
        .all(|arm| arm.compound_op == Some(CompoundOp::UnionAll))
}

fn select_is_union_and_union_all(select: &Select) -> bool {
    predecessors(select)
        .skip(1)
        .take_while(|arm| arm.prior.is_some())
        .skip_while(|arm| arm.compound_op == Some(CompoundOp::Union))
        .all(|arm| arm.compound_op == Some(CompoundOp::UnionAll))
}

fn limit_one(select: &Select) -> DbResult<bool> {
    let Some(limit) = &select.limit else {
        return Ok(false);
    };
    Ok(limit.right.is_none()
        && expr_is_integer(
            limit
                .left
                .as_deref()
                .ok_or_else(|| internal("LIMIT has no value"))?,
            None,
            false,
        )? == Some(1))
}

fn union_with_limit_one(disabled: u64, select: &Select) -> DbResult<bool> {
    Ok(select.compound_op == Some(CompoundOp::Union)
        && Optimization::UnionLimit.enabled(disabled)
        && limit_one(select)?)
}

fn result_column(item: &ExprListItem, width: usize) -> DbResult<usize> {
    match item.reference {
        ExprListRef::OrderBy { result_column, .. }
            if result_column != 0 && usize::from(result_column) <= width =>
        {
            Ok(usize::from(result_column) - 1)
        }
        _ => Err(internal("unresolved compound ORDER BY")),
    }
}

fn add_order_column(order: &mut ExprList, column: usize) -> DbResult<()> {
    let column = u16::try_from(column + 1)
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many compound SELECT columns"))?;
    expr_list_append(order, expr_int32(i32::from(column))?)?;
    order
        .0
        .last_mut()
        .expect("appended ORDER BY term")
        .reference = ExprListRef::OrderBy {
        result_column: column,
        alias: 0,
    };
    Ok(())
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy.into_boxed_slice())
}

fn add_collation(ctx: &mut Context<'_, '_, '_>, expr: Expr, name: &[u8]) -> DbResult<Expr> {
    ctx.with_collations(|parse, host| host.expr_add_collate_string(parse, expr, name))
}

// ORDER BY is temporarily owned by the caller while the original compound
// remains intact for left-to-right result collation lookup.
fn multi_select_by_merge_key_info(
    ctx: &mut Context<'_, '_, '_>,
    select: &Select,
    order: &mut ExprList,
    extra_keys: usize,
) -> DbResult<KeyInfo> {
    let mut key = key_info_alloc(ctx.connection().encoding, order.0.len() + extra_keys, 1)?;
    if let KeyInfo::Index { fields, .. } = &mut key {
        for (field, term) in fields.iter_mut().zip(&mut order.0) {
            let i = result_column(term, select.result.0.len())?;
            let name = if term.expr.flags.contains(ExprFlags::COLLATE) {
                ctx.with_collations(|parse, host| {
                    host.expr_coll_seq(parse, &term.expr)?
                        .map(|seq| copy_bytes(seq.name))
                        .transpose()
                })?
            } else {
                let name = match multi_select_coll_seq(ctx, select, i)? {
                    Some(name) => name,
                    None => copy_bytes(SQLITE3_STR_BINARY)?,
                };
                let expr = mem::replace(
                    &mut term.expr,
                    Expr::new(ExprOp::Token(TK_NULL), ExprOrigin::Offset(0)),
                );
                term.expr = add_collation(ctx, expr, &name)?;
                Some(name)
            };
            if let Some(name) = name {
                field.collation = KeyCollation::Named(name);
            }
            field.sort = term.sort_flags;
        }
    }
    Ok(key)
}

fn multi_select_values<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
    dest: &mut SelectDest,
) -> DbResult<bool> {
    if !select.order_by.0.is_empty() {
        return Ok(false);
    }
    let mut n = 0;
    for term in predecessors(select) {
        if !term.window_exprs.is_empty()
            || !term.flags.contains(SelectFlags::VALUES)
            || (term.prior.is_some() && term.compound_op != Some(CompoundOp::UnionAll))
        {
            return Ok(false);
        }
        n += 1;
    }
    let first_only =
        select.limit_register.is_none() && select.offset_register.is_none() && limit_one(select)?;
    let rows = if first_only { 1 } else { n };
    explain(
        ctx,
        false,
        format!(
            "SCAN {rows} CONSTANT ROW{}",
            if rows == 1 { "" } else { "S" }
        )
        .as_bytes(),
    )?;
    let end = label(ctx)?;
    if !first_only {
        select.row_estimate = n as _;
        compute_limit_registers(ctx, services, select, Target(end))?;
    }
    emit_values_rows(ctx, services, select, dest, end, first_only)?;
    ctx.resolve_label(end)?;
    Ok(true)
}

fn emit_values_rows(
    ctx: &mut Context<'_, '_, '_>,
    services: &mut dyn ExprEmitServices,
    select: &mut Select,
    dest: &mut SelectDest,
    end: Label,
    first_only: bool,
) -> DbResult<()> {
    let limits = (select.limit_register, select.offset_register);
    // Reverse the owned left chain twice rather than recursing once per row.
    // In the scalar case, only the leftmost row is evaluated.
    let mut reversed = None;
    let mut next = select.prior.take();
    while let Some(mut term) = next {
        next = term.prior.take();
        term.prior = reversed;
        reversed = Some(term);
    }
    let mut result = Ok(());
    let mut restored = None;
    let mut first = true;
    while let Some(mut term) = reversed {
        reversed = term.prior.take();
        if (!first_only || first) && result.is_ok() {
            let next = label(ctx);
            let old = (term.limit_register, term.offset_register);
            (term.limit_register, term.offset_register) = limits;
            result = next.and_then(|next| {
                select_inner_loop(
                    ctx,
                    services,
                    &mut term,
                    dest,
                    SelectLoop {
                        source: None,
                        sort: None,
                        distinct: None,
                        next: Target(next),
                        end: Target(end),
                    },
                )?;
                ctx.resolve_label(next)
            });
            (term.limit_register, term.offset_register) = old;
        }
        if !first_only {
            term.row_estimate = select.row_estimate;
        }
        first = false;
        term.prior = restored;
        restored = Some(term);
    }
    select.prior = restored;
    result?;
    if !first_only || first {
        let next = label(ctx)?;
        select_inner_loop(
            ctx,
            services,
            select,
            dest,
            SelectLoop {
                source: None,
                sort: None,
                distinct: None,
                next: Target(next),
                end: Target(end),
            },
        )?;
        ctx.resolve_label(next)?;
    }
    Ok(())
}

pub(super) fn multi_select<S: SelectEmitServices>(
    lowerer: &mut WhereLowerer<S>,
    ctx: &mut Context<'_, '_, '_>,
    select: &mut Select,
    dest: &mut SelectDest,
    stream_parent: &mut Option<Pc>,
) -> DbResult<SelectEmission> {
    validate_widths(select)?;
    let kind = dest.kind;
    if kind == SelectDestKind::EphemeralTable {
        op(
            ctx,
            Opcode::OpenEphemeral,
            [
                Cursor(Int(dest.parameter).as_cursor()?),
                Int(count(select.result.0.len())?),
                ZERO,
            ],
        )?;
        dest.kind = SelectDestKind::Table;
    }
    let result = (|| {
        if select.flags.contains(SelectFlags::MULTI_VALUE)
            && multi_select_values(ctx, &mut lowerer.0, select, dest)?
        {
            return Ok(SelectEmission::Emitted);
        }
        if select.flags.contains(SelectFlags::RECURSIVE) && has_anchor(select) {
            return generate_with_recursive_query(ctx, lowerer, select, dest);
        }
        if !select.order_by.0.is_empty() {
            multi_select_by_merge(ctx, lowerer, select, dest)?;
            return Ok(SelectEmission::Emitted);
        }
        if !select_is_union_all(select)
            && !(union_with_limit_one(ctx.connection().disabled_optimizations, select)?
                && select_is_union_and_union_all(select))
        {
            add_order_column(&mut select.order_by, 0)?;
            multi_select_by_merge(ctx, lowerer, select, dest)?;
            return Ok(SelectEmission::Emitted);
        }
        stream_compound(ctx, lowerer, select, dest, stream_parent)
    })();
    dest.kind = kind;
    result.map(|emission| {
        // The compound already opened this destination, even if it stays empty.
        if kind == SelectDestKind::EphemeralTable && emission == SelectEmission::Ignored {
            SelectEmission::Emitted
        } else {
            emission
        }
    })
}

fn stream_compound<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    dest: &mut SelectDest,
    stream_parent: &mut Option<Pc>,
) -> DbResult<SelectEmission> {
    let mut left = select
        .prior
        .take()
        .ok_or_else(|| internal("missing compound SELECT arm"))?;
    let parent = ctx.explain_parent();
    let result = (|| {
        let end = label(ctx)?;
        if left.prior.is_none() {
            explain(ctx, true, b"COMPOUND QUERY")?;
            // Attached streaming prefixes share this EQP parent with later arms.
            *stream_parent = ctx.explain_parent();
            explain(ctx, true, b"LEFT-MOST SUBQUERY")?;
        }
        left.limit_register = select.limit_register;
        left.offset_register = select.offset_register;
        left.limit = select
            .limit
            .as_ref()
            .map(|limit| ExprEmitServices::duplicate_expr(&mut lowerer.0, limit))
            .transpose()?;
        let left_result = select_with_stream_parent(ctx, lowerer, &mut left, dest, stream_parent);
        left.limit = None;
        let left_result = left_result?;
        if left_result != SelectEmission::Emitted {
            ctx.resolve_label(end)?;
            return Ok(left_result);
        }
        select.limit_register = left.limit_register;
        select.offset_register = left.offset_register;
        if let Some(limit) = select.limit_register {
            op(ctx, Opcode::IfNot, [Reg(limit), Target(end), ZERO])?;
            if let Some(offset) = select.offset_register {
                op(
                    ctx,
                    Opcode::OffsetLimit,
                    [Reg(limit), Reg(register_at(offset, 1)?), Reg(offset)],
                )?;
            }
        }
        ctx.tail().explain_pc = stream_parent.or(parent);
        let right = explain_select(ctx, lowerer, select, dest, b"UNION ALL")?;
        select.row_estimate = log_est_add(select.row_estimate, left.row_estimate);
        if let Some(value) = select
            .limit
            .as_ref()
            .and_then(|limit| limit.left.as_deref())
        {
            if let Some(n) = expr_is_integer(value, Some(ctx), false)?.filter(|&n| n > 0) {
                select.row_estimate = select.row_estimate.min(log_est(n as u64));
            }
        }
        ctx.resolve_label(end)?;
        Ok(if right == SelectEmission::Emitted {
            SelectEmission::Emitted
        } else {
            SelectEmission::Stopped
        })
    })();
    ctx.tail().explain_pc = parent;
    select.prior = Some(left);
    result
}

fn bind_order<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
) -> DbResult<()> {
    if ctx.tail().mode.in_rename_object() {
        return Ok(());
    }
    if select.order_by.0.len() > ctx.connection().limits[COLUMN_LIMIT] as usize {
        return Err(DbError::new(
            ResultCode::ERROR,
            "too many terms in ORDER BY clause",
        ));
    }
    for term in &mut select.order_by.0 {
        let i = result_column(term, select.result.0.len())?;
        if term.expr.aggregate.is_some() {
            continue;
        }
        let expr = ExprEmitServices::duplicate_expr(services, &select.result.0[i].expr)?;
        term.expr = if term.expr.op == ExprOp::Token(TK_COLLATE) {
            let ExprLiteral::Token(name) = &term.expr.literal else {
                return Err(internal("missing compound ORDER BY collation name"));
            };
            add_collation(ctx, expr, name)?
        } else {
            expr
        };
    }
    Ok(())
}

fn merge_split(select: &Select, op: CompoundOp, disabled: u64) -> usize {
    if !matches!(op, CompoundOp::Union | CompoundOp::UnionAll)
        || Optimization::BalancedMerge.disabled(disabled)
    {
        return 0;
    }
    let n = predecessors(select)
        .take_while(|term| term.prior.is_some() && term.compound_op == Some(op))
        .count()
        + 1;
    if n <= 3 {
        0
    } else {
        (n - 1) / 2
    }
}

fn term_mut(mut select: &mut Select, distance: usize) -> DbResult<&mut Select> {
    for _ in 0..distance {
        select = select
            .prior
            .as_deref_mut()
            .ok_or_else(|| internal("invalid SELECT arm index"))?;
    }
    Ok(select)
}

struct MergeKeys {
    order: Arc<KeyInfo>,
    permutation: Option<Arc<[u32]>>,
    width: i32,
    distinct: Option<PreviousRow>,
}

struct PreviousRow {
    flag: Register,
    key: Arc<KeyInfo>,
}

fn prepare_merge_keys(
    ctx: &mut Context<'_, '_, '_>,
    select: &Select,
    order: &mut ExprList,
    operator: CompoundOp,
) -> DbResult<MergeKeys> {
    let columns = select.result.0.len();
    if !select_is_union_all(select) {
        let mut used = Vec::new();
        used.try_reserve_exact(columns)?;
        used.resize(columns, false);
        for term in &order.0 {
            used[result_column(term, columns)?] = true;
        }
        for (i, used) in used.into_iter().enumerate() {
            if !used {
                add_order_column(order, i)?;
            }
        }
    }
    let key = multi_select_by_merge_key_info(ctx, select, order, 1)?;
    let mut offsets = Vec::new();
    let width = count(order.0.len())?;
    offsets.try_reserve_exact(order.0.len() + 1)?;
    offsets.push(width as u32);
    let mut identity = true;
    for (i, term) in order.0.iter().enumerate() {
        let column = result_column(term, columns)?;
        offsets.push(column as u32);
        identity &= i == column;
    }
    let distinct = if operator == CompoundOp::UnionAll {
        None
    } else {
        let flag = ctx.alloc_registers(NonZeroU32::new(count(columns + 1)? as u32).unwrap())?;
        op(ctx, Opcode::Integer, [ZERO, Reg(flag), ZERO])?;
        let mut dup = key_info_alloc(ctx.connection().encoding, columns, 1)?;
        if let (KeyInfo::Index { fields: dest, .. }, KeyInfo::Index { fields: src, .. }) =
            (&mut dup, &key)
        {
            // The enclosing compound or an explicit ORDER BY can have supplied
            // these collations; do not derive them again from the result arms.
            for (&column, field) in offsets[1..].iter().zip(src) {
                dest[column as usize].collation = match &field.collation {
                    KeyCollation::Named(name) => KeyCollation::Named(copy_bytes(name)?),
                    KeyCollation::IntrinsicBinary => KeyCollation::IntrinsicBinary,
                };
            }
        }
        Some(PreviousRow {
            flag,
            key: Arc::new(dup),
        })
    };
    Ok(MergeKeys {
        order: Arc::new(key),
        permutation: (!identity).then(|| Arc::from(offsets)),
        width,
        distinct,
    })
}

fn multi_select_by_merge<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    dest: &mut SelectDest,
) -> DbResult<()> {
    let operator = select
        .compound_op
        .ok_or_else(|| internal("missing compound SELECT operator"))?;
    let disabled = ctx.connection().disabled_optimizations;
    let split = merge_split(select, operator, disabled);
    let mut order = mem::take(&mut select.order_by);
    let keys = prepare_merge_keys(ctx, select, &mut order, operator);
    select.order_by = order;
    let keys = keys?;
    let mut left = term_mut(select, split)?
        .prior
        .take()
        .ok_or_else(|| internal("missing left merge arm"))?;
    let parent = ctx.explain_parent();
    let result = (|| {
        left.order_by = WindowAst::duplicate_list(&mut lowerer.0, &select.order_by)?;
        bind_order(ctx, &mut lowerer.0, &mut left)?;
        bind_order(ctx, &mut lowerer.0, select)?;
        let end = label(ctx)?;
        compute_limit_registers(ctx, &mut lowerer.0, select, Target(end))?;
        let mut arm_limit = [None; 2];
        if let Some(limit) = select.limit_register {
            if operator == CompoundOp::UnionAll || union_with_limit_one(disabled, select)? {
                let first = ctx.alloc_registers(NonZeroU32::new(2).unwrap())?;
                let second = register_at(first, 1)?;
                let input = select
                    .offset_register
                    .map(|reg| register_at(reg, 1))
                    .transpose()?
                    .unwrap_or(limit);
                op(ctx, Opcode::Copy, [Reg(input), Reg(first), ZERO])?;
                op(ctx, Opcode::Copy, [Reg(first), Reg(second), ZERO])?;
                arm_limit = [Some(first), Some(second)];
            }
        }

        let addresses = ctx.alloc_registers(NonZeroU32::new(4).unwrap())?;
        let left_co = addresses;
        let right_co = register_at(addresses, 1)?;
        let left_out = register_at(addresses, 2)?;
        let right_out = register_at(addresses, 3)?;
        let mut a = select_dest_init(SelectDestKind::Coroutine, Reg(left_co).as_i32()?);
        let mut b = select_dest_init(SelectDestKind::Coroutine, Reg(right_co).as_i32()?);
        let mut detail = Vec::new();
        let name = select_op_name(operator);
        detail.try_reserve_exact(8 + name.len())?;
        detail.extend_from_slice(b"MERGE (");
        detail.extend_from_slice(name);
        detail.push(b')');
        explain(ctx, true, &detail)?;

        left.limit_register = arm_limit[0];
        let start_b = label(ctx)?;
        arm_coroutine(ctx, lowerer, &mut left, &mut a, left_co, start_b, b"LEFT")?;
        ctx.resolve_label(start_b)?;

        let init = label(ctx)?;
        let saved = (
            select.limit.take(),
            select.limit_register,
            select.offset_register,
        );
        select.limit_register = arm_limit[1];
        select.offset_register = None;
        let right = arm_coroutine(ctx, lowerer, select, &mut b, right_co, init, b"RIGHT");
        (select.limit, select.limit_register, select.offset_register) = saved;
        right?;

        let regs = OutputLoop {
            end: Target(end),
            limit: select.limit_register,
            offset: select.offset_register,
            distinct: keys.distinct.as_ref(),
        };
        let out_a = generate_output_subroutine(ctx, &a, dest, left_out, &regs)?;
        let output_b = matches!(operator, CompoundOp::UnionAll | CompoundOp::Union);
        let out_b = if output_b {
            Some(generate_output_subroutine(ctx, &b, dest, right_out, &regs)?)
        } else {
            None
        };
        let a = MergeArm {
            coroutine: left_co,
            first: coroutine_row(&a)?.0,
            ret: left_out,
            output: Some(out_a),
        };
        let b = MergeArm {
            coroutine: right_co,
            first: coroutine_row(&b)?.0,
            ret: right_out,
            output: out_b,
        };
        emit_merge_loop(ctx, operator, a, b, &keys, init, Target(end))?;
        if output_b {
            select.row_estimate = log_est_add(select.row_estimate, left.row_estimate);
        } else if operator == CompoundOp::Intersect {
            select.row_estimate = select.row_estimate.min(left.row_estimate);
        }
        ctx.resolve_label(end)
    })();
    ctx.tail().explain_pc = parent;
    left.order_by = ExprList::default();
    term_mut(select, split)?.prior = Some(left);
    result
}

fn arm_coroutine<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    arm: &mut Select,
    dest: &mut SelectDest,
    register: Register,
    skip: Label,
    detail: &[u8],
) -> DbResult<()> {
    let entry = label(ctx)?;
    op(
        ctx,
        Opcode::InitCoroutine,
        [Reg(register), Target(skip), Target(entry)],
    )?;
    ctx.resolve_label(entry)?;
    explain_select(ctx, lowerer, arm, dest, detail)?;
    // An authorizer IGNORE can produce an empty coroutine without any result code.
    if dest.first_register.is_none() {
        let n = NonZeroU32::new(count(arm.result.0.len())? as u32)
            .ok_or_else(|| internal("empty compound result"))?;
        dest.first_register = Some(ctx.alloc_registers(n)?);
        dest.registers = n.get();
    }
    ctx.with_vdbe(|vdbe| vdbe.end_coroutine(register))?;
    Ok(())
}

fn coroutine_row(dest: &SelectDest) -> DbResult<(Register, i32)> {
    let width = i32::try_from(dest.registers).map_err(|_| internal("invalid coroutine width"))?;
    let first = dest
        .first_register
        .filter(|_| width > 0)
        .ok_or_else(|| internal("missing coroutine result registers"))?;
    Ok((first, width))
}

#[derive(Clone, Copy)]
struct MergeArm {
    coroutine: Register,
    first: Register,
    ret: Register,
    output: Option<Pc>,
}

impl MergeArm {
    fn send(self, ctx: &mut Context<'_, '_, '_>) -> DbResult<()> {
        let entry = self
            .output
            .ok_or_else(|| internal("missing merge output subroutine"))?;
        op(ctx, Opcode::Gosub, [Reg(self.ret), Address(entry), ZERO]).map(|_| ())
    }
    fn next(self, ctx: &mut Context<'_, '_, '_>, exhausted: Operand) -> DbResult<()> {
        op(ctx, Opcode::Yield, [Reg(self.coroutine), exhausted, ZERO]).map(|_| ())
    }
}

fn emit_merge_loop(
    ctx: &mut Context<'_, '_, '_>,
    operator: CompoundOp,
    a: MergeArm,
    b: MergeArm,
    keys: &MergeKeys,
    init: Label,
    end: Operand,
) -> DbResult<()> {
    let (eof_a, empty_a) = if b.output.is_some() {
        let loop_ = Address(here(ctx)?);
        b.send(ctx)?;
        let empty = Address(here(ctx)?);
        b.next(ctx, end)?;
        goto(ctx, loop_)?;
        (loop_, empty)
    } else {
        (end, end)
    };
    let eof_b = if operator == CompoundOp::Intersect {
        end
    } else {
        let loop_ = Address(here(ctx)?);
        a.send(ctx)?;
        a.next(ctx, end)?;
        goto(ctx, loop_)?;
        loop_
    };
    let compare = label(ctx)?;
    let send_a = Address(here(ctx)?);
    a.send(ctx)?;
    let next_a = Address(here(ctx)?);
    a.next(ctx, eof_a)?;
    goto(ctx, Target(compare))?;
    let (less, equal) = match operator {
        CompoundOp::UnionAll => (send_a, send_a),
        CompoundOp::Union | CompoundOp::Except => (send_a, next_a),
        CompoundOp::Intersect => (next_a, send_a),
    };
    let send_b = if b.output.is_some() {
        let start = Address(here(ctx)?);
        b.send(ctx)?;
        b.next(ctx, eof_b)?;
        goto(ctx, Target(compare))?;
        Some(start)
    } else {
        None
    };

    ctx.resolve_label(init)?;
    a.next(ctx, empty_a)?;
    let next_b = Address(here(ctx)?);
    b.next(ctx, eof_b)?;
    ctx.resolve_label(compare)?;
    if let Some(offsets) = &keys.permutation {
        emit(
            ctx,
            Opcode::Permutation,
            [ZERO; 3],
            P4::IntArray(Arc::clone(offsets)),
            0,
        )?;
    }
    emit(
        ctx,
        Opcode::Compare,
        [Reg(a.first), Reg(b.first), Int(keys.width)],
        P4::KeyInfo(Arc::clone(&keys.order)),
        if keys.permutation.is_some() {
            u16::from(OPFLAG_PERMUTE)
        } else {
            0
        },
    )?;
    op(ctx, Opcode::Jump, [less, equal, send_b.unwrap_or(next_b)])?;
    Ok(())
}

struct OutputLoop<'a> {
    end: Operand,
    limit: Option<Register>,
    offset: Option<Register>,
    distinct: Option<&'a PreviousRow>,
}

fn generate_output_subroutine(
    ctx: &mut Context<'_, '_, '_>,
    input: &SelectDest,
    dest: &mut SelectDest,
    return_register: Register,
    loop_: &OutputLoop<'_>,
) -> DbResult<Pc> {
    let start = here(ctx)?;
    let (row, width) = coroutine_row(input)?;
    let next = label(ctx)?;
    if let Some(previous) = loop_.distinct {
        let save = label(ctx)?;
        let saved = register_at(previous.flag, 1)?;
        op(ctx, Opcode::IfNot, [Reg(previous.flag), Target(save), ZERO])?;
        emit(
            ctx,
            Opcode::Compare,
            [Reg(row), Reg(saved), Int(width)],
            P4::KeyInfo(Arc::clone(&previous.key)),
            0,
        )?;
        op(
            ctx,
            Opcode::Jump,
            [Target(save), Target(next), Target(save)],
        )?;
        ctx.resolve_label(save)?;
        op(ctx, Opcode::Copy, [Reg(row), Reg(saved), Int(width - 1)])?;
        op(ctx, Opcode::Integer, [Int(1), Reg(previous.flag), ZERO])?;
    }
    code_offset(ctx, loop_.offset, Target(next))?;
    output_row(ctx, dest, row, width, loop_.end)?;
    if let Some(limit) = loop_.limit {
        op(ctx, Opcode::DecrJumpZero, [Reg(limit), loop_.end, ZERO])?;
    }
    ctx.resolve_label(next)?;
    op(ctx, Opcode::Return, [Reg(return_register), ZERO, ZERO])?;
    Ok(start)
}

fn temp_range(ctx: &mut Context<'_, '_, '_>, width: u32) -> DbResult<Register> {
    ctx.with_parse(|parse| get_temp_range(parse, width))
}

fn release_range(ctx: &mut Context<'_, '_, '_>, reg: Register, width: u32) -> DbResult<()> {
    ctx.with_parse(|parse| {
        release_temp_range(parse, reg, width);
        Ok(())
    })
}

fn adjacent_cursor(cursor: CursorId) -> DbResult<Operand> {
    cursor
        .0
        .checked_add(1)
        .map(|n| Cursor(CursorId(n)))
        .ok_or_else(|| internal("queue cursor overflow"))
}

fn output_row(
    ctx: &mut Context<'_, '_, '_>,
    dest: &mut SelectDest,
    row: Register,
    width: i32,
    end: Operand,
) -> DbResult<()> {
    use SelectDestKind::*;
    match dest.kind {
        Fifo | DistinctFifo | Table | EphemeralTable => {
            let cursor = Int(dest.parameter).as_cursor()?;
            let tmp = temp_range(ctx, 2)?;
            let rowid = register_at(tmp, 1)?;
            op(ctx, Opcode::MakeRecord, [Reg(row), Int(width), Reg(tmp)])?;
            if dest.kind == DistinctFifo {
                emit(
                    ctx,
                    Opcode::IdxInsert,
                    [adjacent_cursor(cursor)?, Reg(tmp), Reg(row)],
                    P4::Int32(width),
                    0,
                )?;
            }
            op(ctx, Opcode::NewRowid, [Cursor(cursor), Reg(rowid), ZERO])?;
            emit(
                ctx,
                Opcode::Insert,
                [Cursor(cursor), Reg(tmp), Reg(rowid)],
                P4::None,
                u16::from(OPFLAG_APPEND),
            )?;
            release_range(ctx, tmp, 2)?;
        }
        Exists => {
            op(
                ctx,
                Opcode::Integer,
                [Int(1), Reg(Int(dest.parameter).as_register()?), ZERO],
            )?;
        }
        Discard => {}
        Output => {
            op(ctx, Opcode::ResultRow, [Reg(row), Int(width), ZERO])?;
        }
        Memory | Coroutine => {
            let target = if dest.kind == Memory {
                Int(dest.parameter).as_register()?
            } else if let Some(reg) = dest.first_register {
                reg
            } else {
                let first = ctx.alloc_registers(NonZeroU32::new(width as u32).unwrap())?;
                dest.first_register = Some(first);
                dest.registers = width as u32;
                first
            };
            if row != target {
                op(ctx, Opcode::Move, [Reg(row), Reg(target), Int(width)])?;
            }
            if dest.kind == Coroutine {
                op(
                    ctx,
                    Opcode::Yield,
                    [Reg(Int(dest.parameter).as_register()?), ZERO, ZERO],
                )?;
            }
        }
        Queue | DistinctQueue => output_queue_row(ctx, dest, row, width)?,
        Set => {
            if dest.affinities.len() != width as usize {
                return Err(internal(
                    "compound SELECT set affinity count does not match row",
                ));
            }
            let record = temp_range(ctx, 1)?;
            emit(
                ctx,
                Opcode::MakeRecord,
                [Reg(row), Int(width), Reg(record)],
                P4::Affinities(Arc::from(dest.affinities.as_slice())),
                0,
            )?;
            emit(
                ctx,
                Opcode::IdxInsert,
                [
                    Cursor(Int(dest.parameter).as_cursor()?),
                    Reg(record),
                    Reg(row),
                ],
                P4::Int32(width),
                0,
            )?;
            if dest.second_parameter > 0 {
                emit(
                    ctx,
                    Opcode::FilterAdd,
                    [
                        Reg(Int(dest.second_parameter).as_register()?),
                        ZERO,
                        Reg(row),
                    ],
                    P4::Int32(width),
                    0,
                )?;
                explain(ctx, false, b"CREATE BLOOM FILTER")?;
            }
            release_range(ctx, record, 1)?;
        }
        UpdateFrom => {
            let cursor = Cursor(Int(dest.parameter).as_cursor()?);
            let record = temp_range(ctx, 1)?;
            op(ctx, Opcode::IsNull, [Reg(row), end, ZERO])?;
            if dest.second_parameter < 0 {
                op(
                    ctx,
                    Opcode::MakeRecord,
                    [Reg(register_at(row, 1)?), Int(width - 1), Reg(record)],
                )?;
                op(ctx, Opcode::Insert, [cursor, Reg(record), Reg(row)])?;
            } else {
                op(ctx, Opcode::MakeRecord, [Reg(row), Int(width), Reg(record)])?;
                emit(
                    ctx,
                    Opcode::IdxInsert,
                    [cursor, Reg(record), Reg(row)],
                    P4::Int32(dest.second_parameter),
                    0,
                )?;
            }
            release_range(ctx, record, 1)?;
        }
    }
    Ok(())
}

fn output_queue_row(
    ctx: &mut Context<'_, '_, '_>,
    dest: &SelectDest,
    row: Register,
    width: i32,
) -> DbResult<()> {
    let cursor = Int(dest.parameter).as_cursor()?;
    let n = dest.queue_order.0.len();
    let span = count(n + 3)? as u32;
    let key = temp_range(ctx, span)?;
    let data = register_at(key, n + 1)?;
    let record = register_at(key, n + 2)?;
    op(ctx, Opcode::MakeRecord, [Reg(row), Int(width), Reg(data)])?;
    if dest.kind == SelectDestKind::DistinctQueue {
        op(
            ctx,
            Opcode::IdxInsert,
            [adjacent_cursor(cursor)?, Reg(data), ZERO],
        )?;
    }
    for (i, term) in dest.queue_order.0.iter().enumerate() {
        let field = result_column(term, width as usize)?;
        op(
            ctx,
            Opcode::SCopy,
            [
                Reg(register_at(row, field)?),
                Reg(register_at(key, i)?),
                ZERO,
            ],
        )?;
    }
    op(
        ctx,
        Opcode::Sequence,
        [Cursor(cursor), Reg(register_at(key, n)?), ZERO],
    )?;
    let fields = Int(count(n + 2)?);
    op(ctx, Opcode::MakeRecord, [Reg(key), fields, Reg(record)])?;
    emit(
        ctx,
        Opcode::IdxInsert,
        [Cursor(cursor), Reg(record), Reg(key)],
        P4::Int32(fields.as_i32()?),
        0,
    )?;
    release_range(ctx, key, span)
}

fn generate_with_recursive_query<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    dest: &mut SelectDest,
) -> DbResult<SelectEmission> {
    if !select.window_exprs.is_empty() {
        return Err(DbError::new(
            ResultCode::ERROR,
            "cannot use window functions in recursive queries",
        ));
    }
    match auth_check(ctx, SQLITE_RECURSIVE, None, None, None)? {
        AuthorizerDecision::Allow => {}
        AuthorizerDecision::Ignore => return Ok(SelectEmission::Ignored),
        AuthorizerDecision::Deny => {
            return ctx.with_parse(|parse| {
                Err(parse
                    .error
                    .clone()
                    .unwrap_or_else(|| DbError::new(ResultCode::AUTH, "not authorized")))
            });
        }
    }
    let end = label(ctx)?;
    select.row_estimate = 320;
    compute_limit_registers(ctx, &mut lowerer.0, select, Target(end))?;
    let saved_limit = (
        select.limit.take(),
        select.limit_register.take(),
        select.offset_register.take(),
    );
    let mut order = mem::take(&mut select.order_by);
    let result = (|| {
        let current = select
            .source
            .0
            .iter()
            .find(|src| src.recursive)
            .and_then(|src| src.cursor)
            .ok_or_else(|| internal("recursive SELECT has no current cursor"))?;
        let columns = select.result.0.len();
        let distinct = select.compound_op == Some(CompoundOp::Union);
        let sorted = !order.0.is_empty();
        let queue = ctx.alloc_cursors(NonZeroU32::new(if distinct { 2 } else { 1 }).unwrap())?;
        let kind = match (sorted, distinct) {
            (false, false) => SelectDestKind::Fifo,
            (false, true) => SelectDestKind::DistinctFifo,
            (true, false) => SelectDestKind::Queue,
            (true, true) => SelectDestKind::DistinctQueue,
        };
        let mut queue_dest = select_dest_init(kind, Cursor(queue).as_i32()?);
        let record = ctx.alloc_registers(ONE)?;
        op(
            ctx,
            Opcode::OpenPseudo,
            [Cursor(current), Reg(record), Int(count(columns)?)],
        )?;
        if sorted {
            let key = multi_select_by_merge_key_info(ctx, select, &mut order, 1)?;
            emit(
                ctx,
                Opcode::OpenEphemeral,
                [Cursor(queue), Int(count(order.0.len() + 2)?), ZERO],
                P4::KeyInfo(Arc::new(key)),
                0,
            )?;
            queue_dest.queue_order = WindowAst::duplicate_list(&mut lowerer.0, &order)?;
        } else {
            op(
                ctx,
                Opcode::OpenEphemeral,
                [Cursor(queue), Int(count(columns)?), ZERO],
            )?;
        }
        if distinct {
            let mut seen = key_info_alloc(ctx.connection().encoding, columns, 1)?;
            if let KeyInfo::Index { fields, .. } = &mut seen {
                for (i, field) in fields[..columns].iter_mut().enumerate() {
                    let name = match multi_select_coll_seq(ctx, select, i)? {
                        Some(name) => name,
                        None => copy_bytes(SQLITE3_STR_BINARY)?,
                    };
                    field.collation = KeyCollation::Named(name);
                }
            }
            emit(
                ctx,
                Opcode::OpenEphemeral,
                [adjacent_cursor(queue)?, Int(count(columns)?), ZERO],
                P4::KeyInfo(Arc::new(seen)),
                0,
            )?;
        }

        let operators = recursive_operators(select)?;
        let first_recursive = operators
            .len()
            .checked_sub(1)
            .ok_or_else(|| internal("missing recursive SELECT arm"))?;
        let mut anchor = term_mut(select, first_recursive)?
            .prior
            .take()
            .ok_or_else(|| internal("missing recursive SELECT anchor"))?;
        for i in 0..operators.len() {
            term_mut(select, i)?.compound_op = Some(CompoundOp::UnionAll);
        }
        let steps = (|| -> DbResult<SelectEmission> {
            if explain_select(ctx, lowerer, &mut anchor, &mut queue_dest, b"SETUP")?
                != SelectEmission::Emitted
            {
                return Ok(SelectEmission::Ignored);
            }
            let top = op(ctx, Opcode::Rewind, [Cursor(queue), Target(end), ZERO])?;
            op(ctx, Opcode::Stale, [Cursor(current), ZERO, ZERO])?;
            if sorted {
                op(
                    ctx,
                    Opcode::Column,
                    [Cursor(queue), Int(count(order.0.len() + 1)?), Reg(record)],
                )?;
            } else {
                op(ctx, Opcode::RowData, [Cursor(queue), Reg(record), ZERO])?;
            }
            op(ctx, Opcode::Delete, [Cursor(queue), ZERO, ZERO])?;
            let next = label(ctx)?;
            code_offset(ctx, saved_limit.2, Target(next))?;
            select_inner_loop(
                ctx,
                &mut lowerer.0,
                select,
                dest,
                SelectLoop {
                    source: Some(current),
                    sort: None,
                    distinct: None,
                    next: Target(next),
                    end: Target(end),
                },
            )?;
            if let Some(limit) = saved_limit.1 {
                op(ctx, Opcode::DecrJumpZero, [Reg(limit), Target(end), ZERO])?;
            }
            ctx.resolve_label(next)?;
            explain_select(ctx, lowerer, select, &mut queue_dest, b"RECURSIVE STEP")?;
            goto(ctx, Address(top))?;
            Ok(SelectEmission::Emitted)
        })();
        for (i, operator) in operators.into_iter().enumerate() {
            term_mut(select, i)?.compound_op = operator;
        }
        term_mut(select, first_recursive)?.prior = Some(anchor);
        steps
    })();
    select.order_by = order;
    (select.limit, select.limit_register, select.offset_register) = saved_limit;
    let emission = result?;
    ctx.resolve_label(end)?;
    Ok(emission)
}

fn recursive_operators(select: &Select) -> DbResult<Vec<Option<CompoundOp>>> {
    let mut operators = Vec::new();
    for term in predecessors(select).take_while(|term| term.flags.contains(SelectFlags::RECURSIVE))
    {
        if term.flags.contains(SelectFlags::AGGREGATE) {
            return Err(DbError::new(
                ResultCode::ERROR,
                "recursive aggregate queries not supported",
            ));
        }
        operators.try_reserve(1)?;
        operators.push(term.compound_op);
    }
    Ok(operators)
}

pub(crate) struct SubstContext<'a, 'scope, 'sql, 'draft> {
    table: CursorId,
    new_table: CursorId,
    outer_join: bool,
    depth: usize,
    replacement: Option<Replacements<'a, 'scope, 'sql, 'draft>>,
}

struct Replacements<'a, 'scope, 'sql, 'draft> {
    compile: &'a mut Context<'scope, 'sql, 'draft>,
    expressions: &'a ExprList,
    collations: &'a ExprList,
    duplicate: &'a mut dyn FnMut(&Expr) -> DbResult<Expr>,
}

impl<'a, 'scope, 'sql, 'draft> SubstContext<'a, 'scope, 'sql, 'draft> {
    pub(crate) fn new(
        compile: &'a mut Context<'scope, 'sql, 'draft>,
        table: CursorId,
        new_table: CursorId,
        outer_join: bool,
        expressions: &'a ExprList,
        collations: &'a ExprList,
        duplicate: &'a mut dyn FnMut(&Expr) -> DbResult<Expr>,
    ) -> Self {
        Self {
            table,
            new_table,
            outer_join,
            depth: 0,
            replacement: Some(Replacements {
                compile,
                expressions,
                collations,
                duplicate,
            }),
        }
    }
}

fn is_column(expr: &Expr) -> bool {
    matches!(expr.op, ExprOp::Column | ExprOp::Token(TK_COLUMN))
}

fn cursor_is(expr: &Expr, cursor: CursorId) -> bool {
    u32::try_from(expr.table_or_register) == Ok(cursor.0)
}

fn expr_cursor(cursor: CursorId) -> DbResult<i32> {
    i32::try_from(cursor.0)
        .map_err(|_| DbError::new(ResultCode::TOOBIG, "SELECT cursor out of range"))
}

pub(crate) fn subst_expr(
    context: &mut SubstContext<'_, '_, '_, '_>,
    expr: &mut Expr,
) -> DbResult<()> {
    let join = expr.flags.intersects(JOIN_ORIGIN);
    if join && expr.origin == ExprOrigin::Join(context.table) {
        expr.origin = ExprOrigin::Join(context.new_table);
    }
    if is_column(expr)
        && cursor_is(expr, context.table)
        && !expr.flags.contains(ExprFlags::FIXED_COL)
        && expr.column_or_variable >= 0
    {
        if let Some(replacement) = &mut context.replacement {
            let column = expr.column_or_variable as usize;
            let source = &replacement
                .expressions
                .0
                .get(column)
                .ok_or_else(|| internal("substitution column out of range"))?
                .expr;
            let collation = &replacement
                .collations
                .0
                .get(column)
                .ok_or_else(|| internal("substitution collation column out of range"))?
                .expr;
            if expr_is_vector(source)? {
                return Err(vector_error_msg(source));
            }
            let mut copy = (replacement.duplicate)(source)?;
            if context.outer_join {
                if !is_column(source) || !cursor_is(source, context.new_table) {
                    let mut guarded =
                        Expr::new(ExprOp::Token(TK_IF_NULL_ROW), ExprOrigin::Offset(0));
                    guarded.table_or_register = expr_cursor(context.new_table)?;
                    guarded.column_or_variable = -99;
                    guarded.flags.insert(ExprFlags::IF_NULL_ROW);
                    guarded.height = copy.height.saturating_add(1);
                    guarded.left = Some(Box::new(copy));
                    copy = guarded;
                }
                copy.flags.insert(ExprFlags::CAN_BE_NULL);
            }
            if copy.op == ExprOp::Token(TK_TRUEFALSE) {
                copy.literal = ExprLiteral::Integer(u32::from(expr_truth_value(&copy)?));
                copy.op = ExprOp::Token(TK_INTEGER);
                copy.flags.insert(ExprFlags::INT_VALUE);
            }
            let natural = with_expr_collation(replacement.compile, &copy, |seq| {
                seq.map(|seq| copy_bytes(seq.name)).transpose()
            })?;
            let expected = with_expr_collation(replacement.compile, collation, |seq| {
                seq.map(|seq| copy_bytes(seq.name)).transpose()
            })?;
            let same = match (&natural, &expected) {
                (Some(a), Some(b)) => a.eq_ignore_ascii_case(b),
                _ => natural == expected,
            };
            if !same || (!is_column(&copy) && copy.op != ExprOp::Token(TK_COLLATE)) {
                copy = add_collation(
                    replacement.compile,
                    copy,
                    expected.as_deref().unwrap_or(b"BINARY"),
                )?;
            }
            copy.flags.remove(ExprFlags::COLLATE);
            if let ExprOrigin::Join(cursor) = expr.origin {
                if join {
                    let kind = if expr.flags.contains(ExprFlags::OUTER_ON) {
                        OnClauseKind::Outer
                    } else {
                        OnClauseKind::Inner
                    };
                    set_join_expr(&mut copy, cursor, kind);
                }
            }
            *expr = copy;
            return Ok(());
        }
    }
    if expr.op == ExprOp::Token(TK_IF_NULL_ROW) && cursor_is(expr, context.table) {
        if context.replacement.is_none() {
            *expr = *expr
                .left
                .take()
                .ok_or_else(|| internal("IF_NULL_ROW has no operand"))?;
            return subst_expr(context, expr);
        }
        expr.table_or_register = expr_cursor(context.new_table)?;
    }
    if expr.op == ExprOp::Token(TK_AGG_FUNCTION)
        && context.replacement.is_some()
        && usize::from(expr.op2) >= context.depth
        && expr.op2 > 0
    {
        expr.op2 -= 1;
    }
    if let Some(left) = &mut expr.left {
        subst_expr(context, left)?;
    }
    if let Some(right) = &mut expr.right {
        subst_expr(context, right)?;
    }
    match &mut expr.arguments {
        ExprArguments::Select(select) => subst_select(context, select, true)?,
        ExprArguments::List(list) => subst_expr_list(context, list)?,
        ExprArguments::None => {}
    }
    if expr.flags.contains(ExprFlags::WIN_FUNC) {
        if let ExprDetail::Window(window) = &mut expr.detail {
            if let Some(filter) = &mut window.filter {
                subst_expr(context, filter)?;
            }
            subst_expr_list(context, &mut window.partition)?;
            subst_expr_list(context, &mut window.order_by)?;
        }
    }
    Ok(())
}

pub(crate) fn subst_expr_list(
    context: &mut SubstContext<'_, '_, '_, '_>,
    list: &mut ExprList,
) -> DbResult<()> {
    for item in &mut list.0 {
        subst_expr(context, &mut item.expr)?;
    }
    Ok(())
}

pub(crate) fn subst_select(
    context: &mut SubstContext<'_, '_, '_, '_>,
    select: &mut Select,
    include_prior: bool,
) -> DbResult<()> {
    context.depth += 1;
    let result = (|| {
        let mut term = Some(select);
        while let Some(select) = term {
            subst_expr_list(context, &mut select.result)?;
            subst_expr_list(context, &mut select.group_by)?;
            subst_expr_list(context, &mut select.order_by)?;
            if let Some(having) = &mut select.having {
                subst_expr(context, having)?;
            }
            if let Some(predicate) = &mut select.predicate {
                subst_expr(context, predicate)?;
            }
            for source in &mut select.source.0 {
                if let SourceBinding::Subquery(subquery) = &mut source.binding {
                    subst_select(context, &mut subquery.select, true)?;
                }
                if let SourceArguments::TableFunction(args) = &mut source.arguments {
                    subst_expr_list(context, args)?;
                }
            }
            term = if include_prior {
                select.prior.as_deref_mut()
            } else {
                None
            };
        }
        Ok(())
    })();
    context.depth -= 1;
    result
}

pub(crate) fn unwrap_if_null_row(select: &mut Select, cursor: CursorId) -> DbResult<()> {
    let mut context = SubstContext {
        table: cursor,
        new_table: cursor,
        outer_join: false,
        depth: 0,
        replacement: None,
    };
    subst_select(&mut context, select, false)
}

struct ColumnUsage<'a> {
    cursor: CursorId,
    table: &'a Table,
    mask: Bitmask,
    error: Option<DbError>,
}

fn recompute_columns_used_expr(
    walker: &mut Walker<'_, '_, ColumnUsage<'_>>,
    expr: &mut Expr,
) -> WalkControl {
    let state = &mut walker.context;
    if is_column(expr) && cursor_is(expr, state.cursor) && expr.column_or_variable >= 0 {
        match expr_col_used(state.table, expr.column_or_variable as u16) {
            Ok(mask) => state.mask |= mask,
            Err(error) => {
                state.error = Some(error);
                return WalkControl::Abort;
            }
        }
    }
    WalkControl::Continue
}

pub(crate) fn recompute_columns_used(
    select: &mut Select,
    source_index: usize,
    table: &Table,
) -> DbResult<()> {
    let source = select
        .source
        .0
        .get(source_index)
        .ok_or_else(|| internal("invalid FROM source index"))?;
    let cursor = source
        .cursor
        .ok_or_else(|| internal("missing FROM cursor"))?;
    let mut parse = Parse::default();
    let mut walker = Walker {
        parse: &mut parse,
        context: ColumnUsage {
            cursor,
            table,
            mask: 0,
            error: None,
        },
        expr_callback: Some(recompute_columns_used_expr),
        select_callback: Some(select_walk_noop),
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
    };
    walk_select(&mut walker, Some(select));
    let ColumnUsage { mask, error, .. } = walker.context;
    if let Some(error) = error {
        return Err(error);
    }
    select.source.0[source_index].col_used = mask;
    Ok(())
}

fn srclist_renumber_cursors(
    sources: &mut SrcList,
    except: Option<usize>,
    mapping: &mut [Option<CursorId>],
    allocate: &mut impl FnMut() -> DbResult<CursorId>,
) -> DbResult<()> {
    for (i, source) in sources.0.iter_mut().enumerate() {
        if Some(i) == except {
            continue;
        }
        let old = source
            .cursor
            .ok_or_else(|| internal("missing FROM cursor"))?;
        let slot = mapping
            .get_mut(old.0 as usize)
            .ok_or_else(|| internal("FROM cursor is outside the remapping range"))?;
        if !source.recursive || slot.is_none() {
            *slot = Some(allocate()?);
        }
        source.cursor = *slot;
        if let SourceBinding::Subquery(subquery) = &mut source.binding {
            let mut arm = Some(subquery.select.as_mut());
            while let Some(select) = arm {
                srclist_renumber_cursors(&mut select.source, None, mapping, allocate)?;
                arm = select.prior.as_deref_mut();
            }
        }
    }
    Ok(())
}

fn renumber_cursor_do_mapping(mapping: &[Option<CursorId>], cursor: CursorId) -> CursorId {
    mapping
        .get(cursor.0 as usize)
        .copied()
        .flatten()
        .unwrap_or(cursor)
}

fn renumber_cursors_cb(
    walker: &mut Walker<'_, '_, &[Option<CursorId>]>,
    expr: &mut Expr,
) -> WalkControl {
    let map = |cursor| renumber_cursor_do_mapping(walker.context, cursor);
    if is_column(expr) || expr.op == ExprOp::Token(TK_IF_NULL_ROW) {
        if let Ok(old) = u32::try_from(expr.table_or_register) {
            // The source pass checks the range before putting a cursor in the map.
            expr.table_or_register = map(CursorId(old)).0 as i32;
        }
    }
    if expr.flags.intersects(JOIN_ORIGIN) {
        if let ExprOrigin::Join(cursor) = expr.origin {
            expr.origin = ExprOrigin::Join(map(cursor));
        }
    }
    WalkControl::Continue
}

pub(crate) fn renumber_cursors(
    parse: &mut Parse<'_>,
    select: &mut Select,
    except: Option<usize>,
    mapping: &mut [Option<CursorId>],
) -> DbResult<()> {
    srclist_renumber_cursors(&mut select.source, except, mapping, &mut || {
        let old = parse.cursors;
        parse.cursors = old
            .checked_add(1)
            .filter(|&count| count <= i32::MAX as u32)
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many VDBE cursors"))?;
        Ok(CursorId(old))
    })?;
    let mut walker = Walker {
        parse,
        context: &*mapping,
        expr_callback: Some(renumber_cursors_cb),
        select_callback: Some(select_walk_noop),
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
    };
    walk_select(&mut walker, Some(select));
    Ok(())
}

pub(crate) fn find_leftmost_exprlist(select: &Select) -> &ExprList {
    let mut first = select;
    while let Some(prior) = &first.prior {
        first = prior;
    }
    &first.result
}

pub(crate) fn compound_has_different_affinities(
    select: &Select,
    mut affinity: impl FnMut(&Expr) -> DbResult<Affinity>,
) -> DbResult<bool> {
    for (i, item) in select.result.0.iter().enumerate() {
        let expected = affinity(&item.expr)?;
        for term in predecessors(select).skip(1) {
            let item = term
                .result
                .0
                .get(i)
                .ok_or_else(|| sqlite3_select_wrong_num_terms_error(select))?;
            if affinity(&item.expr)? != expected {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

pub(crate) fn src_list_has_coroutine(sources: &SrcList, except: Option<usize>) -> bool {
    sources.0.iter().enumerate().any(|(i, source)| {
        Some(i) != except
            && (source.via_coroutine
                || match &source.binding {
                    SourceBinding::Subquery(subquery) => predecessors(&subquery.select)
                        .any(|term| src_list_has_coroutine(&term.source, None)),
                    _ => false,
                })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::SrcItem;
    use core::sqliteint::{
        AggInfo, AggInfoId, AuthorizerRequest, CollationHost, CollationLookup, CollationLookupMode,
        ConnectionId, ConnectionView, DbId, DiagnosticHost, Encoding, FunctionResolution, Index,
        IndexId, IndexSample, InterruptFlag, OpenState, ResolvedCollation, SchemaInitInfo,
        SchemaLoadState, SortFlags, SqlHost, StatementId, Subquery, TableId, Token, Trigger,
        TriggerId, Value, VirtualTableId,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use vm::vdbe::{HaltContext, HaltOutcome, TriggerCounters};
    use vm::{Mem, Step, VmHost, VmState};

    use crate::dispatch::{prepare_first, CompileOptions, CompileStatement};
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::select::resolve_aggregate::tests::run_ephemeral_rows;
    use crate::spine::CompileState;
    use crate::whereint::ComparisonCollation;

    const SELECT: i32 = 21;
    type Authorize = fn(i32, usize) -> AuthorizerDecision;

    macro_rules! unused_callbacks {
        ($(fn $name:ident($($args:tt)*) $(-> $result:ty)?;)*) => {$(
            fn $name($($args)*) $(-> $result)? {
                unreachable!(concat!("unexpected compound test callback: ", stringify!($name)))
            }
        )*};
    }

    #[derive(Default)]
    struct Host {
        init: SchemaInitInfo,
        interrupt: InterruptFlag,
        authorize: Option<Authorize>,
        actions: Vec<i32>,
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
                schema_load: &self.init,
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
        fn has_authorizer(&self) -> bool {
            self.authorize.is_some()
        }
        fn authorize(&mut self, request: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            self.actions.push(request.action);
            Ok(self.authorize.unwrap()(request.action, self.actions.len()))
        }
        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }
        fn comparison_collation(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
        ) -> DbResult<ComparisonCollation<'_>> {
            Ok(ComparisonCollation {
                name: b"BINARY",
                encoding: Encoding::Utf8,
                is_builtin_binary: true,
            })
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
            fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId>;
            fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan>;
            fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()>;
            fn set_connection_flags(&mut self, _: core::sqliteint::ConnectionFlags, _: core::sqliteint::ConnectionFlags) -> DbResult<()>;
            fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()>;
            fn sql_host(&mut self) -> &mut dyn SqlHost;
        }
    }

    impl CollationHost for Host {
        fn find_coll_seq(
            &mut self,
            encoding: Encoding,
            name: Option<&[u8]>,
            _: CollationLookupMode,
        ) -> DbResult<CollationLookup<'_>> {
            assert_eq!(encoding, Encoding::Utf8);
            assert!(name.is_none_or(|name| name.eq_ignore_ascii_case(b"BINARY")));
            Ok(CollationLookup::Callable(ResolvedCollation {
                name: b"BINARY",
                encoding,
                aligned: false,
                compare: &<[u8]>::cmp,
            }))
        }
        fn expr_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<Option<ResolvedCollation<'_>>> {
            let name = match &expr.literal {
                ExprLiteral::Token(bytes) if bytes.as_ref() == b"NOCASE" => &b"NOCASE"[..],
                ExprLiteral::Token(bytes) if bytes.as_ref() == b"BINARY" => &b"BINARY"[..],
                _ => return Ok(None),
            };
            Ok(Some(ResolvedCollation {
                name,
                encoding: Encoding::Utf8,
                aligned: false,
                compare: &<[u8]>::cmp,
            }))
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
        fn expr_add_collate_string(
            &mut self,
            _: &mut Parse<'_>,
            expr: Expr,
            name: &[u8],
        ) -> DbResult<Expr> {
            let mut wrapper = token(TK_COLLATE);
            wrapper.literal = ExprLiteral::Token(copy_bytes(name)?);
            wrapper.left = Some(Box::new(expr));
            wrapper.flags = ExprFlags::COLLATE.union(ExprFlags::SKIP);
            Ok(wrapper)
        }
        fn expr_skip_collate<'a>(&self, expr: &'a Expr) -> &'a Expr {
            expr
        }
        fn expr_skip_collate_and_likely<'a>(&self, expr: &'a Expr) -> &'a Expr {
            expr
        }
        unused_callbacks! {
            fn locate_coll_seq(&mut self, _: &mut Parse<'_>, _: &[u8], _: SchemaLoadState) -> DbResult<CollationLookup<'_>>;
            fn expr_coll_seq_match(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<bool>;
            fn expr_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare(&self, _: &[u8], _: &[u8]) -> std::cmp::Ordering;
            fn is_binary(&self, _: Option<ResolvedCollation<'_>>) -> bool;
            fn expr_add_collate_token(&mut self, _: &mut Parse<'_>, _: Expr, _: Token<'_>, _: bool) -> DbResult<Expr>;
        }
    }

    impl DiagnosticHost for Host {
        fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }
        fn error_msg(&mut self, parse: &mut Parse<'_>, error: DbError) {
            parse.errors += 1;
            parse.error = Some(error);
        }
        unused_callbacks! {
            fn report_error(&mut self, _: ResultCode, _: u32, _: &str) -> ResultCode;
            fn corrupt_error(&mut self, _: u32) -> ResultCode;
            fn misuse_error(&mut self, _: u32) -> ResultCode;
            fn cantopen_error(&mut self, _: u32) -> ResultCode;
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
            assert!(halt.error.is_none(), "{:?}", halt.error);
            HaltOutcome::Complete
        }
    }

    struct LiteralServices;

    impl ExprEmitServices for LiteralServices {
        unused_callbacks! {
            fn duplicate_expr(&mut self, _: &Expr) -> DbResult<Expr>;
            fn database_for_table(&self, _: &Context<'_, '_, '_>, _: TableId) -> DbResult<DbId>;
            fn aggregate(&self, _: AggInfoId) -> DbResult<&AggInfo>;
            fn code_subselect(&mut self, _: &mut Context<'_, '_, '_>, _: &Expr) -> DbResult<Register>;
            fn code_in(&mut self, _: &mut Context<'_, '_, '_>, _: &Expr, _: Operand, _: Operand, _: &mut crate::expr::emit::ExprCodeState) -> DbResult<()>;
        }
    }

    fn token(op: u8) -> Expr {
        Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0))
    }

    fn list(expressions: impl IntoIterator<Item = Expr>) -> ExprList {
        let mut list = ExprList::default();
        for expr in expressions {
            expr_list_append(&mut list, expr).unwrap();
        }
        list
    }

    fn compound(operators: &[CompoundOp]) -> Select {
        let arm = || Select {
            result: list([expr_int32(19).unwrap()]),
            ..Select::default()
        };
        operators
            .iter()
            .copied()
            .fold(arm(), |prior, operator| Select {
                compound_op: Some(operator),
                prior: Some(Box::new(prior)),
                ..arm()
            })
    }

    fn with_context(
        host: &mut Host,
        f: impl FnOnce(&mut Context<'_, '_, '_>) -> DbResult<()>,
    ) -> Arc<vm::Program> {
        let options = CompileOptions::default();
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, options.opcode_limit);
        let mut ctx = CompileContext::new(&mut state, options.parser, Default::default(), 0);
        f(&mut ctx).unwrap();
        op(&mut ctx, Opcode::Halt, [ZERO; 3]).unwrap();
        let tail = ctx.into_tail();
        state
            .finish(b"", tail, false, false, false)
            .unwrap()
            .unwrap()
            .program
    }

    fn merge_rows(
        operator: CompoundOp,
        left: &[i32],
        right: &[i32],
        limit: i32,
        offset: i32,
    ) -> Vec<i64> {
        let mut host = Host::default();
        let program = with_context(&mut host, |ctx| {
            ctx.with_vdbe(|vdbe| vdbe.set_num_columns(1))?;
            let end = Target(label(ctx)?);
            let init = label(ctx)?;
            let limit_reg = ctx.alloc_registers(ONE)?;
            let skip_reg = ctx.alloc_registers(ONE)?;
            op(ctx, Opcode::Integer, [Int(limit), Reg(limit_reg), ZERO])?;
            op(ctx, Opcode::Integer, [Int(offset), Reg(skip_reg), ZERO])?;
            let order = Arc::new(key_info_alloc(Encoding::Utf8, 1, 1)?);
            let distinct = if operator == CompoundOp::UnionAll {
                None
            } else {
                let flag = ctx.alloc_registers(NonZeroU32::new(2).unwrap())?;
                op(ctx, Opcode::Integer, [ZERO, Reg(flag), ZERO])?;
                Some(PreviousRow {
                    flag,
                    key: Arc::clone(&order),
                })
            };
            let keys = MergeKeys {
                order,
                permutation: None,
                width: 1,
                distinct,
            };
            let mut inputs = Vec::new();
            let second = label(ctx)?;
            for (rows, skip) in [(left, second), (right, init)] {
                let coroutine = ctx.alloc_registers(ONE)?;
                let row = ctx.alloc_registers(ONE)?;
                let entry = label(ctx)?;
                op(
                    ctx,
                    Opcode::InitCoroutine,
                    [Reg(coroutine), Target(skip), Target(entry)],
                )?;
                ctx.resolve_label(entry)?;
                for &value in rows {
                    op(ctx, Opcode::Integer, [Int(value), Reg(row), ZERO])?;
                    op(ctx, Opcode::Yield, [Reg(coroutine), ZERO, ZERO])?;
                }
                ctx.with_vdbe(|vdbe| vdbe.end_coroutine(coroutine))?;
                let mut dest =
                    select_dest_init(SelectDestKind::Coroutine, Reg(coroutine).as_i32()?);
                dest.first_register = Some(row);
                dest.registers = 1;
                inputs.push(dest);
                if skip == second {
                    ctx.resolve_label(second)?;
                }
            }
            let mut dest = select_dest_init(SelectDestKind::Output, 0);
            let mut arms = Vec::new();
            for (i, input) in inputs.iter().enumerate() {
                let ret = ctx.alloc_registers(ONE)?;
                let output =
                    if i == 0 || matches!(operator, CompoundOp::Union | CompoundOp::UnionAll) {
                        let loop_ = OutputLoop {
                            end,
                            limit: Some(limit_reg),
                            offset: Some(skip_reg),
                            distinct: keys.distinct.as_ref(),
                        };
                        Some(generate_output_subroutine(
                            ctx, input, &mut dest, ret, &loop_,
                        )?)
                    } else {
                        None
                    };
                arms.push(MergeArm {
                    coroutine: Int(input.parameter).as_register()?,
                    first: coroutine_row(input)?.0,
                    ret,
                    output,
                });
            }
            emit_merge_loop(ctx, operator, arms[0], arms[1], &keys, init, end)?;
            let Target(end) = end else { unreachable!() };
            ctx.resolve_label(end)
        });
        read_integers(program, &mut host)
    }

    fn read_integers(program: Arc<vm::Program>, host: &mut Host) -> Vec<i64> {
        let mut vm = VmState::new(program, host).unwrap();
        let mut out = Vec::new();
        loop {
            match vm.step(host).unwrap() {
                Step::Row(row) => out.push(row[0].as_integer().unwrap()),
                Step::Done => return out,
                _ => panic!("unexpected VM suspension"),
            }
        }
    }

    fn prepare(sql: &[u8], host: &mut dyn CompileHost) -> Arc<vm::Program> {
        let CompileStatement::Program(code) = prepare_first(sql, host, CompileOptions::default())
            .result
            .unwrap()
        else {
            panic!("expected compiled bytecode");
        };
        code.program
    }

    #[test]
    fn stream_stops_when_a_left_arm_is_ignored() {
        for (sql, calls, expected) in [
            (b"SELECT 1 UNION ALL SELECT 2".as_slice(), 2, &[][..]),
            (
                b"SELECT 1 UNION ALL SELECT 2 UNION ALL SELECT 3",
                4,
                &[1][..],
            ),
        ] {
            let authorize: Authorize = if calls == 2 {
                |_, call| match call {
                    1 => AuthorizerDecision::Allow,
                    2 => AuthorizerDecision::Ignore,
                    _ => AuthorizerDecision::Deny,
                }
            } else {
                |_, call| match call {
                    1..=3 => AuthorizerDecision::Allow,
                    4 => AuthorizerDecision::Ignore,
                    _ => AuthorizerDecision::Deny,
                }
            };
            let mut host = Host {
                authorize: Some(authorize),
                ..Host::default()
            };
            let program = prepare(sql, &mut host);
            assert_eq!(host.actions, vec![SELECT; calls]);
            assert_eq!(read_integers(program, &mut host), expected);
        }
    }

    #[test]
    fn stream_initializes_limit_after_authorizing_the_left_source() {
        use crate::auth::SQLITE_READ;
        use crate::delete::tests::Host as CatalogHost;

        let mut host = CatalogHost::new();
        host.fk_authorizer = Some(|_| Ok(AuthorizerDecision::Allow));
        prepare(
            b"SELECT 1 FROM p UNION ALL SELECT 2 LIMIT (SELECT 3 FROM child)",
            &mut host,
        );
        let reads: Vec<_> = host
            .fk_auth_calls
            .iter()
            .map(|(action, table, column)| (*action, table.as_ref(), column.as_deref()))
            .collect();
        let empty = Some(b"".as_slice());
        assert_eq!(
            reads,
            [
                (SQLITE_READ, b"p".as_slice(), empty),
                (SQLITE_READ, b"child", empty)
            ]
        );

        let mut host = Host::default();
        let program = prepare(
            b"SELECT 1 UNION ALL SELECT 2 UNION ALL SELECT 3 LIMIT 2 OFFSET 1",
            &mut host,
        );
        assert_eq!(read_integers(program, &mut host), [2, 3]);
    }

    #[test]
    fn explain_stream_and_nested_merge_keep_siblings_under_the_same_parent() {
        fn check(sql: &[u8], expected: &[(Option<usize>, &[u8])]) {
            let code = prepare(sql, &mut Host::default());
            let mut plan = Vec::new();
            let mut nodes = Vec::new();
            for op in code
                .instructions()
                .iter()
                .filter(|op| op.opcode == Opcode::Explain)
            {
                let P4::Bytes(detail) = &op.p4 else {
                    panic!("expected EQP detail");
                };
                let parent = match op.p2.as_address().unwrap() {
                    Pc(0) => None,
                    pc => Some(nodes.iter().position(|&id| id == pc).unwrap()),
                };
                plan.push((parent, detail.as_ref()));
                nodes.push(op.p1.as_address().unwrap());
            }
            assert_eq!(plan, expected);
        }

        check(
            b"EXPLAIN QUERY PLAN SELECT 1 UNION ALL SELECT 2 UNION ALL SELECT 3",
            &[
                (None, b"COMPOUND QUERY"),
                (Some(0), b"LEFT-MOST SUBQUERY"),
                (Some(1), b"SCAN CONSTANT ROW"),
                (Some(0), b"UNION ALL"),
                (Some(3), b"SCAN CONSTANT ROW"),
                (Some(0), b"UNION ALL"),
                (Some(5), b"SCAN CONSTANT ROW"),
            ],
        );
        check(
            b"EXPLAIN QUERY PLAN SELECT 1 UNION SELECT 2 EXCEPT SELECT 3 ORDER BY 1",
            &[
                (None, b"MERGE (EXCEPT)"),
                (Some(0), b"LEFT"),
                (Some(1), b"MERGE (UNION)"),
                (Some(2), b"LEFT"),
                (Some(3), b"SCAN CONSTANT ROW"),
                (Some(2), b"RIGHT"),
                (Some(5), b"SCAN CONSTANT ROW"),
                (Some(0), b"RIGHT"),
                (Some(7), b"SCAN CONSTANT ROW"),
            ],
        );
    }

    #[test]
    fn recursive_ignore_leaves_an_empty_from_coroutine() {
        let mut host = Host {
            authorize: Some(|action, _| {
                if action == SQLITE_RECURSIVE {
                    AuthorizerDecision::Ignore
                } else {
                    AuthorizerDecision::Allow
                }
            }),
            ..Host::default()
        };
        let program = prepare(
            b"WITH RECURSIVE q(n) AS (SELECT 1 UNION ALL SELECT n+1 FROM q WHERE n<3) SELECT n FROM q",
            &mut host,
        );
        assert_eq!(host.actions, [SELECT, SELECT, SQLITE_RECURSIVE]);
        assert!(read_integers(program, &mut host).is_empty());
    }

    #[test]
    fn recursive_step_is_not_authorized_after_ignored_setup() {
        let mut host = Host {
            authorize: Some(|_, call| match call {
                1..=3 => AuthorizerDecision::Allow,
                4 => AuthorizerDecision::Ignore,
                _ => AuthorizerDecision::Deny,
            }),
            ..Host::default()
        };
        let program = prepare(
            b"WITH RECURSIVE q(n) AS (SELECT 1 UNION ALL SELECT n+1 FROM q WHERE n<3 LIMIT 1+1)
              SELECT n FROM q",
            &mut host,
        );
        assert_eq!(host.actions, [SELECT, SELECT, SQLITE_RECURSIVE, SELECT]);
        assert!(run_ephemeral_rows(program, false).is_empty());
    }

    #[test]
    fn recursive_queues_transfer_current_rows_and_apply_seen_set_priority_and_limits() {
        let mut host = Host::default();
        for (sql, expected) in [
            (
                b"WITH RECURSIVE q(n) AS (SELECT 1 UNION SELECT n%3+1 FROM q LIMIT 8)
                  SELECT n FROM q"
                    .as_slice(),
                &[1, 2, 3][..],
            ),
            (
                b"WITH RECURSIVE q(n) AS (SELECT 1
                  UNION ALL SELECT n*2 FROM q WHERE n<4
                  UNION ALL SELECT n*2+1 FROM q WHERE n<4 ORDER BY 1 DESC LIMIT 4 OFFSET 1)
                  SELECT n FROM q",
                &[3, 7, 6, 2][..],
            ),
        ] {
            let rows = run_ephemeral_rows(prepare(sql, &mut host), false);
            let expected: Vec<_> = expected.iter().map(|&n| vec![Value::Integer(n)]).collect();
            assert_eq!(rows, expected);
        }
    }

    #[test]
    fn merge_operators_handle_ties_empty_arms_and_offset_after_distinct() {
        use CompoundOp::*;
        let a = [1, 1, 2, 4, 7];
        let b = [1, 3, 4, 4, 9];
        assert_eq!(merge_rows(UnionAll, &a, &b, 4, 2), [1, 2, 3, 4]);
        assert_eq!(merge_rows(Union, &a, &b, 2, 1), [2, 3]);
        assert_eq!(merge_rows(Except, &a, &b, -1, 0), [2, 7]);
        assert_eq!(merge_rows(Intersect, &a, &b, -1, 0), [1, 4]);
        assert_eq!(merge_rows(Union, &[], &b, -1, 0), [1, 3, 4, 9]);
        assert_eq!(merge_rows(Except, &a, &[], -1, 0), [1, 2, 4, 7]);
        assert!(merge_rows(Intersect, &a, &[], -1, 0).is_empty());
    }

    #[test]
    fn merge_covers_unordered_columns_and_uses_leftmost_or_explicit_collations() {
        let mut select = compound(&[CompoundOp::Union, CompoundOp::UnionAll]);
        expr_list_append(&mut select.result, token(TK_NULL)).unwrap();
        let left = select.prior.as_deref_mut().unwrap();
        expr_list_append(&mut left.result, token(TK_NULL)).unwrap();
        let first = left.prior.as_deref_mut().unwrap();
        expr_list_append(&mut first.result, token(TK_NULL)).unwrap();
        first.result.0[0].expr.literal = ExprLiteral::Token(b"NOCASE".as_slice().into());
        let mut host = Host::default();
        with_context(&mut host, |ctx| {
            let mut order = ExprList::default();
            add_order_column(&mut order, 1)?;
            order.0[0].sort_flags = SortFlags::DESC.union(SortFlags::BIG_NULL);
            let expr = expr_int32(2)?;
            order.0[0].expr = add_collation(ctx, expr, b"BINARY")?;
            let keys = prepare_merge_keys(ctx, &select, &mut order, CompoundOp::UnionAll)?;
            assert_eq!(keys.permutation.as_deref(), Some(&[2, 1, 0][..]));
            let KeyInfo::Index { fields, .. } = keys.order.as_ref() else {
                unreachable!()
            };
            assert_eq!(fields[0].sort, SortFlags::DESC.union(SortFlags::BIG_NULL));
            assert_eq!(
                fields[0].collation,
                KeyCollation::Named(b"BINARY".as_slice().into())
            );
            assert_eq!(
                fields[1].collation,
                KeyCollation::Named(b"NOCASE".as_slice().into())
            );
            Ok(())
        });
    }

    #[test]
    fn values_rows_are_emitted_left_to_right_and_scalar_values_skip_later_rows() {
        let mut host = Host::default();
        for (first_only, expected) in [(true, &[17][..]), (false, &[17, 23, 29][..])] {
            let program = with_context(&mut host, |ctx| {
                ctx.with_vdbe(|vdbe| vdbe.set_num_columns(1))?;
                let mut query = compound(&[CompoundOp::UnionAll, CompoundOp::UnionAll]);
                for (i, value) in [29, 23, 17].into_iter().enumerate() {
                    term_mut(&mut query, i)?.result = list([expr_int32(value)?]);
                }
                let mut dest = select_dest_init(SelectDestKind::Output, 0);
                let end = label(ctx)?;
                emit_values_rows(
                    ctx,
                    &mut LiteralServices,
                    &mut query,
                    &mut dest,
                    end,
                    first_only,
                )?;
                assert_eq!(predecessors(&query).count(), 3);
                ctx.resolve_label(end)
            });
            assert_eq!(read_integers(program, &mut host), expected);
        }
    }

    #[test]
    fn select_dispatches_multi_values_to_compound_lowering_with_limit_and_offset() {
        use crate::delete::tests::{compile, Host as CompileFixture};

        for (limit, offset, expected) in [
            (3, 0, &[17, 23, 29][..]),
            (2, 1, &[23, 29][..]),
            (0, 0, &[][..]),
        ] {
            let program = compile(&mut CompileFixture::new(), |ctx, lowerer| {
                let mut query = compound(&[CompoundOp::UnionAll, CompoundOp::UnionAll]);
                for (i, value) in [29, 23, 17].into_iter().enumerate() {
                    let arm = term_mut(&mut query, i)?;
                    arm.result = list([expr_int32(value)?]);
                    arm.flags.insert(SelectFlags::VALUES);
                }
                query.flags.insert(
                    SelectFlags::MULTI_VALUE
                        .union(SelectFlags::COMPOUND)
                        .union(SelectFlags::HAS_TYPE_INFO),
                );
                let mut bound = token(syntax::parse::TK_LIMIT);
                bound.left = Some(Box::new(expr_int32(limit)?));
                if offset != 0 {
                    bound.right = Some(Box::new(expr_int32(offset)?));
                }
                query.limit = Some(bound);
                let mut dest = select_dest_init(SelectDestKind::Output, 0);
                sqlite3_select(ctx, lowerer, &mut query, &mut dest)?;
                Ok(())
            })
            .unwrap();
            assert_eq!(read_integers(program, &mut Host::default()), expected);
        }
    }

    #[test]
    fn recursive_aggregate_rejection_does_not_include_the_anchor() {
        let mut select = compound(&[CompoundOp::UnionAll, CompoundOp::Union, CompoundOp::Union]);
        select.flags.insert(SelectFlags::RECURSIVE);
        term_mut(&mut select, 1)
            .unwrap()
            .flags
            .insert(SelectFlags::RECURSIVE);
        term_mut(&mut select, 2)
            .unwrap()
            .flags
            .insert(SelectFlags::AGGREGATE);
        assert!(has_anchor(&select));
        assert_eq!(
            recursive_operators(&select).unwrap(),
            [Some(CompoundOp::Union); 2]
        );
        let first_recursive = term_mut(&mut select, 1).unwrap();
        first_recursive.prior = None;
        first_recursive.flags.insert(SelectFlags::AGGREGATE);
        assert!(!has_anchor(&select));
        assert_eq!(
            recursive_operators(&select).unwrap_err().message_bytes(),
            b"recursive aggregate queries not supported"
        );
    }

    fn column(cursor: u32, number: i16) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.table_or_register = cursor as i32;
        expr.column_or_variable = number;
        expr
    }

    fn subquery(select: Select) -> SourceBinding {
        SourceBinding::Subquery(Subquery {
            select: Box::new(select),
            materialize_entry: None,
            return_register: None,
            result_register: None,
        })
    }

    #[test]
    fn outer_substitution_guards_constants_and_unwraps_only_selected_cursor() {
        let mut host = Host::default();
        with_context(&mut host, |ctx| {
            let replacements = list([expr_int32(59)?, column(8, 2)]);
            let mut duplicate = |expr: &Expr| {
                let mut copy = Expr::new(expr.op, expr.origin);
                copy.literal = match expr.literal {
                    ExprLiteral::Integer(n) => ExprLiteral::Integer(n),
                    _ => ExprLiteral::None,
                };
                copy.flags = expr.flags;
                copy.table_or_register = expr.table_or_register;
                copy.column_or_variable = expr.column_or_variable;
                Ok(copy)
            };
            let mut query = Select {
                result: list([column(3, 0), column(3, 1), column(3, -1)]),
                ..Select::default()
            };
            query.result.0[0]
                .expr
                .mark_on_origin(CursorId(3), OnClauseKind::Outer);
            let mut subst = SubstContext::new(
                ctx,
                CursorId(3),
                CursorId(8),
                true,
                &replacements,
                &replacements,
                &mut duplicate,
            );
            subst_select(&mut subst, &mut query, false)?;
            let expr = &query.result.0[0].expr;
            assert_eq!(expr.origin, ExprOrigin::Join(CursorId(8)));
            assert!(!expr.flags.contains(ExprFlags::COLLATE));
            assert_eq!(
                expr.left.as_ref().unwrap().op,
                ExprOp::Token(TK_IF_NULL_ROW)
            );
            assert!(query.result.0[1]
                .expr
                .flags
                .contains(ExprFlags::CAN_BE_NULL));
            assert_eq!(query.result.0[1].expr.table_or_register, 8);
            assert_eq!(query.result.0[2].expr.table_or_register, 3);
            unwrap_if_null_row(&mut query, CursorId(9))?;
            assert_eq!(
                query.result.0[0].expr.left.as_ref().unwrap().op,
                ExprOp::Token(TK_IF_NULL_ROW)
            );
            unwrap_if_null_row(&mut query, CursorId(8))?;
            assert!(matches!(
                query.result.0[0].expr.left.as_ref().unwrap().literal,
                ExprLiteral::Integer(59)
            ));
            Ok(())
        });
    }

    #[test]
    fn cursor_remap_shares_recursive_cursor_and_preserves_the_excepted_source() {
        let recursive = || Select {
            source: SrcList(vec![SrcItem {
                recursive: true,
                cursor: Some(CursorId(4)),
                ..SrcItem::default()
            }]),
            result: list([column(4, 0), column(1, 65), column(1, -1)]),
            ..Select::default()
        };
        let mut query = Select {
            source: SrcList(vec![
                SrcItem {
                    cursor: Some(CursorId(1)),
                    table: Some(TableId(2)),
                    ..SrcItem::default()
                },
                SrcItem {
                    cursor: Some(CursorId(2)),
                    binding: subquery(Select {
                        prior: Some(Box::new(recursive())),
                        ..recursive()
                    }),
                    ..SrcItem::default()
                },
            ]),
            result: list([column(2, 0), column(1, 2)]),
            ..Select::default()
        };
        query.result.0[0]
            .expr
            .mark_on_origin(CursorId(2), OnClauseKind::Inner);
        let mut parse = Parse {
            cursors: 5,
            ..Parse::default()
        };
        renumber_cursors(&mut parse, &mut query, Some(0), &mut [None; 5]).unwrap();
        assert_eq!(parse.cursors, 7);
        assert_eq!(query.result.0[0].expr.origin, ExprOrigin::Join(CursorId(5)));
        assert_eq!(query.result.0[0].expr.table_or_register, 5);
        let SourceBinding::Subquery(child) = &query.source.0[1].binding else {
            unreachable!()
        };
        for arm in predecessors(&child.select) {
            assert_eq!(arm.source.0[0].cursor, Some(CursorId(6)));
            assert_eq!(arm.result.0[0].expr.table_or_register, 6);
        }
        let table = super::super::rewrite::transient_table(
            b"wide".as_slice().into(),
            (0..66)
                .map(|_| crate::delete::tests::column(b"x", Affinity::Integer))
                .collect(),
            core::sqliteint::TableKind::Ordinary {
                add_column_offset: 0,
                foreign_keys: Vec::new(),
                defaults: ExprList::default(),
            },
        );
        recompute_columns_used(&mut query, 0, &table).unwrap();
        assert_eq!(query.source.0[0].col_used, (1 << 63) | (1 << 2));
        query.source.0[1].via_coroutine = true;
        assert!(src_list_has_coroutine(&query.source, Some(0)));
        assert!(!src_list_has_coroutine(&query.source, Some(1)));
    }

    #[test]
    fn union_limit_shortcut_excludes_offset_and_incompatible_prior_operators() {
        use CompoundOp::*;
        let tested = |operators: &[CompoundOp]| {
            let mut query = compound(operators);
            let mut limit = token(syntax::parse::TK_LIMIT);
            limit.left = Some(Box::new(expr_int32(1).unwrap()));
            query.limit = Some(limit);
            query
        };
        let mut eligible = tested(&[UnionAll, Union, Union]);
        assert!(
            union_with_limit_one(0, &eligible).unwrap() && select_is_union_and_union_all(&eligible)
        );
        assert!(!union_with_limit_one(Optimization::UnionLimit.mask(), &eligible).unwrap());
        eligible.limit.as_mut().unwrap().right = Some(Box::new(expr_int32(0).unwrap()));
        assert!(!union_with_limit_one(0, &eligible).unwrap());
        assert!(!select_is_union_and_union_all(&tested(&[
            Union, UnionAll, Union
        ])));
        assert!(!select_is_union_and_union_all(&tested(&[Intersect, Union])));
        assert_eq!(
            merge_split(&compound(&[Union, Union, Union, Union]), Union, 0),
            2
        );
        assert_eq!(
            merge_split(
                &compound(&[Union, Union, Union, Union]),
                Union,
                Optimization::BalancedMerge.mask()
            ),
            0
        );
    }

    #[test]
    fn result_width_errors_and_affinities_are_arm_specific() {
        let mut select = compound(&[CompoundOp::Except, CompoundOp::Union]);
        assert!(!compound_has_different_affinities(&select, |expr| Ok(expr.affinity)).unwrap());
        let left = select
            .prior
            .as_deref_mut()
            .unwrap()
            .prior
            .as_deref_mut()
            .unwrap();
        left.result.0[0].expr.affinity = Affinity::Text;
        assert_eq!(
            find_leftmost_exprlist(&select).0[0].expr.affinity,
            Affinity::Text
        );
        assert!(compound_has_different_affinities(&select, |expr| Ok(expr.affinity)).unwrap());
        let prior = select.prior.as_deref_mut().unwrap();
        prior.prior.as_mut().unwrap().result.0.clear();
        assert_eq!(validate_widths(&select).unwrap_err().message_bytes(),
            b"SELECTs to the left and right of EXCEPT do not have the same number of result columns");
        select
            .prior
            .as_mut()
            .unwrap()
            .flags
            .insert(SelectFlags::VALUES);
        assert_eq!(
            validate_widths(&select).unwrap_err().message_bytes(),
            b"all VALUES must have the same number of terms"
        );
    }
}
