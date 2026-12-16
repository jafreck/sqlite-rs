//! Final SELECT planning and VDBE emission.

use std::{mem, num::NonZeroU32, sync::Arc};

use core::sqliteint::{
    AggInfo, AggInfoId, AggregateAnalysisMode, AuthorizerDecision, CursorId, DbError, DbId,
    DbResult, DistinctMode, Expr, ExprArguments, ExprDetail, ExprFlags, ExprList, ExprListRef,
    ExprOp, JoinType, KeyInfo, LogEst, Materialization, Optimization, Parse,
    ParseCleanup, Pc, Register, ResolverScopes, ResultCode, SchemaRoot, Select, SelectDest,
    SelectDestKind, SelectFlags, SortFlags, SourceBinding, SrcItem, SrcList, TableFlags, TableId,
    TableLock, WhereAuxiliary, WhereFlags, WherePlanOptions, SQLITE_FUNC_NEEDCOLL,
};
use core::vdbemem::ValueEnvironment;
use storage::btree::BTREE_UNORDERED;
use syntax::parse::{TK_AGG_COLUMN, TK_AND, TK_COLLATE, TK_IF_NULL_ROW, TK_NULL, TK_REGISTER};
use vm::{Instruction, Label, Opcode, Operand, P4};
use Operand::{Address, Cursor, Int, Register as Reg};

use crate::auth::{auth_check, auth_context_pop, auth_context_push, record_error, SQLITE_READ};
use crate::expr::analysis_subqueries::{expr_is_constant_or_group_by, SubqueryServices};
use crate::expr::ast_affinity::{bind_vector_assignments, select_expr_height};
use crate::expr::emit::{expr_to_register, ExprEmitServices, ExprEmitter};
use crate::expr::matching_aggregates::{
    clear_temp_reg_cache, expr_analyze_agg_list, expr_analyze_aggregates,
    expr_implies_non_null_row, expr_list_compare, AggregateAst, AggregateScope, ExprListComparison,
};
use crate::spine::CompileContext;
use crate::walker::walk_expr_list;
use crate::where_plan::{
    emit::{where_begin, where_end, WhereBegin, WhereEmitServices},
    paths::where_is_sorted,
    terms_stats::{
        where_break_label, where_continue_label, where_is_distinct, where_is_ordered,
        where_min_max_opt_early_out, where_order_by_limit_opt_label, where_output_row_count,
    },
};
use crate::wherecode::{append_source_name, ExplainSourceName, WhereLowerer};
use crate::whereint::WhereInfo;
use crate::window::{self, WindowCodeHost, WindowPlan, WindowRewriteHost};

use super::compound::{multi_select, unwrap_if_null_row};
use super::output::{
    clear_outer_on_expr, compute_limit_registers, explain_temp_table, fix_distinct_open_eph,
    generate_column_names, generate_sort_tail, key_info_from_expr_list, select_dest_init,
    select_inner_loop, unset_join_expr, DistinctCtx, DistinctIntent, SelectLoop,
    SelectOutputCatalog, SortCtx, SortStorage,
};
use super::resolve_aggregate::{
    aggregate_convert_indexed_expr_ref_to_column, analyze_agg_func_args,
    assign_aggregate_registers, count_of_view_optimization, exists_to_join, finalize_agg_functions,
    from_clause_term_can_be_coroutine, having_to_where, is_self_join_view,
    optimize_aggregate_use_of_indexed_expr, reset_accumulator, same_src_alias, select_prep,
    update_accumulator, DistinctBacking, SelectPrepServices,
};
use super::rewrite::{
    disable_unused_subquery_result_columns, flatten_subquery, is_simple_count, min_max_query,
    propagate_constants, push_down_where_terms, SelectRewriteAst,
};

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const ZERO: Operand = Int(0);
const ONE: NonZeroU32 = NonZeroU32::MIN;
const SQLITE_SELECT: i32 = 21;
const EXPR_DEPTH_LIMIT: usize = 3;

/// Ports for the adjacent SELECT rewrites and statement-local semantic arenas.
/// Recursive calls (including expression subqueries) must share those arenas.
pub(crate) trait SelectEmitServices:
    SelectPrepServices
    + SelectOutputCatalog
    + WhereEmitServices
    + AggregateAst
    + WindowRewriteHost
    + SelectRewriteAst
    + SubqueryServices
{
    fn database_for_view(&self, ctx: &Context<'_, '_, '_>, table: TableId) -> DbResult<Option<DbId>> {
        if Context::is_transient_table_id(table) {
            Ok(None)
        } else {
            self.database_for_table(ctx, table).map(Some)
        }
    }
    fn set_subquery_row_estimate(&mut self, ctx: &mut Context<'_, '_, '_>, table: TableId, estimate: LogEst) -> DbResult<()> {
        if Context::is_transient_table_id(table) {
            ctx.transient_table_mut(table)?.row_estimate = estimate;
            Ok(())
        } else {
            let db = self.database_for_table(ctx, table)?;
            ctx.raise_table_row_estimate(db, table, estimate)
        }
    }
    fn new_aggregate(&mut self) -> DbResult<AggInfoId>;
    /// Publish the current descriptor to `ExprEmitServices::aggregate`.
    fn publish_aggregate(&mut self, id: AggInfoId, info: &AggInfo) -> DbResult<()>;
}

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn count(n: usize) -> DbResult<i32> {
    i32::try_from(n).map_err(|_| DbError::new(ResultCode::TOOBIG, "too many SELECT fields"))
}

fn alloc(ctx: &mut Context<'_, '_, '_>, n: usize) -> DbResult<Register> {
    ctx.alloc_registers(
        NonZeroU32::new(count(n)? as u32).ok_or_else(|| internal("empty SELECT register range"))?,
    )
}

fn at(reg: Register, offset: usize) -> DbResult<Register> {
    reg.0
        .checked_add(count(offset)? as u32)
        .filter(|&last| last <= i32::MAX as u32)
        .map(Register)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "SELECT register out of range"))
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

fn pc(ctx: &mut Context<'_, '_, '_>) -> DbResult<Pc> {
    ctx.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))
}

fn label(ctx: &mut Context<'_, '_, '_>) -> DbResult<Label> {
    ctx.with_vdbe(|vdbe| vdbe.new_label())
}

fn goto(ctx: &mut Context<'_, '_, '_>, target: Label) -> DbResult<()> {
    op(ctx, Opcode::Goto, [ZERO, Operand::Label(target), ZERO]).map(|_| ())
}

fn noop(ctx: &mut Context<'_, '_, '_>, instruction: Pc) -> DbResult<()> {
    ctx.with_vdbe(|vdbe| vdbe.code().change_to_noop(instruction))
}

fn parse_status(ctx: &mut Context<'_, '_, '_>) -> DbResult<()> {
    ctx.with_parse(|parse| {
        if let Some(error) = &parse.error {
            return Err(error.clone());
        }
        if parse.errors != 0 {
            return Err(DbError::new(ResultCode::ERROR, "SELECT compilation failed"));
        }
        Ok(())
    })
}

fn select_omit_order_by(parse: &mut Parse<'_>, select: &mut Select) -> DbResult<()> {
    parse.cleanup.try_reserve(1)?;
    let mut order = mem::take(&mut select.order_by);
    if !select.window_exprs.is_empty() {
        let mut walker = core::sqliteint::Walker {
            parse,
            context: select,
            expr_callback: Some(|w, expr| {
                if expr.flags.contains(ExprFlags::WIN_FUNC) {
                    if let ExprDetail::Window(window) = &expr.detail {
                        window::window_unlink(w.context, window);
                    }
                }
                core::sqliteint::WalkControl::Continue
            }),
            select_callback: None,
            select_exit: None,
            depth: 0,
            code: 0,
            flags: 0,
        };
        walk_expr_list(&mut walker, &mut order);
    }
    parse.cleanup.push(ParseCleanup::new(move || drop(order)));
    Ok(())
}

fn sqlite3_copy_sort_order(target: &mut ExprList, source: Option<&ExprList>) -> bool {
    let Some(source) = source.filter(|source| source.0.len() == target.0.len()) else {
        return false;
    };
    for (target, source) in target.0.iter_mut().zip(&source.0) {
        target.sort_flags = SortFlags(source.sort_flags.0 & SortFlags::DESC.0);
    }
    true
}

fn can_ignore_distinct(dest: &SelectDest, limit: Option<&Expr>) -> bool {
    match dest.kind {
        SelectDestKind::Exists => limit.is_some_and(|limit| limit.right.is_none()),
        SelectDestKind::Discard => limit.is_none(),
        _ => dest.ignorable_distinct(),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SelectEmission {
    Emitted,
    Ignored,
    // A streaming arm was ignored after an earlier arm emitted a row path.
    Stopped,
}

/// Emit a SELECT into the current draft without consuming its syntax tree.
pub(crate) fn sqlite3_select<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    dest: &mut SelectDest,
) -> DbResult<SelectEmission> {
    select_with_stream_parent(ctx, lowerer, select, dest, &mut None)
}

pub(super) fn select_with_stream_parent<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    dest: &mut SelectDest,
    stream_parent: &mut Option<Pc>,
) -> DbResult<SelectEmission> {
    ctx.with_vdbe(|_| Ok(()))?;
    parse_status(ctx)?;
    match auth_check(ctx, SQLITE_SELECT, None, None, None)? {
        AuthorizerDecision::Allow => {}
        AuthorizerDecision::Ignore => return Ok(SelectEmission::Ignored),
        AuthorizerDecision::Deny => {
            parse_status(ctx)?;
            return Err(DbError::new(ResultCode::AUTH, "not authorized"));
        }
    }
    let parent = ctx.explain_parent();
    let result = emit_select(ctx, lowerer, select, dest, stream_parent);
    ctx.tail().explain_pc = parent;
    result
}

fn emit_select<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    dest: &mut SelectDest,
    stream_parent: &mut Option<Pc>,
) -> DbResult<SelectEmission> {
    let order_matters = !dest.ignorable_order_by();
    if !order_matters && !select.order_by.0.is_empty() {
        ctx.with_parse(|parse| select_omit_order_by(parse, select))?;
    }
    if can_ignore_distinct(dest, select.limit.as_ref()) {
        select.flags.remove(SelectFlags::DISTINCT);
    }
    select_prep(
        ctx,
        &mut lowerer.0,
        select,
        &mut ResolverScopes::default(),
        None,
    )?;
    if select.flags.contains(SelectFlags::UPDATE_FROM_SRC_CHECK) {
        let target = select
            .source
            .0
            .first()
            .ok_or_else(|| internal("UPDATE FROM has no target"))?;
        if same_src_alias(target, &select.source) {
            let name = target
                .alias
                .as_deref()
                .or(target.name.as_deref())
                .ok_or_else(|| internal("UPDATE FROM target has no name"))?;
            return Err(named_error(
                b"target object/alias may not appear in FROM clause: ",
                name,
            )?);
        }
        select.flags.remove(SelectFlags::UPDATE_FROM_SRC_CHECK);
    }
    if dest.kind == SelectDestKind::Output {
        generate_column_names(ctx, &mut lowerer.0, select)?;
    }
    let window = window::window_rewrite(ctx, &mut lowerer.0, select)?;
    let aggregate = select.flags.contains(SelectFlags::AGGREGATE);
    let disabled = ctx.connection().disabled_optimizations;
    rewrite_sources(ctx, &mut lowerer.0, select, disabled)?;
    if select.prior.is_some() {
        return multi_select(lowerer, ctx, select, dest, stream_parent);
    }
    if select.flags.contains(SelectFlags::UPDATE_FROM) && !aggregate {
        // Flattening must substitute references inside the RHS before it moves to a slot.
        bind_vector_assignments(ctx, &mut select.result, |expr| {
            ExprEmitServices::duplicate_expr(&mut lowerer.0, expr)
        })?;
    }
    if Optimization::ExistsToJoin.enabled(disabled) && ctx.with_parse(|p| Ok(p.has_exists))? {
        exists_to_join(ctx, &lowerer.0, select)?;
    }
    if Optimization::PropagateConst.enabled(disabled)
        && select
            .predicate
            .as_ref()
            .is_some_and(|expr| expr.op == ExprOp::Token(TK_AND))
    {
        propagate_constants(ctx, &mut lowerer.0, select)?;
    }
    if Optimization::QueryFlattener.both_enabled(Optimization::CountOfView, disabled) {
        let depth_limit = ctx.connection().limits[EXPR_DEPTH_LIMIT];
        count_of_view_optimization(select, depth_limit, |expr| {
            ExprEmitServices::duplicate_expr(&mut lowerer.0, expr)
        })?;
    }
    emit_sources(ctx, lowerer, select, disabled)?;

    // Flattening can lift an ORDER BY into the tree even when the destination ignores it.
    let intent = distinct_intent(&mut lowerer.0, select, order_matters, disabled)?;
    let mut output = Output {
        dest,
        sort: if order_matters {
            open_sort(ctx, &mut lowerer.0, select)?
        } else {
            None
        },
        distinct: None,
        intent,
    };
    if output.dest.kind == SelectDestKind::EphemeralTable {
        let cursor = CursorId(
            u32::try_from(output.dest.parameter)
                .map_err(|_| internal("invalid SELECT destination cursor"))?,
        );
        op(
            ctx,
            Opcode::OpenEphemeral,
            [Cursor(cursor), Int(count(select.result.0.len())?), ZERO],
        )?;
        if select.flags.contains(SelectFlags::NESTED_FROM) {
            trim_nested_result(&mut select.result);
        }
    }
    let end = label(ctx)?;
    if !select.flags.contains(SelectFlags::FIXED_LIMIT) {
        select.row_estimate = 320;
    }
    compute_limit_registers(ctx, &mut lowerer.0, select, Operand::Label(end))?;
    if select.limit_register.is_none() {
        if let Some(sort) = &mut output.sort {
            ctx.with_vdbe(|vdbe| vdbe.code().change_opcode(sort.open, Opcode::SorterOpen))?;
            sort.storage = SortStorage::Sorter;
        }
    }
    output.distinct = open_distinct(ctx, select)?;
    if aggregate || !select.group_by.0.is_empty() {
        emit_aggregate(ctx, lowerer, select, &mut output, disabled)?;
    } else {
        emit_scan(ctx, lowerer, select, &mut output, window)?;
    }
    if output
        .distinct
        .is_some_and(|distinct| distinct.mode == DistinctMode::Unordered)
    {
        explain_temp_table(ctx, b"DISTINCT")?;
    }
    if let Some(sort) = &output.sort {
        generate_sort_tail(ctx, select, sort, output.dest)?;
    }
    ctx.resolve_label(end)?;
    parse_status(ctx)?;
    Ok(SelectEmission::Emitted)
}

fn named_error(prefix: &[u8], name: &[u8]) -> DbResult<DbError> {
    let mut message = Vec::new();
    message.try_reserve(prefix.len().saturating_add(name.len()))?;
    message.extend_from_slice(prefix);
    message.extend_from_slice(name);
    Ok(DbError::from_bytes(ResultCode::ERROR, message))
}

fn rewrite_sources<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
    disabled: u64,
) -> DbResult<()> {
    let mut i = 0;
    while i < select.source.0.len() && select.prior.is_none() {
        if Optimization::SimplifyJoin.enabled(disabled) {
            simplify_join(ctx, services, select, i)?;
        }
        let source = &select.source.0[i];
        let SourceBinding::Subquery(sub) = &source.binding else {
            i += 1;
            continue;
        };
        let id = source
            .table
            .ok_or_else(|| internal("subquery has no table"))?;
        let fields = sub.select.result.0.len();
        let table = SelectOutputCatalog::table(services, ctx, id)?;
        if table.columns.len() != fields {
            let prefix = format!("expected {} columns for '", table.columns.len());
            let suffix = format!("' but got {fields}");
            let mut message = Vec::new();
            message.try_reserve(
                prefix
                    .len()
                    .saturating_add(table.name.len())
                    .saturating_add(suffix.len()),
            )?;
            message.extend_from_slice(prefix.as_bytes());
            message.extend_from_slice(&table.name);
            message.extend_from_slice(suffix.as_bytes());
            let error = DbError::from_bytes(ResultCode::ERROR, message);
            record_error(ctx, error.clone())?;
            return Err(error);
        }
        let materialized = source
            .cte_use
            .map(|id| ctx.cte_use(id))
            .transpose()?
            .is_some_and(|cte| cte.materialization == Materialization::Yes);
        if materialized || sub.select.flags.contains(SelectFlags::AGGREGATE) {
            i += 1;
            continue;
        }
        let omit = Optimization::OmitOrderBy.enabled(disabled)
            && subquery_order_is_redundant(select, &sub.select);
        let SourceBinding::Subquery(sub) = &mut select.source.0[i].binding else {
            return Err(internal("missing SELECT source subquery"));
        };
        if omit {
            ctx.with_parse(|parse| select_omit_order_by(parse, &mut sub.select))?;
        }
        let skip_flatten = !sub.select.order_by.0.is_empty()
            && i == 0
            && select.flags.contains(SelectFlags::COMPLEX_RESULT)
            && select.source.0.get(1).is_none_or(|right| {
                right
                    .join
                    .intersects(JoinType::OUTER.union(JoinType::CROSS))
            });
        if !skip_flatten && Optimization::QueryFlattener.enabled(disabled) {
            let aggregate = select.flags.contains(SelectFlags::AGGREGATE);
            if flatten_subquery(ctx, services, select, i, aggregate)? {
                parse_status(ctx)?;
                i = 0;
                continue;
            }
        }
        i += 1;
    }
    Ok(())
}

fn subquery_order_is_redundant(parent: &Select, sub: &Select) -> bool {
    !sub.order_by.0.is_empty()
        && (!parent.order_by.0.is_empty() || parent.source.0.len() > 1)
        && sub.limit.is_none()
        && !sub
            .flags
            .intersects(SelectFlags::ORDER_BY_REQUIRED.union(SelectFlags::RECURSIVE))
        && !parent.flags.contains(SelectFlags::ORDER_BY_REQUIRED)
}

fn simplify_join<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    services: &mut S,
    select: &mut Select,
    i: usize,
) -> DbResult<()> {
    let item = &mut select.source.0[i];
    let join = item.join;
    if !join.intersects(JoinType::LEFT.union(JoinType::LEFT_OF_RIGHT_JOIN))
        || select.predicate.is_none()
    {
        return Ok(());
    }
    let cursor = item
        .cursor
        .ok_or_else(|| internal("outer join has no cursor"))?;
    // The proof must not assume an unrecognized virtual table expression is null rejecting.
    let mut virtual_tables = Vec::new();
    virtual_tables.try_reserve(select.source.0.len())?;
    for source in &select.source.0 {
        if let Some(id) = source.table {
            virtual_tables.push((
                id,
                SelectOutputCatalog::table(services, ctx, id)?.is_virtual(),
            ));
        }
    }
    let left_of_right = join.contains(JoinType::LEFT_OF_RIGHT_JOIN);
    if !expr_implies_non_null_row(select.predicate.as_ref(), cursor, left_of_right, |id| {
        virtual_tables
            .iter()
            .find(|(table, _)| *table == id)
            .is_none_or(|(_, is_virtual)| *is_virtual)
    }) {
        return Ok(());
    }
    if join.contains(JoinType::LEFT) {
        let item = &mut select.source.0[i];
        if join.contains(JoinType::RIGHT) {
            item.join.remove(JoinType::LEFT);
        } else {
            item.join.remove(JoinType::LEFT.union(JoinType::OUTER));
            if let Some(predicate) = &mut select.predicate {
                unset_join_expr(predicate, Some(cursor), false);
            }
        }
    }
    if left_of_right {
        for item in &mut select.source.0[i + 1..] {
            if item.join.contains(JoinType::RIGHT) {
                if item.join.contains(JoinType::LEFT) {
                    item.join.remove(JoinType::RIGHT);
                } else {
                    item.join.remove(JoinType::RIGHT.union(JoinType::OUTER));
                    if let Some(predicate) = &mut select.predicate {
                        unset_join_expr(
                            predicate,
                            Some(
                                item.cursor
                                    .ok_or_else(|| internal("outer join has no cursor"))?,
                            ),
                            true,
                        );
                    }
                }
            }
        }
        for j in (0..select.source.0.len()).rev() {
            let item = &mut select.source.0[j];
            item.join.remove(JoinType::LEFT_OF_RIGHT_JOIN);
            let join = item.join;
            if !join.intersects(JoinType::LEFT.union(JoinType::RIGHT)) {
                let cursor = item.cursor.ok_or_else(|| internal("join has no cursor"))?;
                if let Some(predicate) = &mut select.predicate {
                    ctx.with_parse(|parse| {
                        clear_outer_on_expr(parse, predicate, cursor);
                        Ok(())
                    })?;
                }
                unwrap_if_null_row(select, cursor)?;
            }
            if join.contains(JoinType::RIGHT) {
                break;
            }
        }
    }
    Ok(())
}

fn authorize_source(ctx: &mut Context<'_, '_, '_>, source: &SrcItem) -> DbResult<()> {
    let Some(name) = source.name.as_deref().filter(|_| source.col_used == 0) else {
        return Ok(());
    };
    let mut database_copy = Vec::new();
    let database = match &source.binding {
        SourceBinding::FixedSchema(id) if ctx.has_authorizer() => {
            let connection = ctx.connection();
            let db = connection
                .databases
                .iter()
                .find(|db| db.schema == *id)
                .ok_or_else(|| internal("SELECT source schema is not attached"))?;
            database_copy.try_reserve_exact(db.schema_name.len())?;
            database_copy.extend_from_slice(&db.schema_name);
            Some(database_copy.as_slice())
        }
        SourceBinding::Database(name) => Some(name.as_ref()),
        _ => None,
    };
    auth_check(ctx, SQLITE_READ, Some(name), Some(b""), database)?;
    Ok(())
}

fn emit_sources<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    disabled: u64,
) -> DbResult<()> {
    for i in 0..select.source.0.len() {
        let source = &select.source.0[i];
        authorize_source(ctx, source)?;
        let SourceBinding::Subquery(sub) = &source.binding else {
            continue;
        };
        // A latched SQL error skips nested SELECT codegen, not later FROM reads.
        if ctx.with_parse(|parse| Ok(parse.errors != 0 || parse.error.is_some()))? {
            continue;
        }
        if sub.materialize_entry.is_some() {
            continue;
        }
        let cte = source.cte_use.map(|id| ctx.cte_use(id)).transpose()?;
        let push_down =
            cte.is_none_or(|cte| cte.materialization != Materialization::Yes && cte.uses < 2);
        let height = select_expr_height(select);
        let saved_height = ctx.tail().expression_height;
        ctx.tail().expression_height = saved_height
            .checked_add(height)
            .ok_or_else(|| DbError::new(ResultCode::ERROR, "SELECT expression depth overflow"))?;
        let result = (|| {
            if push_down && Optimization::PushDown.enabled(disabled) {
                push_down_where_terms(ctx, &mut lowerer.0, select, i)?;
                parse_status(ctx)?;
            }
            if Optimization::NullUnusedCols.enabled(disabled) {
                disable_unused_subquery_result_columns(&mut select.source.0[i])?;
            }
            let name = select.source.0[i].name.as_deref().map(Arc::from);
            let saved = auth_context_push(ctx.tail(), name);
            let result = emit_subquery(ctx, lowerer, select, i, disabled);
            auth_context_pop(ctx.tail(), saved);
            result
        })();
        ctx.tail().expression_height = saved_height;
        match result {
            Err(error) if !ctx.is_latched_sql_error(&error) => return Err(error),
            _ => {}
        }
    }
    parse_status(ctx)
}

fn explain_subquery(ctx: &mut Context<'_, '_, '_>, prefix: &[u8], name: &[u8]) -> DbResult<()> {
    if ctx.explain_mode() == 2 {
        let mut detail = Vec::new();
        detail.try_reserve(prefix.len().saturating_add(name.len()))?;
        detail.extend_from_slice(prefix);
        detail.extend_from_slice(name);
        ctx.with_vdbe(|vdbe| vdbe.explain(true, false, Arc::from(detail)))?;
    }
    Ok(())
}

fn compile_subquery<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    dest: &mut SelectDest,
    prefix: &[u8],
    name: &[u8],
) -> DbResult<SelectEmission> {
    let parent = ctx.explain_parent();
    explain_subquery(ctx, prefix, name)?;
    let result = sqlite3_select(ctx, lowerer, select, dest);
    ctx.tail().explain_pc = parent;
    result
}

fn emit_subquery<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    i: usize,
    disabled: u64,
) -> DbResult<()> {
    let source = &select.source.0[i];
    let cursor = source
        .cursor
        .ok_or_else(|| internal("subquery has no cursor"))?;
    let table = source
        .table
        .ok_or_else(|| internal("subquery has no table"))?;
    let cte_id = source.cte_use;
    let coroutine = from_clause_term_can_be_coroutine(
        &select.source,
        i,
        select.flags,
        disabled,
        |id| ctx.cte_use(id),
        |id| lowerer.0.database_for_view(ctx, id),
    )?;
    let shared_cte = if !coroutine {
        cte_id
            .map(|id| ctx.cte_use(id))
            .transpose()?
            .and_then(|cte| {
                cte.materialize_entry
                    .map(|entry| (entry, cte.return_register, cte.cursor, cte.row_estimate))
            })
    } else {
        None
    };
    let shared_view = if !coroutine && shared_cte.is_none() {
        is_self_join_view(source, &select.source.0[..i], |id| {
            lowerer.0.database_for_view(ctx, id)
        })?
        .map(|prior| {
            let SourceBinding::Subquery(sub) = &prior.binding else {
                return Err(internal("view has no SELECT"));
            };
            Ok((
                prior.cursor.ok_or_else(|| internal("view has no cursor"))?,
                sub.materialize_entry,
                sub.return_register,
                sub.select.row_estimate,
            ))
        })
        .transpose()?
    } else {
        None
    };
    let mut explain_name = Vec::new();
    if ctx.explain_mode() == 2 && shared_cte.is_none() && shared_view.is_none() {
        append_source_name(&mut explain_name, source, ExplainSourceName::NameFirst)?;
    }
    let source = &mut select.source.0[i];
    let SourceBinding::Subquery(sub) = &mut source.binding else {
        return Err(internal("missing source subquery"));
    };
    if coroutine {
        let ret = ctx.alloc_registers(ONE)?;
        let skip = label(ctx)?;
        let init = op(
            ctx,
            Opcode::InitCoroutine,
            [Reg(ret), Operand::Label(skip), ZERO],
        )?;
        let entry = pc(ctx)?;
        ctx.with_vdbe(|vdbe| {
            vdbe.code().instruction_mut(init)?.p3 = Address(entry);
            Ok(())
        })?;
        sub.return_register = Some(ret);
        sub.materialize_entry = Some(entry);
        let mut dest =
            select_dest_init(SelectDestKind::Coroutine, Operand::Register(ret).as_i32()?);
        let emission = compile_subquery(
            ctx,
            lowerer,
            &mut sub.select,
            &mut dest,
            b"CO-ROUTINE ",
            &explain_name,
        )?;
        if emission == SelectEmission::Ignored {
            let columns = SelectOutputCatalog::table(&mut lowerer.0, ctx, table)?
                .columns
                .len();
            dest.first_register = Some(alloc(ctx, columns)?);
        }
        lowerer
            .0
            .set_subquery_row_estimate(ctx, table, sub.select.row_estimate)?;
        source.via_coroutine = true;
        sub.result_register = dest.first_register;
        ctx.with_vdbe(|vdbe| vdbe.end_coroutine(ret))?;
        ctx.resolve_label(skip)?;
    } else if let Some((entry, ret, original, estimate)) = shared_cte {
        let once = label(ctx)?;
        op(ctx, Opcode::Once, [ZERO, Operand::Label(once), ZERO])?;
        let ret = ret.ok_or_else(|| internal("materialized CTE has no return register"))?;
        let original = original.ok_or_else(|| internal("materialized CTE has no cursor"))?;
        op(ctx, Opcode::Gosub, [Reg(ret), Address(entry), ZERO])?;
        if cursor != original {
            op(
                ctx,
                Opcode::OpenDup,
                [Cursor(cursor), Cursor(original), ZERO],
            )?;
        }
        ctx.resolve_label(once)?;
        if cursor != original {
            op(ctx, Opcode::NullRow, [Cursor(cursor), ZERO, ZERO])?;
        }
        sub.select.row_estimate = estimate;
    } else if let Some((original, entry, ret, estimate)) = shared_view {
        if let Some(entry) = entry {
            let ret = ret.ok_or_else(|| internal("materialized view has no return register"))?;
            op(ctx, Opcode::Gosub, [Reg(ret), Address(entry), ZERO])?;
        }
        op(
            ctx,
            Opcode::OpenDup,
            [Cursor(cursor), Cursor(original), ZERO],
        )?;
        sub.select.row_estimate = estimate;
    } else {
        let ret = ctx.alloc_registers(ONE)?;
        let skip = label(ctx)?;
        goto(ctx, skip)?;
        let entry = pc(ctx)?;
        let once = if source.correlated {
            None
        } else {
            Some(label(ctx)?)
        };
        if let Some(once) = once {
            op(ctx, Opcode::Once, [ZERO, Operand::Label(once), ZERO])?;
        }
        sub.return_register = Some(ret);
        sub.materialize_entry = Some(entry);
        source.materialized = true;
        let mut dest = select_dest_init(SelectDestKind::EphemeralTable, Cursor(cursor).as_i32()?);
        let emission = compile_subquery(
            ctx,
            lowerer,
            &mut sub.select,
            &mut dest,
            b"MATERIALIZE ",
            &explain_name,
        )?;
        if emission == SelectEmission::Ignored {
            let columns = SelectOutputCatalog::table(&mut lowerer.0, ctx, table)?
                .columns
                .len();
            op(
                ctx,
                Opcode::OpenEphemeral,
                [Cursor(cursor), Int(count(columns)?), ZERO],
            )?;
        }
        lowerer
            .0
            .set_subquery_row_estimate(ctx, table, sub.select.row_estimate)?;
        if let Some(once) = once {
            ctx.resolve_label(once)?;
        }
        op(ctx, Opcode::Return, [Reg(ret), Address(entry), ZERO])?;
        ctx.resolve_label(skip)?;
        ctx.with_parse(|p| {
            clear_temp_reg_cache(p);
            Ok(())
        })?;
        if let Some(id) = cte_id.filter(|_| !source.correlated) {
            let cte = ctx.cte_use_mut(id)?;
            cte.materialize_entry = Some(entry);
            cte.return_register = Some(ret);
            cte.cursor = Some(cursor);
            cte.row_estimate = sub.select.row_estimate;
        }
    }
    Ok(())
}

fn distinct_intent<S: SelectEmitServices>(
    services: &mut S,
    select: &mut Select,
    order_matters: bool,
    disabled: u64,
) -> DbResult<DistinctIntent> {
    if !select.flags.contains(SelectFlags::DISTINCT) {
        return Ok(DistinctIntent::None);
    }
    if order_matters
        && !select.flags.contains(SelectFlags::AGGREGATE)
        && !select.order_by.0.is_empty()
        && sqlite3_copy_sort_order(&mut select.result, Some(&select.order_by))
        && expr_list_compare(Some(&select.result), Some(&select.order_by), None)?
            == ExprListComparison::Equal
        && Optimization::GroupByOrder.enabled(disabled)
        && select.window_exprs.is_empty()
    {
        let mut group = window::WindowAst::duplicate_list(services, &select.result)?;
        for (i, term) in group.0.iter_mut().enumerate() {
            let result_column = u16::try_from(i + 1)
                .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many GROUP BY terms"))?;
            term.reference = ExprListRef::OrderBy {
                result_column,
                alias: 0,
            };
        }
        select.group_by = group;
        select.flags.remove(SelectFlags::DISTINCT);
        select.flags.insert(SelectFlags::AGGREGATE);
        return Ok(DistinctIntent::DistinctAndOrderBy);
    }
    Ok(DistinctIntent::Distinct)
}

fn open_sort<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    services: &mut S,
    select: &Select,
) -> DbResult<Option<SortCtx>> {
    if select.order_by.0.is_empty() {
        return Ok(None);
    }
    let keys = key_info_from_expr_list(ctx, &select.order_by, 0, select.result.0.len())?;
    let cursor = ctx.alloc_cursors(ONE)?;
    let fields = count(select.order_by.0.len())?
        .checked_add(count(select.result.0.len())?)
        .and_then(|n| n.checked_add(1))
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many ORDER BY fields"))?;
    let open = emit(
        ctx,
        Opcode::OpenEphemeral,
        [Cursor(cursor), Int(fields), ZERO],
        P4::KeyInfo(keys),
        0,
    )?;
    let order = window::WindowAst::duplicate_list(services, &select.order_by)?;
    Ok(Some(SortCtx::new(
        order,
        cursor,
        open,
        SortStorage::Ephemeral,
    )))
}

fn trim_nested_result(result: &mut ExprList) {
    while result.0.len() > 1 && result.0.last().is_some_and(|item| !item.used) {
        result.0.pop();
    }
    for item in &mut result.0 {
        if !item.used {
            item.expr = Expr::new(ExprOp::Token(TK_NULL), item.expr.origin);
        }
    }
}

fn open_distinct(ctx: &mut Context<'_, '_, '_>, select: &Select) -> DbResult<Option<DistinctCtx>> {
    if !select.flags.contains(SelectFlags::DISTINCT) {
        return Ok(None);
    }
    let cursor = ctx.alloc_cursors(ONE)?;
    let key = key_info_from_expr_list(ctx, &select.result, 0, 0)?;
    let open = emit(
        ctx,
        Opcode::OpenEphemeral,
        [Cursor(cursor), ZERO, ZERO],
        P4::KeyInfo(key),
        u16::from(BTREE_UNORDERED),
    )?;
    Ok(Some(DistinctCtx {
        mode: DistinctMode::Unordered,
        cursor,
        open,
    }))
}

enum Scan<'a> {
    Rows(Option<&'a ExprList>),
    Groups,
    Ungrouped(Option<&'a ExprList>),
}

fn begin_scan<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    scan: Scan<'_>,
    aggregate_distinct: Option<&ExprList>,
    flags: WhereFlags,
) -> DbResult<WhereInfo> {
    // WHERE needs a mutable source list and a read-only view of the entire
    // query (including sources for vtab LIMIT and covering-index analysis).
    let mut snapshot = Vec::new();
    snapshot.try_reserve_exact(select.source.0.len())?;
    for source in &select.source.0 {
        snapshot.push(lowerer.0.duplicate_source(source)?);
    }
    let mut source = mem::replace(&mut select.source, SrcList(snapshot));
    let (order_by, result) = match scan {
        Scan::Rows(order) => (order, Some(&select.result)),
        Scan::Groups => (Some(&select.group_by), aggregate_distinct),
        Scan::Ungrouped(order) => (order, aggregate_distinct),
    };
    let where_info = where_begin(
        ctx,
        lowerer,
        WhereBegin {
            source: &mut source,
            predicate: select.predicate.as_ref(),
            order_by,
            result,
            select: Some(select),
            options: WherePlanOptions {
                select: select.id,
                flags,
                auxiliary: if flags.contains(WhereFlags::USE_LIMIT) {
                    WhereAuxiliary::LimitEstimate(select.row_estimate)
                } else {
                    WhereAuxiliary::None
                },
            },
        },
    );
    select.source = source;
    where_info
}

struct WindowScan<'a, S> {
    lowerer: &'a mut WhereLowerer<S>,
    source: &'a SrcList,
    info: Option<WhereInfo>,
    values: core::vdbemem::ValueSettings,
}

impl<S: SelectEmitServices> WindowCodeHost for WindowScan<'_, S> {
    fn key_info(&mut self, ctx: &mut Context<'_, '_, '_>, list: &ExprList) -> DbResult<KeyInfo> {
        let key = key_info_from_expr_list(ctx, list, 0, 0)?;
        Arc::try_unwrap(key).map_err(|_| internal("new window key is shared"))
    }

    fn expr(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        expr: &Expr,
        target: Register,
    ) -> DbResult<()> {
        ExprEmitter::new(ctx, &mut self.lowerer.0).expr_code_copy(expr, target)
    }

    fn where_end(&mut self, ctx: &mut Context<'_, '_, '_>) -> DbResult<()> {
        let info = self
            .info
            .take()
            .ok_or_else(|| internal("window has no WHERE scan"))?;
        where_end(ctx, self.lowerer, self.source, info)
    }

    fn values(&self) -> &dyn ValueEnvironment {
        &self.values
    }
}

struct Output<'a> {
    dest: &'a mut SelectDest,
    sort: Option<SortCtx>,
    distinct: Option<DistinctCtx>,
    intent: DistinctIntent,
}

fn emit_scan<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    output: &mut Output<'_>,
    mut window: Option<WindowPlan>,
) -> DbResult<()> {
    let values = core::vdbemem::ValueSettings {
        length_limit: ctx.connection().limits[0].max(0) as usize,
        ..Default::default()
    };
    if let Some(window) = &mut window {
        let mut host = WindowScan {
            lowerer,
            source: &select.source,
            info: None,
            values,
        };
        window::window_code_init(ctx, &mut host, window)?;
    }
    let mut flags = WhereFlags::ORDER_BY_NORMAL;
    if output.distinct.is_some() {
        flags.insert(WhereFlags::WANT_DISTINCT);
    }
    if select.flags.contains(SelectFlags::FIXED_LIMIT) {
        flags.insert(WhereFlags::USE_LIMIT);
    }
    let info = begin_scan(
        ctx,
        lowerer,
        select,
        Scan::Rows(output.sort.as_ref().map(|sort| &sort.order_by)),
        None,
        flags,
    )?;
    let rows = where_output_row_count(&info);
    if rows < select.row_estimate {
        select.row_estimate = if matches!(
            output.dest.kind,
            SelectDestKind::DistinctFifo | SelectDestKind::DistinctQueue
        ) {
            rows.wrapping_sub(30)
        } else {
            rows
        };
    }
    if let Some(distinct) = &mut output.distinct {
        let mode = where_is_distinct(&info);
        if mode != DistinctMode::Noop {
            distinct.mode = mode;
        }
    }
    if let Some(order) = &mut output.sort {
        order.order_satisfied = where_is_ordered(&info) as usize;
        if order.order_satisfied == order.order_by.0.len() {
            noop(ctx, order.open)?;
            output.sort = None;
        } else if window.is_none() {
            let Operand::Label(rejected) = where_order_by_limit_opt_label(&info)? else {
                return Err(internal("ORDER BY LIMIT target is not a label"));
            };
            order.rejected = Some(rejected);
        }
    }
    if let Some(window) = window {
        let body = label(ctx)?;
        let scan = label(ctx)?;
        let next = label(ctx)?;
        let end = label(ctx)?;
        let ret = ctx.alloc_registers(ONE)?;
        // The window code accepts a concrete Gosub address. A forward
        // trampoline leaves the continuation register set by that Gosub.
        goto(ctx, scan)?;
        let entry = pc(ctx)?;
        goto(ctx, body)?;
        ctx.resolve_label(scan)?;
        let mut host = WindowScan {
            lowerer,
            source: &select.source,
            info: Some(info),
            values,
        };
        window::window_code_step(ctx, &mut host, &window, ret, entry)?;
        goto(ctx, end)?;
        ctx.resolve_label(body)?;
        select_inner_loop(
            ctx,
            &mut lowerer.0,
            select,
            output.dest,
            SelectLoop {
                source: None,
                sort: output.sort.as_mut(),
                distinct: output.distinct,
                next: Operand::Label(next),
                end: Operand::Label(end),
            },
        )?;
        ctx.resolve_label(next)?;
        op(ctx, Opcode::Return, [Reg(ret), ZERO, ZERO])?;
        ctx.resolve_label(end)?;
    } else {
        select_inner_loop(
            ctx,
            &mut lowerer.0,
            select,
            output.dest,
            SelectLoop {
                source: None,
                sort: output.sort.as_mut(),
                distinct: output.distinct,
                next: where_continue_label(&info),
                end: where_break_label(&info),
            },
        )?;
        where_end(ctx, lowerer, &select.source, info)?;
    }
    Ok(())
}

fn clear_aliases(list: &mut ExprList) {
    for term in &mut list.0 {
        if let ExprListRef::OrderBy { alias, .. } = &mut term.reference {
            *alias = 0;
        }
    }
}

fn emit_aggregate<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    output: &mut Output<'_>,
    disabled: u64,
) -> DbResult<()> {
    let grouped = !select.group_by.0.is_empty();
    let group_sorted = if grouped {
        clear_aliases(&mut select.result);
        clear_aliases(&mut select.group_by);
        select.row_estimate = select.row_estimate.min(66);
        let order_by = output.sort.as_ref().map(|sort| &sort.order_by);
        sqlite3_copy_sort_order(&mut select.group_by, order_by)
            && expr_list_compare(Some(&select.group_by), order_by, None)?
                == ExprListComparison::Equal
    } else {
        select.row_estimate = 0;
        false
    };
    let end = label(ctx)?;
    let id = lowerer.0.new_aggregate()?;
    let mut info = AggInfo {
        group_by: select.id.filter(|_| grouped),
        sorting_columns: count(select.group_by.0.len())? as u32,
        select: select.id,
        ..AggInfo::default()
    };
    {
        let services = &mut lowerer.0;
        let mut scope = AggregateScope {
            sources: &select.source,
            id,
            info: &mut info,
            group_by: grouped.then_some(&select.group_by),
            mode: AggregateAnalysisMode::Discover,
        };
        expr_analyze_agg_list(ctx, services, &mut scope, &mut select.result)?;
        if let Some(sort) = &mut output.sort {
            expr_analyze_agg_list(ctx, services, &mut scope, &mut sort.order_by)?;
        }
    }
    if grouped && select.having.is_some() && Optimization::HavingToWhere.enabled(disabled) {
        let rename = ctx.tail().mode.in_rename_object();
        let depth_limit = ctx.connection().limits[EXPR_DEPTH_LIMIT];
        having_to_where(select, rename, depth_limit, |expr, group| {
            expr_is_constant_or_group_by(ctx, &mut lowerer.0, expr, group)
        })?;
    }
    let mut scope = AggregateScope {
        sources: &select.source,
        id,
        info: &mut info,
        group_by: grouped.then_some(&select.group_by),
        mode: AggregateAnalysisMode::Discover,
    };
    if let Some(having) = &mut select.having {
        expr_analyze_aggregates(ctx, &mut lowerer.0, &mut scope, having)?;
    }
    scope.info.accumulator_columns = scope.info.columns.len();
    let min_max = match scope.info.functions.as_slice() {
        [function] if !grouped && select.having.is_none() => {
            let expr = ExprEmitServices::duplicate_expr(&mut lowerer.0, ctx.expr(function.expr)?)?;
            min_max_query(ctx, &mut lowerer.0, &expr)?
        }
        _ => None,
    };
    analyze_agg_func_args(ctx, &mut lowerer.0, &mut scope)?;
    let aggregate = AggregateRun {
        id,
        info: &mut info,
        end,
    };
    if grouped {
        group_rows(
            ctx,
            lowerer,
            select,
            output,
            aggregate,
            GroupOrder {
                matches_order_by: group_sorted,
                reuse: Optimization::GroupByOrder.enabled(disabled),
            },
        )?;
    } else {
        aggregate_one_row(ctx, lowerer, select, output, aggregate, min_max)?;
    }
    ctx.resolve_label(end)
}

fn aggregate_distinct_key<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    services: &mut S,
    info: &AggInfo,
    groups: Option<&ExprList>,
) -> DbResult<Option<ExprList>> {
    let [function] = info.functions.as_slice() else {
        return Ok(None);
    };
    if function.distinct_cursor.is_none() {
        return Ok(None);
    }
    let ExprArguments::List(args) = &ctx.expr(function.expr)?.arguments else {
        return Ok(None);
    };
    if args.0.len() != 1 {
        return Ok(None);
    }
    let mut list = window::WindowAst::duplicate_list(services, args)?;
    if let Some(groups) = groups {
        let mut groups = window::WindowAst::duplicate_list(services, groups)?;
        groups.0.try_reserve(list.0.len())?;
        groups.0.append(&mut list.0);
        list = groups;
    }
    Ok(Some(list))
}

fn patch_aggregate_distinct(
    ctx: &mut Context<'_, '_, '_>,
    info: &AggInfo,
    distinct: Vec<Option<DistinctBacking>>,
) -> DbResult<()> {
    use super::output::DistinctBacking as OutputBacking;
    for (function, backing) in info.functions.iter().zip(distinct) {
        if let Some(backing) = backing {
            let open = function
                .distinct_open
                .ok_or_else(|| internal("aggregate DISTINCT has no cursor initialization"))?;
            fix_distinct_open_eph(
                ctx,
                match backing {
                    DistinctBacking::Ephemeral(cursor) => OutputBacking::Ephemeral(cursor),
                    DistinctBacking::Previous(register) => OutputBacking::Previous(register),
                    DistinctBacking::Unique => OutputBacking::Unique,
                },
                open,
            )?;
        }
    }
    Ok(())
}

fn retain_group_key(expr: &mut Expr, register: Register) -> DbResult<()> {
    match expr.op {
        ExprOp::Token(TK_AGG_COLUMN | TK_REGISTER) | ExprOp::Register => Ok(()),
        ExprOp::Token(TK_IF_NULL_ROW) => retain_group_key(
            expr.left
                .as_deref_mut()
                .ok_or_else(|| internal("IF_NULL_ROW has no operand"))?,
            register,
        ),
        _ if expr.flags.contains(ExprFlags::UNLIKELY) => {
            if let ExprArguments::List(args) = &mut expr.arguments {
                if let Some(arg) = args.0.first_mut() {
                    return retain_group_key(&mut arg.expr, register);
                }
            }
            Err(internal("likelihood expression has no argument"))
        }
        ExprOp::Token(TK_COLLATE) if expr.flags.contains(ExprFlags::SKIP) => retain_group_key(
            expr.left
                .as_deref_mut()
                .ok_or_else(|| internal("COLLATE has no operand"))?,
            register,
        ),
        _ => expr_to_register(expr, register),
    }
}

struct AggregateRun<'a> {
    id: AggInfoId,
    info: &'a mut AggInfo,
    end: Label,
}

struct GroupOrder {
    matches_order_by: bool,
    reuse: bool,
}

fn group_rows<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    dest: &mut Output<'_>,
    AggregateRun { id, info, end }: AggregateRun<'_>,
    order: GroupOrder,
) -> DbResult<()> {
    let width = select.group_by.0.len();
    let distinct_key = aggregate_distinct_key(ctx, &mut lowerer.0, info, Some(&select.group_by))?;
    let sorter = ctx.alloc_cursors(ONE)?;
    info.sorting_index = Some(sorter);
    let key = key_info_from_expr_list(ctx, &select.group_by, 0, info.columns.len())?;
    let open = emit(
        ctx,
        Opcode::SorterOpen,
        [Cursor(sorter), Int(info.sorting_columns as i32), ZERO],
        P4::KeyInfo(Arc::clone(&key)),
        0,
    )?;
    let used = ctx.alloc_registers(ONE)?;
    let abort = ctx.alloc_registers(ONE)?;
    let output_ret = ctx.alloc_registers(ONE)?;
    let reset_ret = ctx.alloc_registers(ONE)?;
    let prev = alloc(ctx, width)?;
    let next = alloc(ctx, width)?;
    let output = label(ctx)?;
    let reset = label(ctx)?;
    op(ctx, Opcode::Integer, [ZERO, Reg(abort), ZERO])?;
    op(
        ctx,
        Opcode::Null,
        [ZERO, Reg(prev), Reg(at(prev, width - 1)?)],
    )?;
    op(
        ctx,
        Opcode::Gosub,
        [Reg(reset_ret), Operand::Label(reset), ZERO],
    )?;

    let grouping_for_distinct = matches!(dest.intent, DistinctIntent::DistinctAndOrderBy);
    let mut flags = if grouping_for_distinct {
        WhereFlags::DISTINCT_BY
    } else {
        WhereFlags::GROUP_BY
    };
    if order.matches_order_by {
        flags.insert(WhereFlags::SORT_BY_GROUP);
    }
    if distinct_key.is_some() {
        flags.insert(WhereFlags::WANT_DISTINCT.union(WhereFlags::AGG_DISTINCT));
    }
    let scan = begin_scan(
        ctx,
        lowerer,
        select,
        Scan::Groups,
        distinct_key.as_ref(),
        flags,
    )?;
    let sort_groups = where_is_ordered(&scan) as usize != width;
    let sorted_groups = order.matches_order_by && (sort_groups || where_is_sorted(&scan));
    let mode = where_is_distinct(&scan);
    let indexed = ctx.with_parse(|p| Ok(!p.indexed_exprs.is_empty()))?;
    if indexed {
        let mut scope = AggregateScope {
            sources: &select.source,
            id,
            info,
            group_by: Some(&select.group_by),
            mode: AggregateAnalysisMode::Arguments,
        };
        optimize_aggregate_use_of_indexed_expr(ctx, &mut lowerer.0, &mut scope)?;
    }
    assign_aggregate_registers(ctx, info)?;
    let (sorted_input, scan) = if sort_groups {
        let purpose: &[u8] = if grouping_for_distinct {
            b"DISTINCT"
        } else {
            b"GROUP BY"
        };
        explain_temp_table(ctx, purpose)?;
        let ncol = emit_group_sort_row(ctx, &mut lowerer.0, select, id, info, sorter)?;
        where_end(ctx, lowerer, &select.source, scan)?;
        let pseudo = ctx.alloc_cursors(ONE)?;
        let record = ctx.alloc_registers(ONE)?;
        op(
            ctx,
            Opcode::OpenPseudo,
            [Cursor(pseudo), Reg(record), Int(ncol)],
        )?;
        op(
            ctx,
            Opcode::SorterSort,
            [Cursor(sorter), Operand::Label(end), ZERO],
        )?;
        info.sorting_pseudo_table = Some(pseudo);
        info.use_sorting_index = true;
        (Some((pseudo, record)), None)
    } else {
        (None, Some(scan))
    };
    if indexed {
        aggregate_convert_indexed_expr_ref_to_column(ctx, id, info, &lowerer.0)?;
    }
    if sorted_groups && order.reuse {
        if let Some(sort) = dest.sort.take() {
            noop(ctx, sort.open)?;
        }
    }
    let top = pc(ctx)?;
    if let Some((pseudo, record)) = sorted_input {
        op(
            ctx,
            Opcode::SorterData,
            [Cursor(sorter), Reg(record), Cursor(pseudo)],
        )?;
    }
    for (j, term) in select.group_by.0.iter().enumerate() {
        let target = at(next, j)?;
        if let Some((pseudo, _)) = sorted_input {
            op(
                ctx,
                Opcode::Column,
                [Cursor(pseudo), Int(count(j)?), Reg(target)],
            )?;
        } else {
            ExprEmitter::new(ctx, &mut lowerer.0).expr_code(Some(&term.expr), target)?;
        }
        if let ExprListRef::OrderBy { result_column, .. } = term.reference {
            if let Some(i) = result_column.checked_sub(1) {
                let result = select
                    .result
                    .0
                    .get_mut(usize::from(i))
                    .ok_or_else(|| internal("GROUP BY result reference is out of range"))?;
                retain_group_key(&mut result.expr, at(prev, j)?)?;
            }
        }
    }
    emit(
        ctx,
        Opcode::Compare,
        [Reg(prev), Reg(next), Int(count(width)?)],
        P4::KeyInfo(key),
        0,
    )?;
    let change = label(ctx)?;
    let same = label(ctx)?;
    op(
        ctx,
        Opcode::Jump,
        [
            Operand::Label(change),
            Operand::Label(same),
            Operand::Label(change),
        ],
    )?;
    ctx.resolve_label(change)?;
    op(
        ctx,
        Opcode::Gosub,
        [Reg(output_ret), Operand::Label(output), ZERO],
    )?;
    op(
        ctx,
        Opcode::Move,
        [Reg(next), Reg(prev), Int(count(width)?)],
    )?;
    op(ctx, Opcode::IfPos, [Reg(abort), Operand::Label(end), ZERO])?;
    op(
        ctx,
        Opcode::Gosub,
        [Reg(reset_ret), Operand::Label(reset), ZERO],
    )?;
    ctx.resolve_label(same)?;

    // Argument code may recursively lower expressions referring to this aggregate.
    info.direct_mode = true;
    lowerer.0.publish_aggregate(id, info)?;
    let backing = update_accumulator(ctx, id, info, &mut lowerer.0, Some(used), mode)?;
    op(ctx, Opcode::Integer, [Int(1), Reg(used), ZERO])?;
    if let Some(scan) = scan {
        where_end(ctx, lowerer, &select.source, scan)?;
        noop(ctx, open)?;
    } else {
        op(
            ctx,
            Opcode::SorterNext,
            [Cursor(sorter), Address(top), ZERO],
        )?;
    }
    op(
        ctx,
        Opcode::Gosub,
        [Reg(output_ret), Operand::Label(output), ZERO],
    )?;
    goto(ctx, end)?;

    let set_abort = label(ctx)?;
    let return_row = label(ctx)?;
    let have_row = label(ctx)?;
    ctx.resolve_label(set_abort)?;
    op(ctx, Opcode::Integer, [Int(1), Reg(abort), ZERO])?;
    ctx.resolve_label(return_row)?;
    op(ctx, Opcode::Return, [Reg(output_ret), ZERO, ZERO])?;
    ctx.resolve_label(output)?;
    op(
        ctx,
        Opcode::IfPos,
        [Reg(used), Operand::Label(have_row), ZERO],
    )?;
    goto(ctx, return_row)?;
    ctx.resolve_label(have_row)?;
    lowerer.0.publish_aggregate(id, info)?;
    finalize_agg_functions(ctx, info)?;
    if let Some(having) = &select.having {
        ExprEmitter::new(ctx, &mut lowerer.0).expr_if_false(
            having,
            Operand::Label(return_row),
            true,
        )?;
    }
    select_inner_loop(
        ctx,
        &mut lowerer.0,
        select,
        dest.dest,
        SelectLoop {
            source: None,
            sort: dest.sort.as_mut(),
            distinct: dest.distinct,
            next: Operand::Label(return_row),
            end: Operand::Label(set_abort),
        },
    )?;
    goto(ctx, return_row)?;
    ctx.resolve_label(reset)?;
    reset_accumulator(ctx, info)?;
    op(ctx, Opcode::Integer, [ZERO, Reg(used), ZERO])?;
    op(ctx, Opcode::Return, [Reg(reset_ret), ZERO, ZERO])?;
    patch_aggregate_distinct(ctx, info, backing)
}

fn emit_group_sort_row<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    services: &mut S,
    select: &Select,
    id: AggInfoId,
    info: &mut AggInfo,
    sorter: CursorId,
) -> DbResult<i32> {
    let keys = select.group_by.0.len();
    let payload = info
        .columns
        .iter()
        .filter(|col| col.sorter_column >= keys as i32)
        .count();
    let fields = keys
        .checked_add(payload)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many GROUP BY fields"))?;
    let row = alloc(ctx, fields)?;
    let packed = ctx.alloc_registers(ONE)?;
    info.direct_mode = true;
    services.publish_aggregate(id, info)?;
    for (i, term) in select.group_by.0.iter().enumerate() {
        ExprEmitter::new(ctx, services).expr_code(Some(&term.expr), at(row, i)?)?;
    }
    for col in &info.columns {
        if col.sorter_column >= keys as i32 {
            let expr = ExprEmitServices::duplicate_expr(services, ctx.expr(col.expr)?)?;
            ExprEmitter::new(ctx, services)
                .expr_code(Some(&expr), at(row, col.sorter_column as usize)?)?;
        }
    }
    info.direct_mode = false;
    let width = count(fields)?;
    op(ctx, Opcode::MakeRecord, [Reg(row), Int(width), Reg(packed)])?;
    op(
        ctx,
        Opcode::SorterInsert,
        [Cursor(sorter), Reg(packed), ZERO],
    )?;
    Ok(width)
}

fn accumulator_populated_register(
    ctx: &mut Context<'_, '_, '_>,
    info: &AggInfo,
) -> DbResult<Option<Register>> {
    if info.accumulator_columns == 0 {
        return Ok(None);
    }
    for function in &info.functions {
        let call = ctx.expr(function.expr)?;
        if !call.flags.contains(ExprFlags::WIN_FUNC)
            && ctx.aggregate_definition(function.expr)?.flags & SQLITE_FUNC_NEEDCOLL != 0
        {
            return Ok(None);
        }
    }
    let used = ctx.alloc_registers(ONE)?;
    op(ctx, Opcode::Integer, [ZERO, Reg(used), ZERO])?;
    Ok(Some(used))
}

fn aggregate_one_row<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
    output: &mut Output<'_>,
    AggregateRun { id, info, end }: AggregateRun<'_>,
    min_max: Option<(WhereFlags, ExprList)>,
) -> DbResult<()> {
    if let Some(table) = is_simple_count(ctx, &mut lowerer.0, select, info)? {
        assign_aggregate_registers(ctx, info)?;
        emit_simple_count(ctx, &mut lowerer.0, select, table, info)?;
    } else {
        let used = accumulator_populated_register(ctx, info)?;
        let distinct = if info.accumulator_columns == 0 {
            aggregate_distinct_key(ctx, &mut lowerer.0, info, None)?
        } else {
            None
        };
        assign_aggregate_registers(ctx, info)?;
        reset_accumulator(ctx, info)?;
        let mut flags = min_max
            .as_ref()
            .map_or(WhereFlags::ORDER_BY_NORMAL, |(flags, _)| *flags);
        if distinct.is_some() {
            flags.insert(WhereFlags::WANT_DISTINCT.union(WhereFlags::AGG_DISTINCT));
        }
        let order = min_max.as_ref().map(|(_, order)| order);
        let scan = begin_scan(
            ctx,
            lowerer,
            select,
            Scan::Ungrouped(order),
            distinct.as_ref(),
            flags,
        )?;
        info.direct_mode = true;
        lowerer.0.publish_aggregate(id, info)?;
        let backing = update_accumulator(
            ctx,
            id,
            info,
            &mut lowerer.0,
            used,
            where_is_distinct(&scan),
        )?;
        patch_aggregate_distinct(ctx, info, backing)?;
        if let Some(used) = used {
            op(ctx, Opcode::Integer, [Int(1), Reg(used), ZERO])?;
        }
        if min_max.is_some() {
            where_min_max_opt_early_out(ctx, &scan)?;
        }
        where_end(ctx, lowerer, &select.source, scan)?;
        lowerer.0.publish_aggregate(id, info)?;
        finalize_agg_functions(ctx, info)?;
    }
    lowerer.0.publish_aggregate(id, info)?;
    output.sort = None;
    if let Some(having) = &select.having {
        ExprEmitter::new(ctx, &mut lowerer.0).expr_if_false(having, Operand::Label(end), true)?;
    }
    select_inner_loop(
        ctx,
        &mut lowerer.0,
        select,
        output.dest,
        SelectLoop {
            source: None,
            sort: None,
            distinct: None,
            next: Operand::Label(end),
            end: Operand::Label(end),
        },
    )
}

fn emit_simple_count<S: SelectEmitServices>(
    ctx: &mut Context<'_, '_, '_>,
    services: &mut S,
    select: &Select,
    table_id: TableId,
    info: &AggInfo,
) -> DbResult<()> {
    let db = services.database_for_table(ctx, table_id)?;
    let table = ctx.catalog_table_owned(db, table_id)?;
    let root = match table.root {
        SchemaRoot::Page(root) if root != 0 => root,
        _ => return Err(internal("COUNT table has no root page")),
    };
    let source = select
        .source
        .0
        .first()
        .ok_or_else(|| internal("COUNT has no source"))?;
    let without_rowid = table.flags.contains(TableFlags::WITHOUT_ROWID);
    ctx.code_verify_schema(db)?;
    let shared = ctx.catalog_schema(db)?.shared_cache;
    ctx.with_vdbe(|vdbe| {
        vdbe.code().uses_btree(db, shared);
        Ok(())
    })?;
    if shared && db != DbId::TEMP {
        ctx.with_parse(|parse| {
            if !parse
                .table_locks
                .iter()
                .any(|lock| lock.db == db && lock.root_page == root)
            {
                let mut name = Vec::new();
                name.try_reserve_exact(table.name.len())?;
                name.extend_from_slice(&table.name);
                parse.table_locks.try_reserve(1)?;
                parse.table_locks.push(TableLock {
                    db,
                    root_page: root,
                    write: false,
                    name: name.into_boxed_slice(),
                });
            }
            Ok(())
        })?;
    }
    let mut scan_root = root;
    let mut p4 = P4::Int32(1);
    let mut explanation = None;
    let explain = ctx.explain_mode() == 2;
    let mut best = None;
    if without_rowid {
        for &index_id in &table.indexes {
            let index = ctx.catalog_index(db, index_id)?;
            if index.is_primary_key() {
                best = Some((index_id, index.row_size_estimate));
                break;
            }
        }
        if best.is_none() {
            return Err(internal("WITHOUT ROWID COUNT has no primary index"));
        }
    }
    if !source.not_indexed {
        for &index_id in &table.indexes {
            let index = ctx.catalog_index(db, index_id)?;
            if !index.unordered
                && index.predicate.is_none()
                && index.row_size_estimate < table.row_size_estimate
                && best.is_none_or(|(_, size)| index.row_size_estimate < size)
            {
                best = Some((index_id, index.row_size_estimate));
            }
        }
    }
    if let Some((id, _)) = best {
        let index = ctx.catalog_index(db, id)?;
        let SchemaRoot::Page(page) = index.root else {
            return Err(internal("COUNT index has no root page"));
        };
        if page == 0 {
            return Err(internal("COUNT index has no root page"));
        }
        scan_root = page;
        if explain && (!without_rowid || !index.is_primary_key()) {
            let mut suffix = Vec::new();
            suffix.try_reserve(
                b" USING COVERING INDEX "
                    .len()
                    .saturating_add(index.name.len()),
            )?;
            suffix.extend_from_slice(b" USING COVERING INDEX ");
            suffix.extend_from_slice(&index.name);
            explanation = Some(suffix);
        }
        p4 = P4::KeyInfo(ctx.catalog_index_key_info(db, id)?);
    }
    let cursor = ctx.alloc_cursors(ONE)?;
    let target = info
        .function_register(0)
        .ok_or_else(|| internal("COUNT has no result register"))?;
    emit(
        ctx,
        Opcode::OpenRead,
        [Cursor(cursor), Int(scan_root as i32), Operand::Database(db)],
        p4,
        0,
    )?;
    op(ctx, Opcode::Count, [Cursor(cursor), Reg(target), ZERO])?;
    op(ctx, Opcode::Close, [Cursor(cursor), ZERO, ZERO])?;
    if explain {
        let extra = explanation.as_deref().unwrap_or(b"");
        let mut detail = Vec::new();
        detail.try_reserve(
            5usize
                .saturating_add(table.name.len())
                .saturating_add(extra.len()),
        )?;
        detail.extend_from_slice(b"SCAN ");
        detail.extend_from_slice(&table.name);
        detail.extend_from_slice(extra);
        ctx.with_vdbe(|vdbe| vdbe.explain(false, false, Arc::from(detail)))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{
        ExprId, ExprListItem, ExprOrigin, FrameBound, FrameExclude, Window, WindowFrame,
    };
    use syntax::parse::{TK_FUNCTION, TK_INTEGER, TK_LIMIT, TK_SELECT};

    fn term(op: u8) -> Expr {
        Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0))
    }

    fn item(expr: Expr, sort_flags: SortFlags) -> ExprListItem {
        ExprListItem {
            expr,
            name: None,
            name_kind: Default::default(),
            sort_flags,
            done: false,
            reusable: false,
            sorter_ref: false,
            explicit_nulls_order: sort_flags.contains(SortFlags::BIG_NULL),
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

    fn order(flags: &[SortFlags]) -> ExprList {
        ExprList(
            flags
                .iter()
                .map(|&flag| item(term(TK_INTEGER), flag))
                .collect(),
        )
    }

    fn window_call(owner: ExprId) -> Expr {
        let mut expr = term(TK_FUNCTION);
        expr.flags.insert(ExprFlags::WIN_FUNC);
        expr.detail = ExprDetail::Window(Box::new(Window {
            name: None,
            base: None,
            partition: ExprList::default(),
            order_by: ExprList::default(),
            frame: WindowFrame::Rows,
            start: FrameBound::Unbounded,
            end: FrameBound::Current,
            implicit_frame: false,
            exclude: FrameExclude::Unspecified,
            filter: None,
            function: None,
            owner: Some(owner),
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
    fn sort_order_transfer_is_atomic_and_does_not_copy_null_placement() {
        let mut target = order(&[SortFlags::BIG_NULL, SortFlags::DESC]);
        assert!(!sqlite3_copy_sort_order(&mut target, None));
        assert!(!sqlite3_copy_sort_order(
            &mut target,
            Some(&order(&[SortFlags::DESC]))
        ));
        assert_eq!(target.0[0].sort_flags, SortFlags::BIG_NULL);
        assert_eq!(target.0[1].sort_flags, SortFlags::DESC);

        let source = order(&[
            SortFlags::DESC.union(SortFlags::BIG_NULL),
            SortFlags::BIG_NULL,
        ]);
        assert!(sqlite3_copy_sort_order(&mut target, Some(&source)));
        assert_eq!(target.0[0].sort_flags, SortFlags::DESC);
        assert_eq!(target.0[1].sort_flags, SortFlags::default());
        assert!(target.0[0].explicit_nulls_order);
        assert!(!target.0[1].explicit_nulls_order);
    }

    #[test]
    fn order_omission_unlinks_only_windows_owned_by_the_removed_terms() {
        let (retained, removed, inner) = (ExprId(1), ExprId(2), ExprId(3));
        let mut scalar = term(TK_SELECT);
        scalar.arguments = ExprArguments::Select(Box::new(Select {
            window_exprs: vec![inner],
            result: ExprList(vec![item(window_call(inner), SortFlags::default())]),
            ..Select::default()
        }));
        let mut sort_key = term(TK_AND);
        sort_key.left = Some(Box::new(window_call(removed)));
        sort_key.right = Some(Box::new(scalar));
        let mut select = Select {
            order_by: ExprList(vec![item(sort_key, SortFlags::default())]),
            result: ExprList(vec![item(window_call(retained), SortFlags::default())]),
            window_exprs: vec![removed, retained],
            ..Select::default()
        };
        let mut parse = Parse::default();
        select_omit_order_by(&mut parse, &mut select).unwrap();
        assert!(select.order_by.0.is_empty());
        assert_eq!(select.window_exprs, [retained]);
        assert_eq!(parse.cleanup.len(), 1);
        parse.cleanup.pop().unwrap().run();
    }

    #[test]
    fn existence_with_offset_and_trigger_with_limit_keep_distinct() {
        let exists = select_dest_init(SelectDestKind::Exists, 1);
        let trigger = select_dest_init(SelectDestKind::Discard, 0);
        let mut limit = term(TK_LIMIT);
        limit.left = Some(Box::new(term(TK_INTEGER)));
        assert!(can_ignore_distinct(&exists, Some(&limit)));
        assert!(can_ignore_distinct(&trigger, None));
        assert!(!can_ignore_distinct(&trigger, Some(&limit)));
        limit.right = Some(Box::new(term(TK_INTEGER)));
        assert!(!can_ignore_distinct(&exists, Some(&limit)));
    }

    #[test]
    fn subquery_order_is_required_for_limits_and_order_sensitive_consumers() {
        let mut parent = Select {
            source: SrcList(vec![SrcItem::default()]),
            ..Select::default()
        };
        let mut sub = Select {
            order_by: order(&[SortFlags::DESC]),
            ..Select::default()
        };
        assert!(!subquery_order_is_redundant(&parent, &sub));
        parent.source.0.push(SrcItem::default());
        assert!(subquery_order_is_redundant(&parent, &sub));
        sub.limit = Some(term(TK_LIMIT));
        assert!(!subquery_order_is_redundant(&parent, &sub));
        sub.limit = None;
        sub.flags.insert(SelectFlags::RECURSIVE);
        assert!(!subquery_order_is_redundant(&parent, &sub));
        sub.flags.remove(SelectFlags::RECURSIVE);
        parent.flags.insert(SelectFlags::ORDER_BY_REQUIRED);
        assert!(!subquery_order_is_redundant(&parent, &sub));
    }

    #[test]
    fn grouped_projection_uses_key_value_without_removing_null_guard() {
        let mut collate = term(TK_COLLATE);
        collate.flags.insert(ExprFlags::SKIP);
        let mut guarded = term(TK_IF_NULL_ROW);
        guarded.left = Some(Box::new(term(TK_FUNCTION)));
        collate.left = Some(Box::new(guarded));
        retain_group_key(&mut collate, Register(7)).unwrap();
        let guarded = collate.left.as_deref().unwrap();
        assert_eq!(guarded.op, ExprOp::Token(TK_IF_NULL_ROW));
        let inner = guarded.left.as_deref().unwrap();
        assert_eq!(inner.op, ExprOp::Register);
        assert_eq!(inner.table_or_register, 7);
        assert_eq!(inner.op2, TK_FUNCTION);

        let mut missing = term(TK_IF_NULL_ROW);
        assert_eq!(
            retain_group_key(&mut missing, Register(7))
                .unwrap_err()
                .code,
            ResultCode::INTERNAL
        );
    }

    #[test]
    fn nested_materialization_preserves_used_ordinals_and_one_column_minimum() {
        let mut result = order(&[SortFlags::default(); 4]);
        result.0[2].used = true;
        trim_nested_result(&mut result);
        assert_eq!(result.0.len(), 3);
        assert_eq!(result.0[0].expr.op, ExprOp::Token(TK_NULL));
        assert_eq!(result.0[1].expr.op, ExprOp::Token(TK_NULL));
        assert_eq!(result.0[2].expr.op, ExprOp::Token(TK_INTEGER));
        result.0[2].used = false;
        trim_nested_result(&mut result);
        assert_eq!(result.0.len(), 1);
        assert_eq!(result.0[0].expr.op, ExprOp::Token(TK_NULL));
    }
}
