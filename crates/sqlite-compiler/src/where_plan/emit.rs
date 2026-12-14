//! WHERE plan orchestration and the bytecode surrounding the caller's loop body.

use std::{num::NonZeroU32, ops::Range, sync::Arc};

use core::sqliteint::{
    Bitmask, ConnectionFlags, CursorId, DbError, DbId, DbResult, DistinctMode, Expr,
    ExprFlags, ExprList, Index, IndexId, IndexedColumn, IndexedExpr, JoinType, KeyCollation,
    KeyField, KeyInfo, LogEst, OnePass, Optimization, Parse, Pc, Register, ResultCode, SchemaRoot,
    Select, SelectFlags, SourceBinding, SrcItem, SrcList, TableFlags, TableLock, WhereAuxiliary,
    WhereFlags, WherePlanOptions, BMS, OPFLAG_FORDELETE, OPFLAG_SAVEPOSITION, OPFLAG_SEEKEQ,
};
use syntax::parse::TK_AND;
use vm::{Instruction, Opcode, Operand, ProgramBuilder, P4};

use super::loops::{where_info_free, where_loop_add_all, where_part_idx_expr};
use super::paths::{
    expr_is_deterministic, where_add_indexed_expr, where_check_if_bloom_filter_is_useful,
    where_interstage_heuristic, where_omit_noop_join, where_path_solver, where_reverse_scan_order,
    where_short_cut, wheretrace_all_loops,
};
use super::terms_stats::{
    construct_automatic_index, construct_bloom_filter, is_distinct_redundant,
    translate_column_to_copy, where_might_rerun_after_write,
};
use crate::build::tables::index_bloomable;
use crate::expr::emit::ExprEmitter;
use crate::spine::CompileContext;
use crate::wherecode::{WhereCodeServices, WhereLowerer};
use crate::whereexpr::{where_clause_init, where_split_with_occurrences, WhereExprAnalyzer};
use crate::whereint::*;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const ZERO: Operand = Operand::Int(0);

/// Statement-local arenas owned by the semantic compiler, not by the catalog.
pub(crate) trait WhereEmitServices: WhereCodeServices {
    /// Make the descriptor accessible through `WhereCodeServices::transient_index`.
    fn install_transient_index(&mut self, index: Index) -> DbResult<IndexId>;
}

pub(crate) struct WhereBegin<'a> {
    pub source: &'a mut SrcList,
    pub predicate: Option<&'a Expr>,
    pub order_by: Option<&'a ExprList>,
    pub result: Option<&'a ExprList>,
    pub select: Option<&'a Select>,
    pub options: WherePlanOptions,
}

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn required<T>(value: Option<T>, message: &'static str) -> DbResult<T> {
    value.ok_or_else(|| internal(message))
}

fn count(value: usize) -> DbResult<i32> {
    i32::try_from(value).map_err(|_| DbError::new(ResultCode::TOOBIG, "WHERE operand is too large"))
}

fn emit(
    context: &mut Context<'_, '_, '_>,
    opcode: Opcode,
    [p1, p2, p3]: [Operand; 3],
    p4: P4,
    p5: u8,
) -> DbResult<Pc> {
    context.with_vdbe(|vdbe| {
        vdbe.code().emit(Instruction {
            opcode,
            p1,
            p2,
            p3,
            p4,
            p5: u16::from(p5),
        })
    })
}

fn op(context: &mut Context<'_, '_, '_>, opcode: Opcode, args: [Operand; 3]) -> DbResult<Pc> {
    emit(context, opcode, args, P4::None, 0)
}

fn pc(context: &mut Context<'_, '_, '_>) -> DbResult<Pc> {
    context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))
}

fn label(context: &mut Context<'_, '_, '_>) -> DbResult<Operand> {
    context.with_vdbe(|vdbe| vdbe.new_label().map(Operand::Label))
}

fn resolve(context: &mut Context<'_, '_, '_>, target: Operand) -> DbResult<()> {
    let Operand::Label(label) = target else {
        return Err(internal("WHERE target is not a label"));
    };
    context.resolve_label(label)
}

fn jump_here(context: &mut Context<'_, '_, '_>, at: Pc) -> DbResult<()> {
    context.with_vdbe(|vdbe| vdbe.code().jump_here(at))
}

fn prior(at: Pc, n: u32) -> DbResult<Pc> {
    at.0.checked_sub(n)
        .map(Pc)
        .ok_or_else(|| internal("missing preceding WHERE instruction"))
}

fn selected(info: &WhereInfo, level: usize) -> DbResult<WhereLoopId> {
    info.levels
        .get(level)
        .and_then(|level| level.selected_loop)
        .filter(|&id| id < info.loops.len())
        .ok_or_else(|| internal("WHERE level has no chosen loop"))
}

fn source_for<'a>(source: &'a SrcList, level: &WhereLevel) -> DbResult<&'a SrcItem> {
    required(
        source.0.get(usize::from(level.from)),
        "missing WHERE source",
    )
}

fn btree(plan: &WhereLoopPlan) -> DbResult<&WhereBtreeLoop> {
    match &plan.detail {
        WhereLoopDetail::Btree(btree) => Ok(btree),
        WhereLoopDetail::Virtual(_) => Err(internal("WHERE loop has no B-tree details")),
    }
}

fn index_id(plan: &WhereLoopPlan) -> DbResult<IndexId> {
    required(btree(plan)?.index, "WHERE loop has no chosen index")
}

fn parse_status(parse: &Parse<'_>) -> DbResult<()> {
    if let Some(error) = &parse.error {
        return Err(error.clone());
    }
    if parse.errors != 0 {
        return Err(DbError::new(ResultCode::ERROR, "SQL compilation failed"));
    }
    Ok(())
}

fn normalize_order<'a>(
    order: Option<&'a ExprList>,
    control: &mut WhereFlags,
) -> Option<&'a ExprList> {
    if order.is_some_and(|order| order.0.len() >= BMS as usize) {
        control.remove(WhereFlags::WANT_DISTINCT);
        control.insert(WhereFlags::KEEP_ALL_JOINS);
        None
    } else {
        order
    }
}

fn init_info(
    options: &WherePlanOptions,
    break_target: Operand,
    saved_query_loop: LogEst,
    masks: WhereMaskSet,
    level_count: usize,
) -> DbResult<WhereInfo> {
    let mut info = WhereInfo {
        one_pass_cursors: [None; 2],
        continue_target: break_target,
        break_target,
        saved_query_loop,
        control: options.flags,
        limit: match options.auxiliary {
            WhereAuxiliary::LimitEstimate(rows) => Some(rows),
            _ => None,
        },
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
        clause: where_clause_init(),
        masks,
        levels: Vec::new(),
    };
    reserve_where_levels(&mut info, level_count)?;
    info.levels.resize_with(level_count, WhereLevel::default);
    Ok(info)
}

/// Plan and position the loops. The caller emits the row body before `where_end`.
pub(crate) fn where_begin<S: WhereEmitServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    mut args: WhereBegin<'_>,
) -> DbResult<WhereInfo> {
    let flags = args.options.flags;
    args.options.auxiliary.validate_for(flags)?;
    if flags.contains(WhereFlags::ONEPASS_MULTIROW) && !flags.contains(WhereFlags::ONEPASS_DESIRED)
    {
        return Err(internal("multi-row one-pass requested without one-pass"));
    }
    let source_count = args.source.0.len();
    if source_count > BMS as usize {
        return Err(DbError::new(
            ResultCode::ERROR,
            "at most 64 tables in a join",
        ));
    }
    let level_count = if flags.contains(WhereFlags::OR_SUBCLAUSE) {
        if source_count == 0 {
            return Err(internal("OR subclause has no WHERE source"));
        }
        1
    } else {
        source_count
    };
    if flags.contains(WhereFlags::ONEPASS_DESIRED) && level_count != 1 {
        return Err(internal("one-pass requires a single WHERE source"));
    }
    args.order_by = normalize_order(args.order_by, &mut args.options.flags);
    let masks = WhereMaskSet::from_sources(args.source)?;
    let saved = context.with_parse(|parse| {
        parse_status(parse)?;
        Ok((
            parse.query_loop_estimate,
            parse.within_right_join_subroutine,
            parse.indexed_exprs.len(),
            parse.partial_index_exprs.len(),
        ))
    })?;
    let mut info = init_info(&args.options, label(context)?, saved.0, masks, level_count)?;
    if let Err(error) = begin_loops(context, lowerer, args, &mut info) {
        context.with_parse(|parse| {
            parse.query_loop_estimate = saved.0;
            parse.within_right_join_subroutine = saved.1;
            // Both index-expression lists prepend the entries for a new scan.
            let added = parse.indexed_exprs.len().saturating_sub(saved.2);
            parse.indexed_exprs.drain(..added);
            let added = parse.partial_index_exprs.len().saturating_sub(saved.3);
            parse.partial_index_exprs.drain(..added);
            Ok(())
        })?;
        return Err(error);
    }
    Ok(info)
}

fn begin_loops<S: WhereEmitServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    args: WhereBegin<'_>,
    info: &mut WhereInfo,
) -> DbResult<()> {
    let disabled = context.connection().disabled_optimizations;
    let levels = info.levels.len();
    let occurrences =
        where_split_with_occurrences(&mut info.clause, args.predicate, TK_AND, &mut |expr| {
            lowerer.0.duplicate_expr(expr)
        })?;
    if levels == 0 {
        if let Some(order) = args.order_by {
            info.order_satisfied = count(order.0.len())? as i8;
        }
        if info.control.contains(WhereFlags::WANT_DISTINCT)
            && Optimization::DistinctOpt.enabled(disabled)
        {
            info.distinct = DistinctMode::Unique;
        }
        if args
            .select
            .is_some_and(|select| !select.flags.contains(SelectFlags::MULTI_VALUE))
        {
            context.with_vdbe(|vdbe| {
                vdbe.explain(false, false, Arc::from(&b"SCAN CONSTANT ROW"[..]))
            })?;
        }
    }
    {
        let mut analyzer = WhereExprAnalyzer {
            context,
            services: &mut lowerer.0,
        };
        for item in &mut args.source.0 {
            analyzer.where_tab_func_args(item, &mut info.clause)?;
        }
        analyzer.where_expr_analyze(args.source, &mut info.masks, &mut info.clause)?;
        if let Some(select) = args.select {
            analyzer.where_add_limit(&mut info.clause, select)?;
        }
    }
    context.with_parse(|parse| parse_status(parse))?;

    let has_right_join = args
        .source
        .0
        .first()
        .is_some_and(|item| item.join.contains(JoinType::LEFT_OF_RIGHT_JOIN));
    for term in &mut info.clause.terms[..info.clause.base_terms] {
        if term.flags & TERM_VIRTUAL == 0
            && term.prereq_all == 0
            && !term.expr.flags.contains(ExprFlags::OUTER_ON)
            && (levels == 0 || expr_is_deterministic(&term.expr))
            && !(has_right_join && term.expr.flags.contains(ExprFlags::INNER_ON))
        {
            ExprEmitter::new(context, &mut lowerer.0).expr_if_false(
                &term.expr,
                info.break_target,
                true,
            )?;
            term.flags |= TERM_CODED;
        }
    }

    let mut order_by = args.order_by;
    if info.control.contains(WhereFlags::WANT_DISTINCT) {
        if Optimization::DistinctOpt.disabled(disabled) {
            info.control.remove(WhereFlags::WANT_DISTINCT);
        } else {
            let result = required(args.result, "DISTINCT planning requires the result list")?;
            if is_distinct_redundant(context, &mut lowerer.0, args.source, &info.clause, result)? {
                info.distinct = DistinctMode::Unique;
            } else if order_by.is_none() {
                info.control.insert(WhereFlags::DISTINCT_BY);
                order_by = Some(result);
            }
        }
    }
    let inputs = WhereInputs {
        source: args.source,
        order_by,
        result: args.result,
        select: args.select,
    };
    if levels != 1 || !where_short_cut(context, &mut lowerer.0, &inputs, info)? {
        where_loop_add_all(
            context,
            &mut lowerer.0,
            &inputs,
            Some(&occurrences),
            info,
            levels,
        )?;
        wheretrace_all_loops!(info, &info.clause);
        where_path_solver(context, &mut lowerer.0, &inputs, info, 0)?;
        if order_by.is_some() {
            where_interstage_heuristic(info);
            let rows = if info.output_rows < 0 {
                1
            } else {
                info.output_rows.wrapping_add(1)
            };
            where_path_solver(context, &mut lowerer.0, &inputs, info, rows)?;
        }
        if info.control.contains(WhereFlags::WANT_DISTINCT) {
            info.output_rows = info.output_rows.wrapping_sub(30);
        }
    }
    if order_by.is_none()
        && context
            .connection()
            .flags
            .contains(ConnectionFlags::REVERSE_ORDER)
    {
        where_reverse_scan_order(info, args.source, |id| context.cte_use(id))?;
    }
    context.with_parse(|parse| parse_status(parse))?;

    let mut not_ready = Bitmask::MAX;
    if levels >= 2
        && args.result.is_some()
        && !info
            .control
            .intersects(WhereFlags::AGG_DISTINCT.union(WhereFlags::KEEP_ALL_JOINS))
        && Optimization::OmitNoopJoin.enabled(disabled)
    {
        not_ready = where_omit_noop_join(context, &inputs, info, not_ready)?;
    }
    if info.levels.len() >= 2
        && Optimization::BloomFilter.enabled(disabled)
        && !where_might_rerun_after_write(
            args.select,
            context.with_parse(|parse| Ok(parse.write_mask))?,
        )
    {
        where_check_if_bloom_filter_is_useful(context, &lowerer.0, args.source, info)?;
    }
    context.with_parse(|parse| {
        parse.query_loop_estimate = info.saved_query_loop.wrapping_add(info.output_rows);
        Ok(())
    })?;

    let mut for_delete = 0;
    if info.control.contains(WhereFlags::ONEPASS_DESIRED) {
        let scan = selected(info, 0)?;
        let source = source_for(args.source, &info.levels[0])?;
        let table = required(source.table, "missing one-pass table")?;
        let db = lowerer.0.database_for_table(context, table)?;
        let table = context.catalog_table(db, table)?;
        let plan = &mut info.loops[scan].plan;
        info.one_pass = one_pass(info.control, plan.flags, table.is_virtual(), disabled);
        if info.one_pass != OnePass::Off && table.has_rowid() && plan.flags & WHERE_IDX_ONLY != 0 {
            plan.flags &= !WHERE_IDX_ONLY;
            if info.control.contains(WhereFlags::ONEPASS_MULTIROW) {
                for_delete = OPFLAG_FORDELETE;
            }
        }
    }
    for level in 0..info.levels.len() {
        open_level(
            context,
            &mut lowerer.0,
            args.source,
            info,
            level,
            args.options.auxiliary,
            for_delete,
        )?;
    }
    info.top = pc(context)?;

    for level in 0..info.levels.len() {
        context.with_parse(|parse| parse_status(parse))?;
        let scan = selected(info, level)?;
        let flags = info.loops[scan].plan.flags;
        materialize(context, source_for(args.source, &info.levels[level])?)?;
        if flags & WHERE_AUTO_INDEX != 0 {
            construct_automatic_index(
                context,
                lowerer,
                args.source,
                info,
                level,
                not_ready,
                S::install_transient_index,
            )?;
        } else if flags & WHERE_BLOOMFILTER != 0 {
            construct_bloom_filter(context, lowerer, args.source, info, level, not_ready)?;
        }
        let explain = lowerer.where_explain_one_scan(context, args.source, info, level)?;
        info.levels[level].body = Some(pc(context)?);
        let inputs = WhereInputs {
            source: args.source,
            order_by,
            result: args.result,
            select: args.select,
        };
        not_ready = lowerer.where_code_one_loop_start(context, &inputs, info, level, not_ready)?;
        info.continue_target = required(
            info.levels[level].continue_target,
            "missing WHERE continue label",
        )?;
        if flags & WHERE_MULTI_OR == 0 && !info.control.contains(WhereFlags::OR_SUBCLAUSE) {
            where_add_scan_status(explain);
        }
    }
    context.with_parse(|parse| parse_status(parse))?;
    info.end_where = Some(pc(context)?);
    Ok(())
}

fn one_pass(control: WhereFlags, flags: u32, virtual_table: bool, disabled: u64) -> OnePass {
    if flags & WHERE_ONEROW != 0 {
        OnePass::Single
    } else if control.contains(WhereFlags::ONEPASS_MULTIROW)
        && !virtual_table
        && (flags & WHERE_MULTI_OR == 0 || control.contains(WhereFlags::DUPLICATES_OK))
        && Optimization::OnePass.enabled(disabled)
    {
        OnePass::Multiple
    } else {
        OnePass::Off
    }
}

fn root_operand(root: SchemaRoot) -> DbResult<Operand> {
    match root {
        SchemaRoot::Page(page) => Ok(Operand::Int(page as i32)),
        _ => Err(internal("WHERE cursor has no assigned database root")),
    }
}

fn primary_index(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
) -> DbResult<IndexId> {
    for &id in &table.indexes {
        if context.catalog_index(db, id)?.is_primary_key() {
            return Ok(id);
        }
    }
    Err(internal("WITHOUT ROWID table has no primary index"))
}

fn lock_table(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
    write: bool,
) -> DbResult<()> {
    let shared = context.catalog_schema(db)?.shared_cache;
    context.with_vdbe(|vdbe| {
        vdbe.code().uses_btree(db, shared);
        Ok(())
    })?;
    if !shared || db == DbId::TEMP {
        return Ok(());
    }
    let SchemaRoot::Page(root_page) = table.root else {
        return Err(internal("WHERE table lock has no database root"));
    };
    context.with_parse(|parse| {
        if let Some(lock) = parse
            .table_locks
            .iter_mut()
            .find(|lock| lock.db == db && lock.root_page == root_page)
        {
            lock.write |= write;
        } else {
            let mut name = Vec::new();
            name.try_reserve_exact(table.name.len())?;
            name.extend_from_slice(&table.name);
            parse.table_locks.try_reserve(1)?;
            parse.table_locks.push(TableLock {
                db,
                root_page,
                write,
                name: name.into_boxed_slice(),
            });
        }
        Ok(())
    })
}

fn open_level(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl WhereEmitServices,
    sources: &SrcList,
    info: &mut WhereInfo,
    number: usize,
    auxiliary: WhereAuxiliary,
    for_delete: u8,
) -> DbResult<()> {
    let scan = selected(info, number)?;
    let source = source_for(sources, &info.levels[number])?;
    let table_id = required(source.table, "missing WHERE table")?;
    let (db, table) = if Context::is_transient_table_id(table_id) {
        (None, context.transient_table_owned(table_id)?)
    } else {
        let db = services.database_for_table(context, table_id)?;
        (Some(db), context.catalog_table_owned(db, table_id)?)
    };
    let table_cursor = required(
        info.levels[number].table_cursor,
        "missing WHERE table cursor",
    )?;
    let tab = Operand::Cursor(table_cursor);
    let flags = info.loops[scan].plan.flags;
    let or_subclause = info.control.contains(WhereFlags::OR_SUBCLAUSE);
    let writes = info.one_pass != OnePass::Off;
    let brk = label(context)?;
    let halt = if number == 0 || source.join.contains(JoinType::LEFT) {
        brk
    } else {
        let previous = &info.levels[number - 1];
        required(
            if previous.right_join.is_some() {
                previous.break_target
            } else {
                previous.halt_target
            },
            "missing outer WHERE halt label",
        )?
    };
    info.levels[number].break_target = Some(brk);
    info.levels[number].halt_target = Some(halt);
    let open = if writes {
        Opcode::OpenWrite
    } else {
        Opcode::OpenRead
    };

    if !table.flags.contains(TableFlags::EPHEMERAL) && !table.is_view {
        let db = required(db, "persistent WHERE table has no database")?;
        if flags & WHERE_VIRTUALTABLE != 0 {
            let instance = context.connect_vtab(db, table_id)?;
            emit(
                context,
                Opcode::VOpen,
                [tab, ZERO, ZERO],
                P4::VirtualTable(instance),
                0,
            )?;
        } else if !table.is_virtual {
            let open_table = (flags & WHERE_IDX_ONLY == 0 && !or_subclause)
                || source
                    .join
                    .intersects(JoinType::LEFT_OF_RIGHT_JOIN.union(JoinType::RIGHT));
            lock_table(context, db, &table, open_table && writes)?;
            if open_table {
                if writes {
                    info.one_pass_cursors[0] = Some(table_cursor);
                }
                let (root, key) = if table.has_rowid() {
                    let mut columns = i32::from(table.non_virtual_columns);
                    if !writes
                        && table.columns.len() < BMS as usize
                        && !table.flags.intersects(TableFlags::HAS_GENERATED)
                        && flags & (WHERE_AUTO_INDEX | WHERE_BLOOMFILTER) == 0
                    {
                        columns = (Bitmask::BITS - source.col_used.leading_zeros()) as i32;
                    }
                    (table.root, P4::Int32(columns))
                } else {
                    let primary = primary_index(context, db, &table)?;
                    let root = context.catalog_index(db, primary)?.root;
                    (
                        root,
                        P4::KeyInfo(context.catalog_index_key_info(db, primary)?),
                    )
                };
                emit(
                    context,
                    open,
                    [tab, root_operand(root)?, Operand::Database(db)],
                    key,
                    for_delete,
                )?;
                if number >= 2
                    && !source
                        .join
                        .intersects(JoinType::LEFT_OF_RIGHT_JOIN.union(JoinType::LEFT))
                    && Some(halt) == info.levels[0].halt_target
                {
                    op(context, Opcode::IfEmpty, [tab, info.break_target, ZERO])?;
                }
            }
        }
    }

    if flags & WHERE_INDEXED != 0 {
        let db = required(db, "catalog index has no database")?;
        let id = index_id(&info.loops[scan].plan)?;
        let index = context.catalog_index_owned(db, id)?;
        let (cursor, opcode) = if or_subclause && !table.has_rowid() && index.is_primary_key() {
            (table_cursor, None)
        } else if writes {
            let WhereAuxiliary::IndexCursor(first) = auxiliary else {
                return Err(internal(
                    "indexed one-pass needs the first write-index cursor",
                ));
            };
            let slot = required(
                table.indexes.iter().position(|&i| i == id),
                "one-pass index does not belong to table",
            )?;
            let index_cursor = first
                .0
                .checked_add(count(slot)? as u32)
                .filter(|&n| n <= i32::MAX as u32)
                .ok_or_else(|| {
                    DbError::new(ResultCode::TOOBIG, "one-pass index cursor out of range")
                })?;
            let cursor = CursorId(index_cursor);
            info.one_pass_cursors[1] = Some(cursor);
            (cursor, Some(Opcode::OpenWrite))
        } else {
            match auxiliary {
                WhereAuxiliary::IndexCursor(cursor) if or_subclause && cursor.0 != 0 => {
                    (cursor, Some(Opcode::ReopenIdx))
                }
                _ => {
                    let cursor = context.alloc_cursors(NonZeroU32::MIN)?;
                    if index.has_expression
                        && Optimization::IndexedExpr
                            .enabled(context.connection().disabled_optimizations)
                    {
                        where_add_indexed_expr(context, services, &index, cursor, source)?;
                    }
                    if index.predicate.is_some() && !source.join.contains(JoinType::RIGHT) {
                        where_part_idx_expr(context, services, &table, &index, source, cursor)?;
                    }
                    (cursor, Some(Opcode::OpenRead))
                }
            }
        };
        info.levels[number].index_cursor = Some(cursor);
        if let Some(opcode) = opcode {
            let flags = if flags & WHERE_CONSTRAINT != 0
                && flags
                    & (WHERE_COLUMN_RANGE | WHERE_SKIPSCAN | WHERE_BIGNULL_SORT | WHERE_IN_SEEKSCAN)
                    == 0
                && !info.control.contains(WhereFlags::ORDER_BY_MIN)
                && info.distinct != DistinctMode::Ordered
            {
                OPFLAG_SEEKEQ
            } else {
                0
            };
            open_index(context, opcode, db, id, index.root, cursor, flags)?;
        }
    }
    if let Some(db) = db {
        context.code_verify_schema(db)?;
    }
    if source.join.contains(JoinType::RIGHT) {
        info.levels[number].right_join = Some(Box::new(open_right_join(context, db, &table)?));
        info.loops[scan].plan.flags &= !WHERE_IDX_ONLY;
        // The second pass of a RIGHT JOIN cannot preserve the first scan's order.
        info.order_satisfied = 0;
        info.distinct = DistinctMode::Unordered;
    }
    Ok(())
}

fn open_index(
    context: &mut Context<'_, '_, '_>,
    opcode: Opcode,
    db: DbId,
    id: IndexId,
    root: SchemaRoot,
    cursor: CursorId,
    flags: u8,
) -> DbResult<()> {
    let key = context.catalog_index_key_info(db, id)?;
    emit(
        context,
        opcode,
        [
            Operand::Cursor(cursor),
            root_operand(root)?,
            Operand::Database(db),
        ],
        P4::KeyInfo(key),
        flags,
    )?;
    Ok(())
}

fn open_right_join(
    context: &mut Context<'_, '_, '_>,
    db: Option<DbId>,
    table: &PlanningTable,
) -> DbResult<WhereRightJoin> {
    let match_cursor = context.alloc_cursors(NonZeroU32::MIN)?;
    let return_register = context.alloc_registers(NonZeroU32::MIN)?;
    op(
        context,
        Opcode::Null,
        [ZERO, Operand::Register(return_register), ZERO],
    )?;
    let (width, key, bloomable) = if table.has_rowid() {
        let mut fields = Vec::new();
        fields.try_reserve_exact(1)?;
        fields.push(KeyField {
            collation: KeyCollation::IntrinsicBinary,
            sort: Default::default(),
        });
        let key = KeyInfo::Index {
            encoding: context.connection().encoding,
            key_fields: 1,
            fields,
        };
        (1, Arc::new(key), true)
    } else {
        let db = required(db, "WITHOUT ROWID table has no database")?;
        let primary = primary_index(context, db, table)?;
        let index = context.catalog_index(db, primary)?;
        let width = index.key_columns;
        required(
            index.collations.get(..usize::from(width)),
            "missing primary-key collation",
        )?;
        let bloomable = index_bloomable(index, usize::from(width));
        (
            width,
            context.catalog_index_key_info(db, primary)?,
            bloomable,
        )
    };
    emit(
        context,
        Opcode::OpenEphemeral,
        [
            Operand::Cursor(match_cursor),
            Operand::Int(i32::from(width)),
            ZERO,
        ],
        P4::KeyInfo(key),
        0,
    )?;
    let bloom = if bloomable {
        let bloom = context.alloc_registers(NonZeroU32::MIN)?;
        op(
            context,
            Opcode::Blob,
            [Operand::Int(65536), Operand::Register(bloom), ZERO],
        )?;
        bloom
    } else {
        Register(0)
    };
    Ok(WhereRightJoin {
        match_cursor,
        bloom,
        return_register,
        subroutine: Pc(0),
        end_subroutine: Pc(0),
    })
}

fn materialize(context: &mut Context<'_, '_, '_>, source: &SrcItem) -> DbResult<()> {
    if !source.materialized {
        return Ok(());
    }
    let SourceBinding::Subquery(query) = &source.binding else {
        return Err(internal("materialized source has no subquery"));
    };
    let register = required(
        query.return_register,
        "materialized source has no return register",
    )?;
    let entry = required(query.materialize_entry, "materialized source has no entry")?;
    let once = if source.correlated {
        None
    } else {
        Some(op(context, Opcode::Once, [ZERO; 3])?)
    };
    op(
        context,
        Opcode::Gosub,
        [Operand::Register(register), Operand::Address(entry), ZERO],
    )?;
    if let Some(once) = once {
        jump_here(context, once)?;
    }
    Ok(())
}

/// SQLITE_DEBUG (and thus vdbe_addoptrace) is absent from the active profile.
fn opcode_rewrite_trace(_at: Pc, _op: &Instruction) {}

fn disable_indexed_exprs(exprs: &mut Vec<IndexedExpr>, cursor: CursorId) {
    // Removing an entry is the owned equivalent of setting both cursors to -1.
    exprs.retain(|entry| entry.index_cursor != cursor);
}

/// Complete the nested loops and fix up reads emitted while their cursors were live.
pub(crate) fn where_end<S: WhereCodeServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    source: &SrcList,
    mut info: WhereInfo,
) -> DbResult<()> {
    let right_joins = u8::try_from(
        info.levels
            .iter()
            .filter(|level| level.right_join.is_some())
            .count(),
    )
    .map_err(|_| internal("invalid WHERE right-join count"))?;
    let outer_depth = context.with_parse(|parse| {
        parse
            .within_right_join_subroutine
            .checked_sub(right_joins)
            .ok_or_else(|| internal("unbalanced WHERE right-join subroutines"))
    })?;
    let result = finish_loops(context, lowerer, source, &mut info);
    context.with_parse(|parse| {
        parse.query_loop_estimate = info.saved_query_loop;
        parse.within_right_join_subroutine = outer_depth;
        Ok(())
    })?;
    where_info_free(info);
    result
}

fn finish_loops<S: WhereCodeServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    source: &SrcList,
    info: &mut WhereInfo,
) -> DbResult<()> {
    let body_end = pc(context)?;
    for number in (0..info.levels.len()).rev() {
        finish_level(context, &lowerer.0, source, info, number)?;
    }

    for number in 0..info.levels.len() {
        let scan = selected(info, number)?;
        let level = &info.levels[number];
        let item = source_for(source, level)?;
        let flags = info.loops[scan].plan.flags;
        if level.right_join.is_some() {
            let inputs = WhereInputs {
                source,
                order_by: None,
                result: None,
                select: None,
            };
            lowerer.where_right_join_loop(context, &inputs, info, number)?;
            if flags & WHERE_INDEXED != 0 {
                let id = index_id(&info.loops[scan].plan)?;
                let cursor = required(
                    info.levels[number].index_cursor,
                    "missing RIGHT JOIN index cursor",
                )?;
                let table = required(item.table, "missing RIGHT JOIN table")?;
                let db = lowerer.0.database_for_table(context, table)?;
                if context.catalog_index(db, id)?.has_expression {
                    context.with_parse(|parse| {
                        disable_indexed_exprs(&mut parse.indexed_exprs, cursor);
                        Ok(())
                    })?;
                }
            }
        } else if item.via_coroutine {
            let SourceBinding::Subquery(query) = &item.binding else {
                return Err(internal("coroutine source has no subquery"));
            };
            let result = required(query.result_register, "coroutine result register missing")?;
            let body = required(level.body, "missing coroutine loop body")?;
            let table = required(level.table_cursor, "missing coroutine cursor")?;
            context.with_vdbe(|vdbe| {
                translate_column_to_copy(vdbe.code(), body, table, result, None)
            })?;
        } else if let Some(id) = rewrite_index_id(info, number, scan)? {
            let missing = rewrite_level(context, &lowerer.0, item, info, number, id, body_end)?;
            if missing && flags & WHERE_EXPRIDX != 0 {
                // The planner's tentative covering plan did not cover the emitted code.
                info.loops[scan].plan.flags &= !WHERE_EXPRIDX;
                let body = required(info.levels[number].body, "missing WHERE loop body")?;
                lowerer.where_add_explain_text(context, prior(body, 1)?, source, info, number)?;
            }
        }
    }
    resolve(context, info.break_target)
}

fn covering_index(level: &WhereLevel) -> Option<IndexId> {
    if let WhereLevelDetail::CoveringIndex(id) = level.detail {
        Some(id)
    } else {
        None
    }
}

fn rewrite_index_id(
    info: &WhereInfo,
    number: usize,
    scan: WhereLoopId,
) -> DbResult<Option<IndexId>> {
    let plan = &info.loops[scan].plan;
    if plan.flags & (WHERE_INDEXED | WHERE_IDX_ONLY) != 0 {
        index_id(plan).map(Some)
    } else if plan.flags & WHERE_MULTI_OR != 0 {
        Ok(covering_index(&info.levels[number]))
    } else {
        Ok(None)
    }
}

fn finish_level(
    context: &mut Context<'_, '_, '_>,
    services: &impl WhereCodeServices,
    sources: &SrcList,
    info: &mut WhereInfo,
    number: usize,
) -> DbResult<()> {
    let scan = selected(info, number)?;
    let plan = &info.loops[scan].plan;
    let innermost = number + 1 == info.levels.len();
    let level = &mut info.levels[number];
    let source = source_for(sources, level)?;
    let mut cont = required(level.continue_target, "missing WHERE continue label")?;
    let brk = required(level.break_target, "missing WHERE level break label")?;
    if let Some(join) = &mut level.right_join {
        resolve(context, cont)?;
        cont = label(context)?;
        level.continue_target = Some(cont);
        join.end_subroutine = pc(context)?;
        op(
            context,
            Opcode::Return,
            [
                Operand::Register(join.return_register),
                Operand::Address(join.subroutine),
                Operand::Int(1),
            ],
        )?;
    }

    let step = level.end.as_ref().filter(|step| step.op != Opcode::Noop);
    let mut distinct_seek = None;
    if let Some(step) = step {
        if info.distinct == DistinctMode::Ordered && innermost && plan.flags & WHERE_INDEXED != 0 {
            let n = usize::from(btree(plan)?.distinct_columns);
            if n != 0 {
                let table = required(source.table, "missing ordered DISTINCT table")?;
                let db = services.database_for_table(context, table)?;
                let index = context.catalog_index(db, index_id(plan)?)?;
                if index.has_stat1
                    && index
                        .row_estimates
                        .get(n)
                        .is_some_and(|&estimate| estimate >= 36)
                {
                    distinct_seek = Some(skip_distinct(context, level, step, n)?);
                }
            }
        }
    }
    if source.from_exists {
        op(context, Opcode::Goto, [ZERO, brk, ZERO])?;
    }
    if let Some(delete_cont) = level.delete_continue {
        let bypass = op(context, Opcode::Goto, [ZERO; 3])?;
        resolve(context, delete_cont)?;
        let index = required(level.index_cursor, "missing automatic index cursor")?;
        emit(
            context,
            Opcode::Delete,
            [Operand::Cursor(index), ZERO, ZERO],
            P4::None,
            OPFLAG_SAVEPOSITION,
        )?;
        jump_here(context, bypass)?;
    }
    resolve(context, cont)?;
    if let Some(step) = step {
        emit(
            context,
            step.op,
            [step.p1, step.p2, Operand::Int(i32::from(step.p3))],
            P4::None,
            step.p5,
        )?;
        if let Some(seek) = distinct_seek {
            jump_here(context, seek)?;
        }
        if let Some(register) = level.big_null_register {
            resolve(
                context,
                required(level.big_null_target, "missing big-NULL pass label")?,
            )?;
            let restart = prior(step.p2.as_address()?, 1)?;
            op(
                context,
                Opcode::DecrJumpZero,
                [Operand::Register(register), Operand::Address(restart), ZERO],
            )?;
        }
    }
    if let Some(next) = level.next_in.filter(|&next| next != brk) {
        resolve(context, next)?;
    }
    if let Some(repeat) = level.like_repeat {
        op(
            context,
            Opcode::DecrJumpZero,
            [
                Operand::Register(Register(level.like_repeat_counter >> 1)),
                Operand::Address(repeat),
                ZERO,
            ],
        )?;
    }
    if let WhereLevelDetail::In(loops) = &level.detail {
        for input in loops
            .iter()
            .rev()
            .filter(|input| input.end_op != Opcode::Noop)
        {
            finish_in_loop(context, level, plan.flags, input)?;
        }
    }
    resolve(context, brk)?;
    if let Some(join) = &level.right_join {
        op(
            context,
            Opcode::Return,
            [
                Operand::Register(join.return_register),
                ZERO,
                Operand::Int(1),
            ],
        )?;
    }
    if let Some(skip) = level.skip {
        let seek = skip.as_address()?;
        op(context, Opcode::Goto, [ZERO, skip, ZERO])?;
        jump_here(context, seek)?;
        jump_here(context, prior(seek, 2)?)?;
    }
    if let Some(left) = level.left_join {
        left_join_fallback(context, services, source, level, plan.flags, left)?;
    }
    Ok(())
}

fn skip_distinct(
    context: &mut Context<'_, '_, '_>,
    level: &WhereLevel,
    step: &WhereLoopEnd,
    columns: usize,
) -> DbResult<Pc> {
    let index = Operand::Cursor(required(
        level.index_cursor,
        "missing ordered DISTINCT cursor",
    )?);
    let width = count(columns)?;
    let base = context.alloc_registers(required(
        NonZeroU32::new(width as u32 + 1),
        "missing DISTINCT key registers",
    )?)?;
    let guard = if level.left_join.is_some() {
        Some(op(
            context,
            Opcode::IfNullRow,
            [index, ZERO, Operand::Register(base)],
        )?)
    } else {
        None
    };
    for column in 0..width {
        op(
            context,
            Opcode::Column,
            [
                index,
                Operand::Int(column),
                Operand::Register(Register(base.0 + column as u32)),
            ],
        )?;
    }
    let opcode = if step.op == Opcode::Prev {
        Opcode::SeekLT
    } else {
        Opcode::SeekGT
    };
    let seek = emit(
        context,
        opcode,
        [index, ZERO, Operand::Register(base)],
        P4::Int32(width),
        0,
    )?;
    op(context, Opcode::Goto, [Operand::Int(1), step.p2, ZERO])?;
    if let Some(guard) = guard {
        jump_here(context, guard)?;
    }
    Ok(seek)
}

fn finish_in_loop(
    context: &mut Context<'_, '_, '_>,
    level: &WhereLevel,
    flags: u32,
    input: &InLoop,
) -> DbResult<()> {
    let cursor = Operand::Cursor(input.cursor);
    let key = Operand::Register(input.key_base);
    let mut guards = [None; 2];
    if input.key_prefix != 0 {
        if level.left_join.is_some() {
            guards[0] = Some(op(context, Opcode::IfNullRow, [cursor, ZERO, key])?);
        }
        if flags & (WHERE_VIRTUALTABLE | WHERE_IN_EARLYOUT) == WHERE_IN_EARLYOUT {
            let index = Operand::Cursor(required(level.index_cursor, "missing IN prefix index")?);
            guards[1] = Some(emit(
                context,
                Opcode::IfNoHope,
                [index, ZERO, key],
                P4::Int32(count(input.key_prefix)?),
                0,
            )?);
        }
    }
    // NULL IN entries jump past IfNoHope, since they never prepared its key.
    resolve(context, input.null_jump)?;
    op(
        context,
        input.end_op,
        [cursor, Operand::Address(input.top), ZERO],
    )?;
    for guard in guards.into_iter().flatten() {
        jump_here(context, guard)?;
    }
    jump_here(context, prior(input.top, 1)?)
}

fn left_join_fallback(
    context: &mut Context<'_, '_, '_>,
    services: &impl WhereCodeServices,
    source: &SrcItem,
    level: &WhereLevel,
    flags: u32,
    matched: Register,
) -> DbResult<()> {
    let done = op(
        context,
        Opcode::IfPos,
        [Operand::Register(matched), ZERO, ZERO],
    )?;
    let table = required(source.table, "missing LEFT JOIN table")?;
    if flags & WHERE_IDX_ONLY == 0 {
        if source.via_coroutine {
            let SourceBinding::Subquery(query) = &source.binding else {
                return Err(internal("LEFT JOIN coroutine has no subquery"));
            };
            let base = required(query.result_register, "coroutine result register missing")?;
            let width = u32::try_from(context.table_for_affinity(table)?.columns.len())
                .map_err(|_| internal("invalid coroutine result width"))?;
            let last = width
                .checked_sub(1)
                .and_then(|offset| base.0.checked_add(offset))
                .ok_or_else(|| internal("invalid coroutine result register range"))?;
            op(
                context,
                Opcode::Null,
                [
                    ZERO,
                    Operand::Register(base),
                    Operand::Register(Register(last)),
                ],
            )?;
        }
        let table_cursor = required(level.table_cursor, "missing LEFT JOIN table cursor")?;
        op(
            context,
            Opcode::NullRow,
            [Operand::Cursor(table_cursor), ZERO, ZERO],
        )?;
    }
    let covering = covering_index(level).filter(|_| flags & WHERE_MULTI_OR != 0);
    if flags & WHERE_INDEXED != 0 || covering.is_some() {
        let index_cursor = required(level.index_cursor, "missing LEFT JOIN index cursor")?;
        if let Some(id) = covering {
            let db = services.database_for_table(context, table)?;
            let root = context.catalog_index(db, id)?.root;
            open_index(context, Opcode::ReopenIdx, db, id, root, index_cursor, 0)?;
        }
        op(
            context,
            Opcode::NullRow,
            [Operand::Cursor(index_cursor), ZERO, ZERO],
        )?;
    }
    if let WhereLevelDetail::In(loops) = &level.detail {
        for input in loops.iter().filter(|input| input.end_op != Opcode::Noop) {
            op(
                context,
                Opcode::NullRow,
                [Operand::Cursor(input.cursor), ZERO, ZERO],
            )?;
        }
    }
    if level.like_repeat.is_some() {
        // A NULL equality key can bypass initialization of the LIKE pass counter.
        op(
            context,
            Opcode::Integer,
            [
                ZERO,
                Operand::Register(Register(level.like_repeat_counter >> 1)),
                ZERO,
            ],
        )?;
    }
    let entry = Operand::Address(required(level.first, "missing LEFT JOIN fallback entry")?);
    if let Some(step) = level.end.as_ref().filter(|step| step.op == Opcode::Return) {
        op(context, Opcode::Gosub, [step.p1, entry, ZERO])?;
    } else {
        op(context, Opcode::Goto, [ZERO, entry, ZERO])?;
    }
    jump_here(context, done)
}

fn rewrite_level(
    context: &mut Context<'_, '_, '_>,
    services: &impl WhereCodeServices,
    source: &SrcItem,
    info: &WhereInfo,
    number: usize,
    id: IndexId,
    end: Pc,
) -> DbResult<bool> {
    let level = &info.levels[number];
    let plan = &info.loops[selected(info, number)?].plan;
    let table_id = required(source.table, "missing WHERE rewrite table")?;
    let (db, table) = if Context::is_transient_table_id(table_id) {
        (None, context.transient_table_owned(table_id)?)
    } else {
        let db = services.database_for_table(context, table_id)?;
        (Some(db), context.catalog_table_owned(db, table_id)?)
    };
    let index;
    let index = if let Some(transient) = services.transient_index(id) {
        transient
    } else {
        index = context.catalog_index_owned(required(db, "catalog index has no database")?, id)?;
        &index
    };
    if index.table != table_id {
        return Err(internal("WHERE rewrite index belongs to a different table"));
    }
    let cursor = required(level.index_cursor, "missing WHERE rewrite index cursor")?;
    if index.has_expression {
        context.with_parse(|parse| {
            disable_indexed_exprs(&mut parse.indexed_exprs, cursor);
            Ok(())
        })?;
    }
    let primary;
    let storage_order = if !table.has_rowid() {
        let db = required(db, "WITHOUT ROWID table has no database")?;
        let id = primary_index(context, db, &table)?;
        primary = context.catalog_index_owned(db, id)?;
        StorageOrder::Primary(&primary.columns)
    } else if table.flags.contains(TableFlags::HAS_VIRTUAL) {
        StorageOrder::Generated(&table.columns)
    } else {
        StorageOrder::Table
    };
    let body = required(level.body, "missing WHERE loop body")?;
    let end = if info.one_pass == OnePass::Off || !table.has_rowid() {
        end
    } else {
        // For rowid-table DML, the caller's writes still require the table cursor.
        required(info.end_where, "missing WHERE body boundary")?
    };
    let table_cursor = required(level.table_cursor, "missing WHERE rewrite table cursor")?;
    let rewrite = IndexRewrite {
        table_cursor,
        cursor,
        storage_order,
        index: &index.columns,
        covering: plan.flags & WHERE_IDX_ONLY != 0,
    };
    // Skip the first instruction of the scan, which does not read the table.
    context.with_vdbe(|vdbe| rewrite.apply(vdbe.code(), body.0 + 1..end.0))
}

struct IndexRewrite<'a> {
    table_cursor: CursorId,
    cursor: CursorId,
    storage_order: StorageOrder<'a>,
    index: &'a [IndexedColumn],
    covering: bool,
}

enum StorageOrder<'a> {
    Table,
    Generated(&'a [core::sqliteint::Column]),
    Primary(&'a [IndexedColumn]),
}

impl IndexRewrite<'_> {
    fn table_column(&self, position: usize) -> DbResult<IndexedColumn> {
        let column = match self.storage_order {
            StorageOrder::Table => position,
            StorageOrder::Generated(columns) => {
                crate::build::catalog::storage_column_to_table(columns, position)?
            }
            StorageOrder::Primary(columns) => {
                return match columns.get(position) {
                    Some(&column @ IndexedColumn::Column(_)) => Ok(column),
                    _ => Err(internal("invalid WITHOUT ROWID storage column")),
                }
            }
        };
        Ok(IndexedColumn::Column(
            u16::try_from(column).map_err(|_| internal("invalid table column"))?,
        ))
    }

    fn apply(&self, code: &mut ProgramBuilder, span: Range<u32>) -> DbResult<bool> {
        let mut missing = false;
        for at in span.map(Pc) {
            let op = code.instruction_mut(at)?;
            if !matches!(
                op.opcode,
                Opcode::Column | Opcode::Rowid | Opcode::IfNullRow
            ) || op.p1.as_cursor()? != self.table_cursor
            {
                continue;
            }
            if op.opcode == Opcode::Column {
                let position = usize::try_from(op.p2.as_i32()?)
                    .map_err(|_| internal("invalid storage column"))?;
                let column = self.table_column(position)?;
                if let Some(index_column) = self.index.iter().position(|&entry| entry == column) {
                    op.p2 = Operand::Int(count(index_column)?);
                } else {
                    if self.covering {
                        return Err(internal("internal query planner error"));
                    }
                    missing = true;
                    continue;
                }
            } else if op.opcode == Opcode::Rowid {
                op.opcode = Opcode::IdxRowid;
            }
            op.p1 = Operand::Cursor(self.cursor);
            opcode_rewrite_trace(at, op);
        }
        Ok(missing)
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::expr::emit::ExprEmitServices;
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;
    use crate::wherecode::InLoopIndex;
    use core::sqliteint::{
        Affinity, AggInfo, AggInfoId, AuthorizerDecision, AuthorizerRequest, CollationHost, Column,
        ColumnFlags, ColumnType, ConflictAction, ConnectionId, ConnectionView, DiagnosticHost, Encoding,
        ExprLiteral, ExprOp, ExprOrigin, FunctionResolution, IndexKind, IndexSample, OpenState,
        Schema, SchemaId, SchemaInitInfo, SourceArguments, SqlHost, StatementId, Table, TableId,
        TableKind, Trigger, TriggerId, VirtualTableId,
    };
    use core::sqlitelimit::HARD_LIMITS;
    use core::vdbemem::Mem;
    use syntax::parse::TK_INTEGER;
    use vm::{Program, ProgramLayout};

    pub(in crate::where_plan) const TABLE: TableId = TableId(1);
    pub(in crate::where_plan) const INDEX: IndexId = IndexId(2);
    const SCHEMA: SchemaId = SchemaId(3);

    pub(in crate::where_plan) fn column(flags: ColumnFlags) -> Column {
        Column {
            name: b"c".as_slice().into(),
            declared_type: None,
            standard_type: ColumnType::Custom,
            collation: None,
            affinity: Affinity::Integer,
            not_null: ConflictAction::None,
            size_estimate: 1,
            name_hash: 0,
            default_index: None,
            flags,
        }
    }

    fn literal(value: u32) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
        expr.literal = ExprLiteral::Integer(value);
        expr.flags = ExprFlags::INT_VALUE.union(ExprFlags::LEAF);
        expr
    }

    pub(in crate::where_plan) struct Host {
        init: SchemaInitInfo,
        schema: Schema,
        table: Table,
        pub(in crate::where_plan) index: Index,
        pub(in crate::where_plan) progress_error: Option<DbError>,
        collations: crate::delete::tests::Host,
        fail_index_key: bool,
        key_requests: usize,
    }

    impl Host {
        pub(in crate::where_plan) fn new() -> Self {
            Self {
                init: Default::default(),
                schema: Default::default(),
                table: Table {
                    name: b"t".as_slice().into(),
                    columns: vec![column(ColumnFlags::default()); 2],
                    indexes: Vec::new(),
                    affinities: vec![Affinity::Integer; 2],
                    checks_or_view_column_names: Default::default(),
                    root: SchemaRoot::Page(2),
                    flags: Default::default(),
                    integer_primary_key_column: None,
                    non_virtual_columns: 2,
                    row_estimate: 20,
                    row_size_estimate: 24,
                    key_conflict: ConflictAction::None,
                    kind: TableKind::Ordinary {
                        add_column_offset: 0,
                        foreign_keys: Vec::new(),
                        defaults: Default::default(),
                    },
                    triggers: Vec::new(),
                    schema: SCHEMA,
                    column_hashes: [0; 16],
                },
                index: Index {
                    name: b"i".as_slice().into(),
                    columns: vec![IndexedColumn::Column(0), IndexedColumn::Rowid],
                    row_estimates: vec![20, 2],
                    table: TABLE,
                    affinities: vec![Affinity::Integer; 2],
                    schema: SCHEMA,
                    sort_orders: vec![Default::default(); 2],
                    collations: vec![KeyCollation::IntrinsicBinary, KeyCollation::IntrinsicBinary],
                    predicate: None,
                    expressions: Default::default(),
                    root: SchemaRoot::Page(4),
                    row_size_estimate: 12,
                    key_columns: 1,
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
                    not_indexed_columns: 2,
                },
                progress_error: None,
                collations: crate::delete::tests::Host::new(),
                fail_index_key: false,
                key_requests: 0,
            }
        }
    }

    macro_rules! unexpected_mut {
        ($(fn $method:ident($($arg:ty),*) -> $result:ty;)+) => {
            $(fn $method(&mut self, $(_: $arg),*) -> $result {
                panic!("unexpected test service: {}", stringify!($method))
            })+
        };
    }

    macro_rules! unexpected_ref {
        ($(fn $method:ident($($arg:ty),*) -> $result:ty;)+) => {
            $(fn $method(&self, $(_: $arg),*) -> $result {
                panic!("unexpected test service: {}", stringify!($method))
            })+
        };
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &[],
                encoding: Encoding::Utf8,
                flags: ConnectionFlags::default(),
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
                shared_cache: true,
            })
        }

        fn table(&self, id: TableId) -> DbResult<&Table> {
            assert_eq!(id, TABLE);
            Ok(&self.table)
        }

        fn index(&self, id: IndexId) -> DbResult<&Index> {
            assert_eq!(id, INDEX);
            Ok(&self.index)
        }

        fn index_key_info(
            &mut self,
            _: &mut Parse<'_>,
            db: DbId,
            id: IndexId,
        ) -> DbResult<Arc<KeyInfo>> {
            assert_eq!((db, id), (DbId::MAIN, INDEX));
            self.key_requests += 1;
            if self.fail_index_key {
                return Err(DbError::new(
                    ResultCode::ERROR_RETRY,
                    "missing index collation",
                ));
            }
            Ok(Arc::new(KeyInfo::Index {
                encoding: Encoding::Utf8,
                key_fields: 1,
                fields: (0..2)
                    .map(|_| KeyField {
                        collation: KeyCollation::IntrinsicBinary,
                        sort: Default::default(),
                    })
                    .collect(),
            }))
        }

        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self
        }

        fn collations(&mut self) -> &mut dyn CollationHost {
            &mut self.collations
        }

        unexpected_ref! {
            fn trigger(TriggerId) -> DbResult<&Trigger>;
            fn index_samples(IndexId) -> DbResult<&[IndexSample]>;
            fn retained_binding(StatementId, NonZeroU32) -> DbResult<Option<&Mem<'_>>>;
            fn find_function(&[u8], i16, Encoding, bool) -> FunctionResolution<'_>;
        }
        unexpected_mut! {
            fn install_schema_object(DbId, SchemaObject) -> DbResult<()>;
            fn authorize(AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision>;
            fn connect_vtab(&mut Parse<'_>, TableId) -> DbResult<VirtualTableId>;
            fn best_index(VirtualTableId, VtabPlanRequest<'_>) -> DbResult<VtabPlan>;
            fn read_schema(&mut Parse<'_>) -> DbResult<()>;
            fn open_temp_database(&mut Parse<'_>) -> DbResult<()>;
            fn set_text_encoding(Encoding) -> DbResult<()>;
            fn set_connection_flags(ConnectionFlags, ConnectionFlags) -> DbResult<()>;
            fn sql_host() -> &mut dyn SqlHost;
        }
    }

    impl DiagnosticHost for Host {
        fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Err(self
                .progress_error
                .take()
                .expect("unexpected progress check"))
        }

        unexpected_mut! {
            fn report_error(ResultCode, u32, &str) -> ResultCode;
            fn corrupt_error(u32) -> ResultCode;
            fn misuse_error(u32) -> ResultCode;
            fn cantopen_error(u32) -> ResultCode;
            fn error_msg(&mut Parse<'_>, DbError) -> ();
            fn error_to_parser(&mut Parse<'_>, ResultCode) -> ResultCode;
            fn error(ResultCode) -> ();
            fn error_clear() -> ();
            fn error_with_msg(DbError) -> ();
            fn system_error(ResultCode) -> ();
            fn record_error_byte_offset(Option<usize>) -> ();
            fn record_error_offset_of_expr(&Expr) -> ();
            fn api_exit(ResultCode) -> ResultCode;
        }
        unexpected_ref! { fn err_str(ResultCode) -> &'static str; }
    }

    pub(in crate::where_plan) struct Services;

    impl ExprEmitServices for Services {
        fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
            match expr.literal {
                ExprLiteral::Integer(value) => Ok(literal(value)),
                _ => panic!("unexpected test expression"),
            }
        }

        fn database_for_table(&self, _: &Context<'_, '_, '_>, id: TableId) -> DbResult<DbId> {
            assert_eq!(id, TABLE);
            Ok(DbId::MAIN)
        }

        unexpected_ref! { fn aggregate(AggInfoId) -> DbResult<&AggInfo>; }
        unexpected_mut! {
            fn code_subselect(&mut Context<'_, '_, '_>, &Expr) -> DbResult<Register>;
            fn code_in(&mut Context<'_, '_, '_>, &Expr, Operand, Operand, &mut crate::expr::emit::ExprCodeState) -> DbResult<()>;
        }
    }

    impl WherePlanner for Services {
        fn where_find_term<'a>(
            &mut self,
            _: &mut Context<'_, '_, '_>,
            _: (&'a WhereClause, &[&'a WhereClause]),
            _: (CursorId, i16),
            _: Bitmask,
            _: u32,
            _: Option<&Index>,
        ) -> DbResult<Option<&'a WhereTerm>> {
            panic!("unexpected term lookup")
        }

        fn where_might_rerun_after_write(
            select: Option<&Select>,
            writes: core::sqliteint::DbMask,
        ) -> bool {
            where_might_rerun_after_write(select, writes)
        }
    }

    impl WhereCodeServices for Services {
        fn where_begin(
            &mut self,
            context: &mut Context<'_, '_, '_>,
            source: &SrcList,
            predicate: Option<&Expr>,
            flags: WhereFlags,
            cursor: Option<CursorId>,
        ) -> DbResult<WhereInfo> {
            let mut source = SrcList(
                source
                    .0
                    .iter()
                    .map(|item| self.duplicate_source(item))
                    .collect::<DbResult<_>>()?,
            );
            let mut args = begin(&mut source);
            args.predicate = predicate;
            args.options.flags = flags;
            args.options.auxiliary =
                cursor.map_or(WhereAuxiliary::None, WhereAuxiliary::IndexCursor);
            where_begin(context, &mut WhereLowerer(Services), args)
        }

        fn where_end(
            &mut self,
            context: &mut Context<'_, '_, '_>,
            source: &SrcList,
            info: WhereInfo,
        ) -> DbResult<()> {
            where_end(context, &mut WhereLowerer(Services), source, info)
        }

        fn duplicate_source(&mut self, source: &SrcItem) -> DbResult<SrcItem> {
            assert!(matches!(source.binding, SourceBinding::Unqualified));
            assert!(matches!(source.arguments, SourceArguments::None));
            Ok(SrcItem {
                table: source.table,
                cursor: source.cursor,
                join: source.join,
                col_used: source.col_used,
                not_indexed: source.not_indexed,
                ..SrcItem::default()
            })
        }

        unexpected_mut! {
            fn find_in_loop(&mut Context<'_, '_, '_>, &Expr) -> DbResult<InLoopIndex>;
            fn code_rhs_of_in(&mut Context<'_, '_, '_>, &Expr, CursorId) -> DbResult<()>;
            fn expr_affinity(&mut Context<'_, '_, '_>, &Expr) -> DbResult<Affinity>;
            fn expr_can_be_null(&mut Context<'_, '_, '_>, &Expr) -> DbResult<bool>;
            fn expr_is_table_constant(&Expr, CursorId) -> DbResult<bool>;
            fn primary_key_info(&mut Context<'_, '_, '_>, TableId) -> DbResult<Arc<KeyInfo>>;
        }
    }

    impl WhereEmitServices for Services {
        unexpected_mut! { fn install_transient_index(Index) -> DbResult<IndexId>; }
    }

    pub(in crate::where_plan) fn prepare(
        host: &mut Host,
        body: impl FnOnce(&mut Context<'_, '_, '_>) -> DbResult<()>,
    ) -> DbResult<Arc<Program>> {
        let mut parse = Parse {
            query_loop_estimate: 17,
            ..Parse::default()
        };
        let mut state = CompileState::new(host, &mut parse, 1000);
        let mut context =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        body(&mut context)?;
        op(&mut context, Opcode::Halt, [ZERO; 3])?;
        let tail = context.into_tail();
        Ok(state
            .finish(b"", tail, false, false, false)?
            .unwrap()
            .program)
    }

    fn scan(cursor: CursorId) -> SrcItem {
        SrcItem {
            table: Some(TABLE),
            cursor: Some(cursor),
            col_used: 1,
            not_indexed: true,
            ..SrcItem::default()
        }
    }

    fn begin<'a>(source: &'a mut SrcList) -> WhereBegin<'a> {
        WhereBegin {
            source,
            predicate: None,
            order_by: None,
            result: None,
            select: None,
            options: WherePlanOptions {
                select: None,
                flags: WhereFlags::ORDER_BY_NORMAL,
                auxiliary: WhereAuxiliary::None,
            },
        }
    }

    #[test]
    fn bloom_key_emission_error_preserves_both_expression_caches() {
        let mut host = Host::new();
        host.index.columns[0] = IndexedColumn::Expression;
        host.index.has_expression = true;
        // The key has a collation and a column slot, but no expression body to emit.
        let result = prepare(&mut host, |context| {
            let cursor = context.alloc_cursors(NonZeroU32::MIN)?;
            let source = SrcList(vec![SrcItem {
                name: Some(b"t".as_slice().into()),
                ..scan(cursor)
            }]);
            let cache_entry = |value, index_column| IndexedExpr {
                expr: literal(value),
                table_cursor: cursor,
                index_cursor: CursorId(5),
                index_column,
                maybe_null_row: true,
                affinity: Affinity::Integer,
            };
            context.with_parse(|parse| {
                parse.indexed_exprs.push(cache_entry(11, 0));
                parse.partial_index_exprs.push(cache_entry(27, 1));
                Ok(())
            })?;
            let mut info = init_info(
                &WherePlanOptions {
                    flags: WhereFlags::default(),
                    auxiliary: WhereAuxiliary::None,
                    select: None,
                },
                ZERO,
                0,
                WhereMaskSet::from_sources(&source)?,
                1,
            )?;
            info.levels[0].table_cursor = Some(cursor);
            info.levels[0].selected_loop = Some(0);
            info.loops.push(WhereLoop {
                plan: WhereLoopPlan {
                    flags: WHERE_INDEXED | WHERE_BLOOMFILTER,
                    detail: WhereLoopDetail::Btree(WhereBtreeLoop {
                        index: Some(INDEX),
                        equalities: 1,
                        ..WhereBtreeLoop::default()
                    }),
                    ..WhereLoopPlan::default()
                },
                terms: Vec::new(),
            });
            let result = construct_bloom_filter(
                context,
                &mut WhereLowerer(Services),
                &source,
                &mut info,
                0,
                0,
            );
            assert!(
                info.levels[0].filter.is_some(),
                "filter construction did not reach key emission"
            );
            context.with_parse(|parse| {
                for (cache, value, column) in [
                    (&parse.indexed_exprs, 11, 0),
                    (&parse.partial_index_exprs, 27, 1),
                ] {
                    let [entry] = cache.as_slice() else {
                        panic!("expression cache was not restored")
                    };
                    assert!(matches!(entry.expr.literal, ExprLiteral::Integer(n) if n == value));
                    assert_eq!(
                        (entry.table_cursor, entry.index_cursor, entry.index_column),
                        (cursor, CursorId(5), column)
                    );
                    assert_eq!(entry.affinity, Affinity::Integer);
                    assert!(entry.maybe_null_row);
                }
                Ok(())
            })?;
            result
        });
        assert_eq!(result.err(), Some(internal("missing indexed expression")));
    }

    #[test]
    fn indexed_scan_rewrites_the_body_and_keeps_extended_open_errors() {
        let run = |context: &mut Context<'_, '_, '_>| {
            let mut lowerer = WhereLowerer(Services);
            let cursor = context.alloc_cursors(NonZeroU32::MIN)?;
            let mut item = scan(cursor);
            item.not_indexed = false;
            item.arguments = SourceArguments::IndexedBy {
                name: b"i".as_slice().into(),
                index: Some(INDEX),
            };
            let mut source = SrcList(vec![item]);
            let info = match where_begin(context, &mut lowerer, begin(&mut source)) {
                Ok(info) => info,
                Err(error) => {
                    assert_eq!(
                        context.with_parse(|parse| Ok(parse.query_loop_estimate))?,
                        17
                    );
                    return Err(error);
                }
            };
            let dst = context.alloc_registers(NonZeroU32::MIN)?;
            op(
                context,
                Opcode::Column,
                [Operand::Cursor(cursor), ZERO, Operand::Register(dst)],
            )?;
            op(
                context,
                Opcode::Rowid,
                [Operand::Cursor(cursor), Operand::Register(dst), ZERO],
            )?;
            where_end(context, &mut lowerer, &source, info)?;
            assert_eq!(
                context.with_parse(|parse| Ok(parse.query_loop_estimate))?,
                17
            );
            assert_eq!(context.with_parse(|parse| Ok(parse.table_locks.len()))?, 1);
            Ok(())
        };
        let mut host = Host::new();
        host.table.indexes.push(INDEX);
        let program = prepare(&mut host, run).unwrap();
        assert_eq!(host.key_requests, 1);
        let ops = program.instructions();
        let open = ops
            .iter()
            .filter(|op| op.opcode == Opcode::OpenRead)
            .collect::<Vec<_>>();
        assert_eq!(open.len(), 1);
        assert_eq!(open[0].p2, Operand::Int(4));
        assert!(matches!(open[0].p4, P4::KeyInfo(_)));
        for opcode in [Opcode::Column, Opcode::IdxRowid] {
            assert_eq!(
                ops.iter().find(|op| op.opcode == opcode).unwrap().p1,
                open[0].p1
            );
        }

        host.fail_index_key = true;
        let Err(error) = prepare(&mut host, run) else {
            panic!("index key error was swallowed")
        };
        assert_eq!(error.code, ResultCode::ERROR_RETRY);
        assert_eq!(error.message_bytes(), b"missing index collation");
    }

    #[test]
    fn left_join_exhaustion_nulls_the_inner_cursor_then_reenters_the_body() {
        let mut host = Host::new();
        let program = prepare(&mut host, |context| {
            let mut lowerer = WhereLowerer(Services);
            let mut source = SrcList(vec![
                scan(context.alloc_cursors(NonZeroU32::MIN)?),
                SrcItem {
                    join: JoinType::LEFT,
                    ..scan(context.alloc_cursors(NonZeroU32::MIN)?)
                },
            ]);
            let info = where_begin(context, &mut lowerer, begin(&mut source))?;
            op(context, Opcode::Noop, [ZERO; 3])?;
            where_end(context, &mut lowerer, &source, info)
        })
        .unwrap();
        let ops = program.instructions();
        let inner = Operand::Cursor(CursorId(1));
        let rewind = ops
            .iter()
            .find(|op| op.opcode == Opcode::Rewind && op.p1 == inner)
            .unwrap();
        let check = rewind.p2.as_address().unwrap().0 as usize;
        assert_eq!(ops[check].opcode, Opcode::IfPos);
        assert_eq!(
            (ops[check + 1].opcode, ops[check + 1].p1),
            (Opcode::NullRow, inner)
        );
        assert_eq!(ops[check + 2].opcode, Opcode::Goto);
        let fallback = ops[check + 2].p2.as_address().unwrap().0 as usize;
        assert_eq!(
            (ops[fallback].opcode, ops[fallback].p1),
            (Opcode::Integer, Operand::Int(1))
        );
        let outer_step = ops[check].p2.as_address().unwrap().0 as usize;
        assert_eq!(
            (ops[outer_step].opcode, ops[outer_step].p1),
            (Opcode::Next, Operand::Cursor(CursorId(0)))
        );
    }

    #[test]
    fn right_join_reenters_the_matched_row_subroutine_from_the_unmatched_scan() {
        let mut host = Host::new();
        let mut subroutine = None;
        let program = prepare(&mut host, |context| {
            let mut lowerer = WhereLowerer(Services);
            let mut source = SrcList(vec![
                SrcItem {
                    join: JoinType::LEFT_OF_RIGHT_JOIN,
                    ..scan(context.alloc_cursors(NonZeroU32::MIN)?)
                },
                SrcItem {
                    join: JoinType::RIGHT.union(JoinType::OUTER),
                    ..scan(context.alloc_cursors(NonZeroU32::MIN)?)
                },
            ]);
            let info = where_begin(context, &mut lowerer, begin(&mut source))?;
            let join = info.levels[1].right_join.as_ref().unwrap();
            subroutine = Some((join.subroutine, join.return_register, join.match_cursor));
            op(context, Opcode::Noop, [ZERO; 3])?;
            where_end(context, &mut lowerer, &source, info)?;
            assert_eq!(
                context.with_parse(|p| Ok(p.within_right_join_subroutine))?,
                0
            );
            Ok(())
        })
        .unwrap();
        let (entry, ret, matches) = subroutine.unwrap();
        let ops = program.instructions();
        assert_eq!(ops[entry.0 as usize].opcode, Opcode::Noop);
        assert!(ops
            .iter()
            .any(|op| op.opcode == Opcode::Found && op.p1 == Operand::Cursor(matches)));
        assert!(ops
            .iter()
            .any(|op| op.opcode == Opcode::Return && op.p1 == Operand::Register(ret)));
        let call = ops
            .iter()
            .position(|op| op.opcode == Opcode::Gosub && op.p2 == Operand::Address(entry))
            .unwrap();
        let left_null = ops
            .iter()
            .position(|op| op.opcode == Opcode::NullRow && op.p1 == Operand::Cursor(CursorId(0)))
            .unwrap();
        assert!((entry.0 as usize) < left_null && left_null < call);
    }

    #[test]
    fn in_loop_null_entries_bypass_affinity_dependent_early_out() {
        let mut host = Host::new();
        let program = prepare(&mut host, |context| {
            let cursor = context.alloc_cursors(NonZeroU32::new(2).unwrap())?;
            let key = context.alloc_registers(NonZeroU32::MIN)?;
            let rhs = Operand::Cursor(cursor);
            let reg = Operand::Register(key);
            op(context, Opcode::Rewind, [rhs, ZERO, ZERO])?;
            let top = op(context, Opcode::Column, [rhs, ZERO, reg])?;
            let null_jump = label(context)?;
            op(context, Opcode::IsNull, [reg, null_jump, ZERO])?;
            finish_in_loop(
                context,
                &WhereLevel {
                    left_join: Some(key),
                    index_cursor: Some(CursorId(cursor.0 + 1)),
                    ..WhereLevel::default()
                },
                WHERE_IN_EARLYOUT,
                &InLoop {
                    cursor,
                    top,
                    key_base: key,
                    key_prefix: 1,
                    null_jump,
                    end_op: Opcode::Next,
                },
            )
        })
        .unwrap();
        let ops = program.instructions();
        let addr = |opcode| ops.iter().position(|op| op.opcode == opcode).unwrap();
        let next = addr(Opcode::Next);
        assert_eq!(
            ops[addr(Opcode::IsNull)].p2,
            Operand::Address(Pc(next as u32))
        );
        for opcode in [Opcode::Rewind, Opcode::IfNullRow, Opcode::IfNoHope] {
            assert_eq!(
                ops[addr(opcode)].p2,
                Operand::Address(Pc((next + 1) as u32))
            );
        }
    }

    #[test]
    fn rejects_sixty_five_sources_before_allocating_loop_state() {
        let mut host = Host::new();
        let Err(error) = prepare(&mut host, |context| {
            let mut source = SrcList((0..=BMS).map(|n| scan(CursorId(n))).collect());
            where_begin(context, &mut WhereLowerer(Services), begin(&mut source))?;
            Ok(())
        }) else {
            panic!("oversized join was accepted")
        };
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(error.message_bytes(), b"at most 64 tables in a join");
    }

    #[test]
    fn index_rewrite_maps_storage_order_and_reports_real_coverage() {
        let mut code = ProgramBuilder::new(ProgramLayout::default());
        for (opcode, p1, p2) in [
            (Opcode::Column, 2, 1), // Outside the rewrite range.
            (Opcode::Column, 2, 1), // Generated column 1 isn't stored; this is column 2.
            (Opcode::Column, 2, 0), // Not covered.
            (Opcode::IfNullRow, 2, 4),
            (Opcode::Rowid, 3, 1), // Other cursor.
        ] {
            code.emit(Instruction::new(opcode, p1, p2, 0)).unwrap();
        }
        let cols = [
            column(ColumnFlags::default()),
            column(ColumnFlags::VIRTUAL),
            column(ColumnFlags::default()),
        ];
        let rewrite = IndexRewrite {
            table_cursor: CursorId(2),
            cursor: CursorId(5),
            storage_order: StorageOrder::Generated(&cols),
            index: &[IndexedColumn::Column(2), IndexedColumn::Rowid],
            covering: false,
        };
        assert!(rewrite.apply(&mut code, 1..5).unwrap());
        assert_eq!(code.instruction_mut(Pc(0)).unwrap().p1, Operand::Int(2));
        let covered = code.instruction_mut(Pc(1)).unwrap();
        assert_eq!(
            (covered.p1, covered.p2),
            (Operand::Cursor(CursorId(5)), ZERO)
        );
        assert_eq!(
            code.instruction_mut(Pc(3)).unwrap().p1,
            Operand::Cursor(CursorId(5))
        );
        assert_eq!(code.instruction_mut(Pc(4)).unwrap().opcode, Opcode::Rowid);
        let strict = IndexRewrite {
            covering: true,
            ..rewrite
        };
        assert_eq!(
            strict.apply(&mut code, 2..3).unwrap_err().code,
            ResultCode::INTERNAL
        );
        let primary = IndexRewrite {
            storage_order: StorageOrder::Primary(&[
                IndexedColumn::Column(2),
                IndexedColumn::Column(0),
            ]),
            ..strict
        };
        assert!(!primary.apply(&mut code, 2..3).unwrap());
        assert_eq!(
            code.instruction_mut(Pc(2)).unwrap().p1,
            Operand::Cursor(CursorId(5))
        );
    }

    #[test]
    fn disabling_an_index_cursor_spares_outer_cursor_expressions() {
        let entry = |table, index, col| IndexedExpr {
            expr: literal(1),
            table_cursor: CursorId(table),
            index_cursor: CursorId(index),
            index_column: col,
            maybe_null_row: false,
            affinity: Affinity::Integer,
        };
        let mut entries = vec![entry(2, 5, 0), entry(2, 6, 1), entry(2, 5, 2)];
        disable_indexed_exprs(&mut entries, CursorId(5));
        assert_eq!(entries.len(), 1);
        assert_eq!(
            (
                entries[0].table_cursor,
                entries[0].index_cursor,
                entries[0].index_column
            ),
            (CursorId(2), CursorId(6), 1)
        );
    }
}
