//! INSERT, shared row-write constraint lowering, and VALUES coroutines.

use std::{iter::Enumerate, num::NonZeroU32, slice, sync::Arc};

use core::printf::{
    sqlite3_str_accum_finish, sqlite3_str_accum_init, sqlite3_str_appendf, FormattedString,
    PrintfArg, PrintfContext,
};
use core::sqliteint::{
    Affinity, AuthorizerDecision, AutoincInfo, Column, ColumnFlags, ColumnType, CompoundOp,
    ConflictAction, ConnectionFlags, CursorId, DbError, DbFlags, DbId, DbResult, Expr,
    ExprArguments, ExprFlags, ExprList, ExprOp, FkRequirement, IdList, Index, IndexId,
    IndexedColumn, KeyCollation, NameContext, OnePass, Pc, Register, ResolverScopes, ResultCode,
    SchemaLoadState, Select, SelectDestKind, SelectFlags, SelectSpec, SourceArguments,
    SourceBinding, SrcItem, SrcList, Subquery, Table, TableFlags, TableKind, TriggerOp,
    TriggerTiming, Upsert, VirtualTableId, OPFLAG_APPEND, OPFLAG_BULKCSR, OPFLAG_ISNOOP,
    OPFLAG_ISUPDATE, OPFLAG_LASTROWID, OPFLAG_NCHANGE, OPFLAG_PREFORMAT, OPFLAG_SAVEPOSITION,
    OPFLAG_USESEEKRESULT, SQLITE_JUMPIFNULL, SQLITE_NOTNULL, SQLITE_PRINTF_INTERNAL,
};
use syntax::parse::{TK_ASTERISK, TK_NULL};
use vm::Operand::{Address, Cursor, Int, Register as Reg};
use vm::{Label, Opcode, Operand, P4};

use crate::auth::{auth_check, auth_read_col};
use crate::build::catalog::authorize_default_functions;
use crate::build::sources_txn::{
    halt_constraint, may_abort, multi_write, rowid_constraint, unique_constraint,
};
use crate::delete::{
    code_change_count, copy_bytes, database_name, emit, error_parts, generate_row_delete,
    generate_row_index_delete, internal, is_read_only, label, op, open_index, open_rowid_table,
    parse_status, register_at, src_list_lookup, storage_offset, table_lock, DmlServices, RowDelete,
};
use crate::expr::analysis_subqueries::{expr_list_is_constant, is_rowid};
use crate::expr::ast_affinity::expr_affinity;
use crate::expr::emit::{ExprEmitServices, ExprEmitter, SelfTable};
use crate::expr::matching_aggregates::{
    expr_compare, expr_list_compare, get_temp_range, release_temp_range, ExprComparison,
    ExprListComparison,
};
use crate::fkey::{fk_check, fk_required, FkRow};
use crate::resolve::Resolver;
use crate::select::compound::sqlite3_select_wrong_num_terms_error;
use crate::select::emit::{sqlite3_select, SelectEmission};
use crate::select::output::{select_dest_init, select_new};
use crate::spine::CompileContext;
use crate::trigger::{
    code_row_trigger, triggers_exist, ReturningScope, RowTriggerCall, RowTriggers, TriggerTable,
};
use crate::update::{sqlite3_update, UpdateInput, UpsertUpdate};
use crate::upsert::{
    prepare_upsert_update, reject_explicit_nulls, upsert_analyze_target, upsert_next_is_ipk,
    upsert_of_index,
};
use crate::wherecode::{append_source_name, ExplainSourceName, WhereLowerer};
use crate::whereint::PlanningTable;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const ZERO: Operand = Int(0);
const ONE: NonZeroU32 = NonZeroU32::MIN;
const SQLITE_INSERT: i32 = 18;
const SQLITE_SELECT: i32 = 21;
const CORRUPT_SEQUENCE: ResultCode = ResultCode(11 | (2 << 8));
const CONSTRAINT_CHECK: ResultCode = ResultCode(19 | (1 << 8));
const CONSTRAINT_NOTNULL: ResultCode = ResultCode(19 | (5 << 8));
const CKCNSTRNT_COLUMN: u8 = 0x01;
const CKCNSTRNT_ROWID: u8 = 0x02;

fn width(n: usize) -> DbResult<NonZeroU32> {
    u32::try_from(n)
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or_else(|| internal("invalid INSERT operand width"))
}

fn int(n: usize) -> DbResult<Operand> {
    i32::try_from(n)
        .map(Int)
        .map_err(|_| internal("INSERT operand exceeds VDBE range"))
}

fn cursor_at(first: CursorId, offset: usize) -> DbResult<CursorId> {
    register_at(Register(first.0), offset).map(|r| CursorId(r.0))
}

fn pc(context: &mut Context<'_, '_, '_>) -> DbResult<Pc> {
    context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))
}

fn goto(context: &mut Context<'_, '_, '_>, dest: Operand) -> DbResult<()> {
    op(context, Opcode::Goto, [ZERO, dest, ZERO]).map(|_| ())
}

fn temp(context: &mut Context<'_, '_, '_>, n: usize) -> DbResult<Register> {
    context.with_parse(|parse| get_temp_range(parse, width(n)?.get()))
}

fn release(context: &mut Context<'_, '_, '_>, reg: Register, n: usize) -> DbResult<()> {
    context.with_parse(|parse| {
        release_temp_range(parse, reg, width(n)?.get());
        Ok(())
    })
}

fn top_level(context: &Context<'_, '_, '_>) -> bool {
    !context.is_nested() && context.active_trigger_id().is_none()
}

fn column_expression<'a>(table: &'a Table, column: &Column) -> DbResult<Option<&'a Expr>> {
    let (TableKind::Ordinary { defaults, .. }, Some(index)) = (&table.kind, column.default_index)
    else {
        return Ok(None);
    };
    defaults
        .0
        .get(usize::from(index.get() - 1))
        .map(|item| Some(&item.expr))
        .ok_or_else(|| internal("column expression index out of bounds"))
}

fn primary_index(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
) -> DbResult<Option<(usize, IndexId)>> {
    if table.has_rowid() {
        return Ok(None);
    }
    for (ordinal, &id) in table.indexes.iter().enumerate() {
        if context.catalog_index(db, id)?.is_primary_key() {
            return Ok(Some((ordinal, id)));
        }
    }
    Err(internal("missing WITHOUT ROWID primary key"))
}

pub(crate) fn sqlite3_open_table(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
    cursor: CursorId,
    opcode: Opcode,
) -> DbResult<()> {
    if table.is_virtual || table.is_view || !matches!(opcode, Opcode::OpenRead | Opcode::OpenWrite)
    {
        return Err(internal("invalid ordinary table open"));
    }
    table_lock(context, db, table, opcode == Opcode::OpenWrite)?;
    if let Some((_, primary)) = primary_index(context, db, table)? {
        open_index(context, db, primary, cursor, opcode, 0)
    } else {
        open_rowid_table(context, db, table, cursor, opcode)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct WriteCursors {
    pub(crate) data: CursorId,
    pub(crate) first_index: CursorId,
}

pub(crate) fn sqlite3_open_table_and_indices(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
    opcode: Opcode,
    mut flags: u8,
    base: Option<CursorId>,
    to_open: Option<&[bool]>,
) -> DbResult<Option<WriteCursors>> {
    if table.is_virtual {
        return Ok(None);
    }
    let count = table.indexes.len() + 1;
    if table.is_view
        || !matches!(opcode, Opcode::OpenRead | Opcode::OpenWrite)
        || (opcode == Opcode::OpenRead && flags != 0)
        || to_open.is_some_and(|mask| mask.len() != count)
    {
        return Err(internal("invalid table and index open"));
    }
    let base = if let Some(base) = base {
        let end = cursor_at(base, count)?.0;
        context.with_parse(|parse| {
            parse.cursors = parse.cursors.max(end);
            Ok(())
        })?;
        base
    } else {
        context.alloc_cursors(width(count)?)?
    };
    let first_index = cursor_at(base, 1)?;
    let primary = primary_index(context, db, table)?.map(|(pos, _)| pos);
    table_lock(context, db, table, opcode == Opcode::OpenWrite)?;
    if primary.is_none() && to_open.is_none_or(|mask| mask[0]) {
        open_rowid_table(context, db, table, base, opcode)?;
    }
    for (pos, &index) in table.indexes.iter().enumerate() {
        if primary == Some(pos) {
            flags = 0;
        }
        if to_open.is_none_or(|mask| mask[pos + 1]) {
            open_index(
                context,
                db,
                index,
                cursor_at(first_index, pos)?,
                opcode,
                flags,
            )?;
        }
    }
    Ok(Some(WriteCursors {
        data: primary.map_or(Ok(base), |pos| cursor_at(first_index, pos))?,
        first_index,
    }))
}

fn compute_index_aff_str(
    table: &Table,
    index: &Index,
    mut values: Vec<Affinity>,
) -> DbResult<Vec<Affinity>> {
    values.try_reserve_exact(index.columns.len())?;
    for (position, column) in index.columns.iter().enumerate() {
        let affinity = match *column {
            IndexedColumn::Rowid => Affinity::Integer,
            IndexedColumn::Column(column) => {
                table
                    .columns
                    .get(usize::from(column))
                    .ok_or_else(|| internal("index column out of bounds"))?
                    .affinity
            }
            IndexedColumn::Expression => {
                let expr = &index
                    .expressions
                    .0
                    .get(position)
                    .ok_or_else(|| internal("missing index expression"))?
                    .expr;
                expr_affinity(expr, |id| {
                    (id == index.table)
                        .then_some(table)
                        .ok_or_else(|| internal("index expression references another table"))
                })?
            }
        };
        values.push(match affinity {
            Affinity::None | Affinity::Blob => Affinity::Blob,
            Affinity::Text => Affinity::Text,
            _ => Affinity::Numeric,
        });
    }
    Ok(values)
}

pub(crate) fn sqlite3_index_affinity_str<'a>(
    table: &Table,
    index: &'a mut Index,
) -> DbResult<&'a [Affinity]> {
    if index.affinities.is_empty() {
        let values = std::mem::take(&mut index.affinities);
        index.affinities = compute_index_aff_str(table, index, values)?;
    }
    Ok(&index.affinities)
}

pub(crate) fn sqlite3_table_affinity_str(columns: &[Column]) -> DbResult<Vec<Affinity>> {
    let mut values = Vec::new();
    values.try_reserve_exact(columns.len())?;
    values.extend(
        columns
            .iter()
            .filter(|column| !column.flags.contains(ColumnFlags::VIRTUAL))
            .map(|column| column.affinity),
    );
    while matches!(values.last(), Some(Affinity::None | Affinity::Blob)) {
        values.pop();
    }
    Ok(values)
}

fn table_affinity(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    table: &PlanningTable,
    first: Option<Register>,
    skip_generated: bool,
) -> DbResult<()> {
    if table.flags.contains(TableFlags::STRICT) {
        may_abort(context)?;
        if let Some(first) = first {
            emit(
                context,
                Opcode::TypeCheck,
                [
                    Reg(first),
                    Int(i32::from(table.non_virtual_columns)),
                    Int(i32::from(skip_generated)),
                ],
                P4::Table(target.id),
                0,
            )?;
        } else {
            context.with_vdbe(|vdbe| {
                let code = vdbe.code();
                let tail = Pc(code
                    .next_pc()
                    .0
                    .checked_sub(1)
                    .ok_or_else(|| internal("missing MakeRecord"))?);
                let record = code.instruction_mut(tail)?;
                if record.opcode != Opcode::MakeRecord {
                    return Err(internal("expected MakeRecord for STRICT table affinity"));
                }
                let original = record.clone();
                code.emit(original)?;
                let record = code.instruction_mut(tail)?;
                record.opcode = Opcode::TypeCheck;
                record.p3 = ZERO;
                record.p4 = P4::Table(target.id);
                record.p5 = 0;
                Ok(())
            })?;
        }
    } else {
        let mut affinities = sqlite3_table_affinity_str(&table.columns)?;
        if affinities.is_empty() {
            return Ok(());
        }
        if skip_generated {
            for (affinity, column) in affinities.iter_mut().zip(
                table
                    .columns
                    .iter()
                    .filter(|col| !col.flags.contains(ColumnFlags::VIRTUAL)),
            ) {
                if column.flags.contains(ColumnFlags::STORED) {
                    *affinity = Affinity::None;
                }
            }
        }
        let len = int(affinities.len())?;
        let p4 = P4::Affinities(Arc::from(affinities));
        if let Some(first) = first {
            emit(context, Opcode::Affinity, [Reg(first), len, ZERO], p4, 1)?;
        } else {
            context.with_vdbe(|vdbe| {
                let code = vdbe.code();
                let tail = Pc(code
                    .next_pc()
                    .0
                    .checked_sub(1)
                    .ok_or_else(|| internal("missing MakeRecord"))?);
                let record = code.instruction_mut(tail)?;
                if record.opcode != Opcode::MakeRecord {
                    return Err(internal("expected MakeRecord for table affinity"));
                }
                record.p4 = p4;
                Ok(())
            })?;
        }
    }
    Ok(())
}

pub(crate) fn sqlite3_table_affinity(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    table: &PlanningTable,
    first: Option<Register>,
) -> DbResult<()> {
    table_affinity(context, target, table, first, false)
}

fn reads_table(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
    instance: Option<VirtualTableId>,
) -> DbResult<bool> {
    let mut roots = Vec::new();
    roots.try_reserve_exact(1 + table.indexes.len())?;
    roots.push(table.root);
    for &id in &table.indexes {
        roots.push(context.catalog_index(db, id)?.root);
    }
    context.with_vdbe(|vdbe| {
        let code = vdbe.code();
        for address in 1..code.next_pc().0 {
            let insn = code.instruction_mut(Pc(address))?;
            if insn.opcode == Opcode::OpenRead
                && insn.p3.as_database()? == db
                && roots.contains(&core::sqliteint::SchemaRoot::Page(insn.p2.as_i32()? as u32))
            {
                return Ok(true);
            }
            if let (Opcode::VOpen, P4::VirtualTable(vtab)) = (insn.opcode, &insn.p4) {
                if Some(*vtab) == instance {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    })
}

// Like the source's expression-only walker, don't descend into SELECTs.
fn any_expr(expr: &Expr, mut visit: impl FnMut(&Expr) -> bool) -> bool {
    fn walk(mut expr: &Expr, visit: &mut impl FnMut(&Expr) -> bool) -> bool {
        loop {
            if visit(expr) {
                return true;
            }
            if expr
                .flags
                .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
            {
                return false;
            }
            if expr.left.as_deref().is_some_and(|left| walk(left, visit)) {
                return true;
            }
            if let Some(right) = expr.right.as_deref() {
                expr = right;
                continue;
            }
            return matches!(&expr.arguments, ExprArguments::List(list)
                if list.0.iter().any(|item| walk(&item.expr, visit)));
        }
    }
    walk(expr, &mut visit)
}

fn check_constraint_expr_node(expr: &Expr, changes: &[Option<usize>]) -> u8 {
    if expr.op != ExprOp::Column {
        return 0;
    }
    match usize::try_from(expr.column_or_variable) {
        Ok(column) if changes.get(column).is_some_and(Option::is_some) => CKCNSTRNT_COLUMN,
        Err(_) => CKCNSTRNT_ROWID,
        _ => 0,
    }
}

pub(crate) fn sqlite3_expr_references_updated_column(
    expr: &Expr,
    changes: &[Option<usize>],
    changes_rowid: bool,
) -> bool {
    let mask = CKCNSTRNT_COLUMN | if changes_rowid { CKCNSTRNT_ROWID } else { 0 };
    any_expr(expr, |node| {
        check_constraint_expr_node(node, changes) & mask != 0
    })
}

fn expr_column_flag_union(expr: &Expr, flags: &[ColumnFlags]) -> ColumnFlags {
    let mut union = ColumnFlags::default();
    any_expr(expr, |node| {
        if node.op == ExprOp::Column {
            if let Some(flag) = usize::try_from(node.column_or_variable)
                .ok()
                .and_then(|column| flags.get(column))
            {
                union.insert(*flag);
            }
        }
        false
    });
    union
}

fn visit_generated_columns(
    columns: &[Column],
    mut visit: impl FnMut(usize, &Column, &[ColumnFlags]) -> DbResult<bool>,
) -> DbResult<Option<&Column>> {
    let mut flags = Vec::new();
    flags.try_reserve_exact(columns.len())?;
    flags.extend(columns.iter().map(|col| {
        if col.flags.intersects(ColumnFlags::GENERATED) {
            col.flags.union(ColumnFlags::NOT_AVAILABLE)
        } else {
            col.flags
        }
    }));
    loop {
        let mut pending = None;
        let mut progress = false;
        for (pos, column) in columns.iter().enumerate() {
            if !flags[pos].contains(ColumnFlags::NOT_AVAILABLE) {
                continue;
            }
            if !visit(pos, column, &flags)? {
                pending = Some(column);
                continue;
            }
            flags[pos].remove(ColumnFlags::NOT_AVAILABLE);
            progress = true;
        }
        if pending.is_none() || !progress {
            return Ok(pending);
        }
    }
}

pub(crate) fn sqlite3_compute_generated_columns<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    target: TriggerTable,
    table: &PlanningTable,
    first: Register,
) -> DbResult<()> {
    table_affinity(context, target, table, Some(first), true)?;
    let cycle = visit_generated_columns(&table.columns, |pos, column, flags| {
        let catalog = context.catalog_table(target.db, target.id)?;
        let expression = column_expression(catalog, column)?
            .ok_or_else(|| internal("missing generation expression"))?;
        if expr_column_flag_union(expression, flags).contains(ColumnFlags::NOT_AVAILABLE) {
            return Ok(false);
        }
        let slot = storage_offset(&table.columns, table.non_virtual_columns, pos as u16)?;
        ExprEmitter::new(context, &mut lowerer.0).with_self_table(
            SelfTable::Registers(first),
            |emitter| {
                emitter.expr_code_generated_column(target.id, pos, register_at(first, slot - 1)?)
            },
        )?;
        Ok(true)
    })?;
    if let Some(column) = cycle {
        context.with_diagnostics(|_, diagnostic| {
            diagnostic.record_error_byte_offset(None);
            Ok(())
        })?;
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"generated column loop on \"", &column.name, b"\""],
        ));
    }
    Ok(())
}

fn sequence_table(context: &mut Context<'_, '_, '_>, db: DbId) -> DbResult<PlanningTable> {
    let malformed = || DbError::new(CORRUPT_SEQUENCE, "database disk image is malformed");
    let id = context
        .catalog_schema(db)?
        .schema
        .sequence_table
        .ok_or_else(malformed)?;
    let table = context.catalog_table_owned(db, id)?;
    if !table.has_rowid() || table.is_view || table.is_virtual || table.columns.len() != 2 {
        return Err(malformed());
    }
    Ok(table)
}

fn auto_inc_begin(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    table: &PlanningTable,
) -> DbResult<Option<Register>> {
    if !table.flags.contains(TableFlags::AUTOINCREMENT)
        || context.connection().db_flags.contains(DbFlags::VACUUM)
    {
        return Ok(None);
    }
    sequence_table(context, target.db)?;
    context
        .track_root_autoincrement(target.db, target.id)
        .map(Some)
}

fn auto_inc_step(
    context: &mut Context<'_, '_, '_>,
    counter: Option<Register>,
    rowid: Register,
) -> DbResult<()> {
    if let Some(counter) = counter {
        op(context, Opcode::MemMax, [Reg(counter), Reg(rowid), ZERO])?;
    }
    Ok(())
}

fn auto_entries(context: &mut Context<'_, '_, '_>) -> DbResult<Vec<AutoincInfo>> {
    context.with_parse(|parse| {
        let mut entries = Vec::new();
        entries.try_reserve_exact(parse.autoincrement.len())?;
        entries.extend(parse.autoincrement.iter().rev().map(|entry| AutoincInfo {
            db: entry.db,
            table: entry.table,
            counter: entry.counter,
        }));
        if !entries.is_empty() {
            parse.cursors = parse.cursors.max(1);
        }
        Ok(entries)
    })
}

pub(crate) fn sqlite3_autoincrement_begin(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    for AutoincInfo { db, table, counter } in auto_entries(context)? {
        let name = copy_bytes(&context.catalog_table(db, table)?.name)?;
        let sequence = sequence_table(context, db)?;
        let cursor = CursorId(0);
        let name_reg = Register(counter.0 - 1);
        let rowid = register_at(counter, 1)?;
        let original = register_at(counter, 2)?;
        sqlite3_open_table(context, db, &sequence, cursor, Opcode::OpenRead)?;
        emit(
            context,
            Opcode::String8,
            [ZERO, Reg(name_reg), ZERO],
            P4::Bytes(name.into()),
            0,
        )?;
        let missing = label(context)?;
        let advance = label(context)?;
        let done = label(context)?;
        op(context, Opcode::Null, [ZERO, Reg(counter), Reg(original)])?;
        op(
            context,
            Opcode::Rewind,
            [Cursor(cursor), Operand::Label(missing), ZERO],
        )?;
        let scan = pc(context)?;
        op(
            context,
            Opcode::Column,
            [Cursor(cursor), ZERO, Reg(counter)],
        )?;
        emit(
            context,
            Opcode::Ne,
            [Reg(name_reg), Operand::Label(advance), Reg(counter)],
            P4::None,
            u16::from(SQLITE_JUMPIFNULL),
        )?;
        op(context, Opcode::Rowid, [Cursor(cursor), Reg(rowid), ZERO])?;
        op(
            context,
            Opcode::Column,
            [Cursor(cursor), Int(1), Reg(counter)],
        )?;
        op(context, Opcode::AddImm, [Reg(counter), ZERO, ZERO])?;
        op(context, Opcode::Copy, [Reg(counter), Reg(original), ZERO])?;
        goto(context, Operand::Label(done))?;
        context.resolve_label(advance)?;
        op(context, Opcode::Next, [Cursor(cursor), Address(scan), ZERO])?;
        context.resolve_label(missing)?;
        op(context, Opcode::Integer, [ZERO, Reg(counter), ZERO])?;
        context.resolve_label(done)?;
        op(context, Opcode::Close, [Cursor(cursor), ZERO, ZERO])?;
    }
    Ok(())
}

fn auto_increment_end(context: &mut Context<'_, '_, '_>, entry: AutoincInfo) -> DbResult<()> {
    let AutoincInfo { db, counter, .. } = entry;
    let sequence = sequence_table(context, db)?;
    let cursor = CursorId(0);
    let rowid = register_at(counter, 1)?;
    let original = register_at(counter, 2)?;
    let record = temp(context, 1)?;
    let done = label(context)?;
    let pack = label(context)?;
    op(
        context,
        Opcode::Le,
        [Reg(original), Operand::Label(done), Reg(counter)],
    )?;
    sqlite3_open_table(context, db, &sequence, cursor, Opcode::OpenWrite)?;
    op(
        context,
        Opcode::NotNull,
        [Reg(rowid), Operand::Label(pack), ZERO],
    )?;
    op(
        context,
        Opcode::NewRowid,
        [Cursor(cursor), Reg(rowid), ZERO],
    )?;
    context.resolve_label(pack)?;
    op(
        context,
        Opcode::MakeRecord,
        [Reg(Register(counter.0 - 1)), Int(2), Reg(record)],
    )?;
    emit(
        context,
        Opcode::Insert,
        [Cursor(cursor), Reg(record), Reg(rowid)],
        P4::None,
        u16::from(OPFLAG_APPEND),
    )?;
    op(context, Opcode::Close, [Cursor(cursor), ZERO, ZERO])?;
    context.resolve_label(done)?;
    release(context, record, 1)
}

pub(crate) fn sqlite3_autoincrement_end(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    for entry in auto_entries(context)? {
        auto_increment_end(context, entry)?;
    }
    Ok(())
}

fn expr_list_is_no_affinity(context: &Context<'_, '_, '_>, list: &ExprList) -> DbResult<bool> {
    // Before name resolution, IS TRUE/FALSE may refer to an outer column.
    if !expr_list_is_constant(Some(context), list, true)? {
        return Ok(false);
    }
    for item in &list.0 {
        if expr_affinity(&item.expr, |_| {
            Err(internal("column in constant VALUES row"))
        })? != Affinity::None
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn expr_list_has_collate(list: &ExprList) -> bool {
    list.0
        .iter()
        .any(|item| item.expr.flags.contains(ExprFlags::COLLATE))
}

fn values_coroutine(select: &Select) -> Option<(&SrcItem, &Subquery)> {
    let [source] = select.source.0.as_slice() else {
        return None;
    };
    match &source.binding {
        SourceBinding::Subquery(subquery) if source.via_coroutine => Some((source, subquery)),
        _ => None,
    }
}

pub(crate) fn sqlite3_multi_values_end(
    context: &mut Context<'_, '_, '_>,
    select: &Select,
) -> DbResult<()> {
    if let Some((_, subquery)) = values_coroutine(select) {
        let entry = subquery
            .materialize_entry
            .ok_or_else(|| internal("missing VALUES entry"))?;
        let yield_reg = subquery
            .return_register
            .ok_or_else(|| internal("missing VALUES yield register"))?;
        context.with_vdbe(|vdbe| {
            vdbe.end_coroutine(yield_reg)?;
            let code = vdbe.code();
            let next = code.next_pc();
            code.instruction_mut(Pc(entry.0 - 1))?.p2 = Address(next);
            Ok(())
        })?;
    }
    Ok(())
}

pub(crate) fn sqlite3_multi_values<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    mut left: Select,
    row: ExprList,
) -> DbResult<Select> {
    let plain = left.source.0.is_empty();
    let has_with = context.with_parse(|parse| Ok(parse.has_with))?;
    let can_stream = !has_with
        && context.connection().schema_load.busy == SchemaLoadState::Idle
        && context.tail().mode == core::sqliteint::ParseMode::Normal
        && expr_list_is_constant(Some(context), &row, true)?
        && !expr_list_has_collate(&row)
        && (!plain
            || (!expr_list_has_collate(&left.result)
                && expr_list_is_no_affinity(context, &left.result)?));
    if !can_stream {
        sqlite3_multi_values_end(context, &left)?;
        let mut flags = SelectFlags::VALUES;
        if plain && (left.prior.is_none() || left.flags.contains(SelectFlags::MULTI_VALUE)) {
            flags.insert(SelectFlags::MULTI_VALUE);
        }
        left.flags.remove(SelectFlags::MULTI_VALUE);
        let mut select = context.with_parse(|parse| {
            select_new(
                parse,
                SelectSpec {
                    result: Some(row),
                    sources: SrcList::default(),
                    flags,
                    predicate: None,
                    group_by: ExprList::default(),
                    having: None,
                    order_by: ExprList::default(),
                    limit: None,
                },
            )
        })?;
        select.prior = Some(Box::new(left));
        select.compound_op = Some(CompoundOp::UnionAll);
        return Ok(select);
    }

    if plain {
        if !context
            .connection()
            .db_flags
            .contains(DbFlags::SCHEMA_KNOWN_OK)
        {
            context.read_schema()?;
        }
        let prior = left.prior.take();
        let compound_op = left.compound_op.take();
        let yield_reg = context.alloc_registers(ONE)?;
        let first = context.alloc_registers(width(2 + left.result.0.len())?)?;
        let first = register_at(first, 2)?;
        let init = pc(context)?;
        let entry = Pc(init.0 + 1);
        op(
            context,
            Opcode::InitCoroutine,
            [Reg(yield_reg), ZERO, Address(entry)],
        )?;
        let mut dest = select_dest_init(SelectDestKind::Coroutine, Reg(yield_reg).as_i32()?);
        dest.first_register = Some(first);
        dest.registers = width(left.result.0.len())?.get();
        left.flags.insert(SelectFlags::MULTI_VALUE);
        sqlite3_select(context, lowerer, &mut left, &mut dest)?;
        let first = dest
            .first_register
            .ok_or_else(|| internal("missing VALUES output registers"))?;
        let mut source = Vec::new();
        source.try_reserve_exact(1)?;
        source.push(SrcItem {
            via_coroutine: true,
            arguments: SourceArguments::ValuesRowCount(1),
            binding: SourceBinding::Subquery(Subquery {
                select: Box::new(left),
                materialize_entry: Some(entry),
                return_register: Some(yield_reg),
                result_register: Some(first),
            }),
            ..SrcItem::default()
        });
        // The wrapper projects the output of the prepared VALUES producer.
        left = context.with_parse(|parse| {
            select_new(
                parse,
                SelectSpec {
                    result: None,
                    sources: SrcList(source),
                    flags: SelectFlags::VALUES,
                    predicate: None,
                    group_by: ExprList::default(),
                    having: None,
                    order_by: ExprList::default(),
                    limit: None,
                },
            )
        })?;
        left.prior = prior;
        left.compound_op = compound_op;
    }
    let [source] = left.source.0.as_mut_slice() else {
        return Err(internal("invalid VALUES coroutine source"));
    };
    let SourceBinding::Subquery(subquery) = &source.binding else {
        return Err(internal("invalid VALUES coroutine binding"));
    };
    if subquery.select.result.0.len() != row.0.len() {
        return Err(sqlite3_select_wrong_num_terms_error(&subquery.select));
    }
    let first = subquery
        .result_register
        .ok_or_else(|| internal("missing VALUES results"))?;
    let yield_reg = subquery
        .return_register
        .ok_or_else(|| internal("missing VALUES yield register"))?;
    let SourceArguments::ValuesRowCount(count) = &mut source.arguments else {
        return Err(internal("missing VALUES row count"));
    };
    *count = count
        .checked_add(1)
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many VALUES rows"))?;
    let mut emitter = ExprEmitter::new(context, &mut lowerer.0);
    for (position, item) in row.0.iter().enumerate() {
        emitter.expr_code(Some(&item.expr), register_at(first, position)?)?;
    }
    op(context, Opcode::Yield, [Reg(yield_reg), ZERO, ZERO])?;
    Ok(left)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IndexListTerm {
    Rowid,
    Index { id: IndexId, ordinal: usize },
}

enum IndexIterator<'a> {
    SchemaOrder {
        indexes: Enumerate<slice::Iter<'a, IndexId>>,
        rowid_first: bool,
        rowid_last: bool,
    },
    UpsertOrder(std::vec::IntoIter<IndexListTerm>),
}

fn index_iterator_first<'a>(
    table: &'a PlanningTable,
    clauses: &[Upsert],
    rowid: bool,
    defer_rowid: bool,
) -> DbResult<IndexIterator<'a>> {
    if clauses.first().is_none_or(|clause| clause.target.is_none()) {
        return Ok(IndexIterator::SchemaOrder {
            indexes: table.indexes.iter().enumerate(),
            rowid_first: rowid && !defer_rowid,
            rowid_last: rowid && defer_rowid,
        });
    }
    let mut terms = Vec::new();
    terms.try_reserve_exact(table.indexes.len() + usize::from(rowid))?;
    let mut rowid_pending = rowid;
    for (position, clause) in clauses
        .iter()
        .enumerate()
        .take_while(|(_, clause)| clause.target.is_some())
    {
        let term = match clause.index {
            Some(id) => IndexListTerm::Index {
                id,
                ordinal: table
                    .indexes
                    .iter()
                    .position(|&index| index == id)
                    .ok_or_else(|| internal("UPSERT target is not an index of the table"))?,
            },
            None if rowid_pending => IndexListTerm::Rowid,
            None => continue,
        };
        if !terms.contains(&term) {
            terms.push(term);
            if term == IndexListTerm::Rowid {
                rowid_pending = false;
            } else if rowid_pending && !defer_rowid && upsert_next_is_ipk(&clauses[position + 1..])
            {
                terms.push(IndexListTerm::Rowid);
                rowid_pending = false;
            }
        }
    }
    if rowid_pending && !defer_rowid {
        terms.push(IndexListTerm::Rowid);
        rowid_pending = false;
    }
    for (ordinal, &id) in table.indexes.iter().enumerate() {
        let term = IndexListTerm::Index { id, ordinal };
        if !terms.contains(&term) {
            terms.push(term);
        }
    }
    if rowid_pending {
        terms.push(IndexListTerm::Rowid);
    }
    Ok(IndexIterator::UpsertOrder(terms.into_iter()))
}

fn index_iterator_next(iter: &mut IndexIterator<'_>) -> Option<IndexListTerm> {
    match iter {
        IndexIterator::UpsertOrder(terms) => terms.next(),
        IndexIterator::SchemaOrder {
            indexes,
            rowid_first,
            rowid_last,
        } => {
            if std::mem::take(rowid_first) {
                Some(IndexListTerm::Rowid)
            } else if let Some((ordinal, &id)) = indexes.next() {
                Some(IndexListTerm::Index { id, ordinal })
            } else if std::mem::take(rowid_last) {
                Some(IndexListTerm::Rowid)
            } else {
                None
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct RowWrite<'a> {
    pub(crate) target: TriggerTable,
    pub(crate) table: &'a PlanningTable,
    pub(crate) cursors: WriteCursors,
    pub(crate) new: Register,
    pub(crate) indexes: &'a [Option<Register>],
    pub(crate) record: Option<Register>,
}

pub(crate) struct ConstraintCheck<'a> {
    pub(crate) row: RowWrite<'a>,
    pub(crate) old: Option<Register>,
    pub(crate) changes: Option<&'a [Option<usize>]>,
    pub(crate) changes_key: bool,
    pub(crate) conflict: ConflictAction,
    pub(crate) ignore: Label,
    pub(crate) upsert: &'a [Upsert],
    pub(crate) source: Option<&'a SrcList>,
    pub(crate) inherited: Option<&'a ReturningScope>,
}

impl RowWrite<'_> {
    fn column(self, column: u16) -> DbResult<Register> {
        register_at(
            self.new,
            storage_offset(&self.table.columns, self.table.non_virtual_columns, column)?,
        )
    }

    fn column_in(self, row: Register, column: u16) -> DbResult<Register> {
        Self { new: row, ..self }.column(column)
    }

    fn index_record(self, ordinal: usize) -> DbResult<Option<Register>> {
        self.indexes
            .get(ordinal)
            .copied()
            .ok_or_else(|| internal("missing index register slot"))
    }

    fn first(self) -> DbResult<Register> {
        register_at(self.new, 1)
    }
}

fn constraint_action(override_action: ConflictAction, declared: ConflictAction) -> ConflictAction {
    match (override_action, declared) {
        (ConflictAction::Default, ConflictAction::None | ConflictAction::Default) => {
            ConflictAction::Abort
        }
        (ConflictAction::Default, action) | (action, _) => action,
    }
}

fn column_default_expr(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    target: TriggerTable,
    column: &Column,
) -> DbResult<Option<Expr>> {
    let expression = {
        let table = context.catalog_table(target.db, target.id)?;
        column_expression(table, column)?
            .map(|expr| services.duplicate_expr(expr))
            .transpose()?
    };
    if let Some(expr) = &expression {
        authorize_default_functions(context, expr)?;
    }
    Ok(expression)
}

fn column_default(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    target: TriggerTable,
    column: &Column,
    dest: Register,
) -> DbResult<()> {
    if let Some(expr) = column_default_expr(context, services, target, column)? {
        ExprEmitter::new(context, services).expr_code_factorable(&expr, dest)
    } else {
        op(context, Opcode::Null, [ZERO, Reg(dest), ZERO]).map(|_| ())
    }
}

fn not_null_checks<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    checks: &ConstraintCheck<'_>,
) -> DbResult<()> {
    let row = checks.row;
    let mut replaced = false;
    let mut generated = false;
    for second in [false, true] {
        for (pos, column) in row.table.columns.iter().enumerate() {
            if column.not_null == ConflictAction::None
                || row.table.integer_primary_key_column == Some(pos as u16)
            {
                continue;
            }
            let is_generated = column.flags.intersects(ColumnFlags::GENERATED);
            if is_generated && !second {
                generated = true;
                continue;
            }
            if !is_generated && checks.changes.is_some_and(|map| map[pos].is_none()) {
                continue;
            }
            let mut action = constraint_action(checks.conflict, column.not_null);
            if action == ConflictAction::Replace && (second || column.default_index.is_none()) {
                action = ConflictAction::Abort;
            } else if second && !is_generated {
                continue;
            }
            let reg = row.column(pos as u16)?;
            match action {
                ConflictAction::Ignore => {
                    op(
                        context,
                        Opcode::IsNull,
                        [Reg(reg), Operand::Label(checks.ignore), ZERO],
                    )?;
                }
                ConflictAction::Replace => {
                    let ok = label(context)?;
                    op(
                        context,
                        Opcode::NotNull,
                        [Reg(reg), Operand::Label(ok), ZERO],
                    )?;
                    let default = column_default_expr(context, &mut lowerer.0, row.target, column)?
                        .ok_or_else(|| internal("missing NOT NULL replacement default"))?;
                    // This register is overwritten by the input for every row.
                    ExprEmitter::new(context, &mut lowerer.0).expr_code_copy(&default, reg)?;
                    context.resolve_label(ok)?;
                    replaced = true;
                }
                ConflictAction::Abort | ConflictAction::Fail | ConflictAction::Rollback => {
                    if action == ConflictAction::Abort {
                        may_abort(context)?;
                    }
                    let detail =
                        error_parts(CONSTRAINT_NOTNULL, &[&row.table.name, b".", &column.name]);
                    emit(
                        context,
                        Opcode::HaltIfNull,
                        [Int(CONSTRAINT_NOTNULL.0), Int(action as i32), Reg(reg)],
                        P4::Bytes(Arc::from(detail.message_bytes())),
                        1,
                    )?;
                }
                _ => return Err(internal("invalid NOT NULL conflict action")),
            }
        }
        if !second {
            if !generated && !replaced {
                break;
            }
            if replaced && row.table.flags.intersects(TableFlags::HAS_GENERATED) {
                sqlite3_compute_generated_columns(
                    context,
                    lowerer,
                    row.target,
                    row.table,
                    row.first()?,
                )?;
            }
        }
    }
    Ok(())
}

fn check_constraints<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    checks: &ConstraintCheck<'_>,
) -> DbResult<bool> {
    if context
        .connection()
        .flags
        .contains(ConnectionFlags::IGNORE_CHECKS)
    {
        return Ok(false);
    }
    let row = checks.row;
    let expressions = {
        let table = context.catalog_table(row.target.db, row.target.id)?;
        lowerer
            .0
            .with_ast_copy(|copy| copy.expr_list_dup(&table.checks_or_view_column_names, false))?
    };
    let mut affinity = false;
    let action = match checks.conflict {
        ConflictAction::Replace | ConflictAction::Default => ConflictAction::Abort,
        action => action,
    };
    for item in expressions.0 {
        if checks.changes.is_some_and(|map| {
            !sqlite3_expr_references_updated_column(&item.expr, map, checks.changes_key)
        }) {
            continue;
        }
        if !affinity {
            sqlite3_table_affinity(context, row.target, row.table, Some(row.first()?))?;
            affinity = true;
        }
        let done = label(context)?;
        ExprEmitter::new(context, &mut lowerer.0)
            .with_self_table(SelfTable::Registers(row.first()?), |emitter| {
                emitter.expr_if_true(&item.expr, Operand::Label(done), true)
            })?;
        if action == ConflictAction::Ignore {
            goto(context, Operand::Label(checks.ignore))?;
        } else {
            halt_constraint(context, CONSTRAINT_CHECK, action, item.name.as_deref(), 3)?;
        }
        context.resolve_label(done)?;
    }
    Ok(affinity)
}

fn uniqueness_error(
    context: &mut Context<'_, '_, '_>,
    table: &PlanningTable,
    index: Option<&Index>,
    action: ConflictAction,
) -> DbResult<()> {
    match index {
        Some(index) => unique_constraint(context, action, index, &table.name, &table.columns),
        None => rowid_constraint(
            context,
            action,
            &table.name,
            &table.columns,
            table.integer_primary_key_column,
        ),
    }
}

fn prepare_index_record(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    row: RowWrite<'_>,
    index: &Index,
    record: Register,
    skip: Label,
) -> DbResult<Register> {
    if let Some(predicate) = &index.predicate {
        op(context, Opcode::Null, [ZERO, Reg(record), ZERO])?;
        ExprEmitter::new(context, services)
            .with_self_table(SelfTable::Registers(row.first()?), |emitter| {
                emitter.expr_if_false_dup(predicate, Operand::Label(skip), true)
            })?;
    }
    let first = register_at(record, 1)?;
    for (pos, column) in index.columns.iter().enumerate() {
        let dest = register_at(first, pos)?;
        match *column {
            IndexedColumn::Expression => {
                let expr = &index
                    .expressions
                    .0
                    .get(pos)
                    .ok_or_else(|| internal("missing expression index field"))?
                    .expr;
                ExprEmitter::new(context, services)
                    .with_self_table(SelfTable::Registers(row.first()?), |emitter| {
                        emitter.expr_code_copy(expr, dest)
                    })?;
            }
            IndexedColumn::Rowid => {
                op(context, Opcode::IntCopy, [Reg(row.new), Reg(dest), ZERO])?;
            }
            IndexedColumn::Column(column)
                if row.table.integer_primary_key_column == Some(column) =>
            {
                op(context, Opcode::IntCopy, [Reg(row.new), Reg(dest), ZERO])?;
            }
            IndexedColumn::Column(column) => {
                op(
                    context,
                    Opcode::SCopy,
                    [Reg(row.column(column)?), Reg(dest), ZERO],
                )?;
            }
        }
    }
    op(
        context,
        Opcode::MakeRecord,
        [Reg(first), int(index.columns.len())?, Reg(record)],
    )?;
    Ok(first)
}

fn probe_rowid(
    context: &mut Context<'_, '_, '_>,
    row: RowWrite<'_>,
    old: Option<Register>,
    ok: Label,
) -> DbResult<()> {
    if let Some(old) = old {
        emit(
            context,
            Opcode::Eq,
            [Reg(row.new), Operand::Label(ok), Reg(old)],
            P4::None,
            u16::from(SQLITE_NOTNULL),
        )?;
    }
    op(
        context,
        Opcode::NotExists,
        [Cursor(row.cursors.data), Operand::Label(ok), Reg(row.new)],
    )?;
    Ok(())
}

#[derive(Clone, Copy)]
struct ConflictKey {
    first: Register,
    width: u16,
    temporary: bool,
}

fn probe_index(
    context: &mut Context<'_, '_, '_>,
    checks: &ConstraintCheck<'_>,
    primary: Option<&Index>,
    index: &Index,
    (cursor, first): (CursorId, Register),
    replacing: bool,
    ok: Label,
) -> DbResult<ConflictKey> {
    let row = checks.row;
    let canonical = primary.is_some() && cursor == row.cursors.data;
    emit(
        context,
        Opcode::NoConflict,
        [Cursor(cursor), Operand::Label(ok), Reg(first)],
        P4::Int32(i32::from(index.key_columns)),
        0,
    )?;
    let width = primary.map_or(1, |pk| pk.key_columns);
    if !replacing && checks.old.is_none() {
        return Ok(ConflictKey {
            first,
            width,
            temporary: false,
        });
    }
    let key = if canonical {
        first
    } else {
        temp(context, usize::from(width))?
    };
    if let Some(primary) = primary {
        let keys = primary
            .columns
            .get(..usize::from(width))
            .ok_or_else(|| internal("invalid primary key width"))?;
        if !canonical {
            for (pos, pk_column) in keys.iter().enumerate() {
                let slot = index
                    .columns
                    .iter()
                    .position(|column| column == pk_column)
                    .ok_or_else(|| internal("index does not contain the primary key"))?;
                op(
                    context,
                    Opcode::Column,
                    [Cursor(cursor), int(slot)?, Reg(register_at(key, pos)?)],
                )?;
            }
        }
        if let Some(old) = checks.old {
            let conflict = label(context)?;
            let encoding = context.connection().encoding;
            for (pos, pk_column) in keys.iter().enumerate() {
                let IndexedColumn::Column(column) = *pk_column else {
                    return Err(internal("invalid WITHOUT ROWID primary key"));
                };
                let last = pos + 1 == keys.len();
                let collation = match primary
                    .collations
                    .get(pos)
                    .ok_or_else(|| internal("missing primary key collation"))?
                {
                    KeyCollation::IntrinsicBinary => P4::None,
                    KeyCollation::Named(name) => P4::Collation {
                        name: Arc::from(copy_bytes(name)?),
                        encoding,
                    },
                };
                emit(
                    context,
                    if last { Opcode::Eq } else { Opcode::Ne },
                    [
                        Reg(row.column_in(old, column)?),
                        Operand::Label(if last { ok } else { conflict }),
                        Reg(register_at(key, pos)?),
                    ],
                    collation,
                    u16::from(SQLITE_NOTNULL),
                )?;
            }
            context.resolve_label(conflict)?;
        }
    } else {
        op(context, Opcode::IdxRowid, [Cursor(cursor), Reg(key), ZERO])?;
        if let Some(old) = checks.old {
            emit(
                context,
                Opcode::Eq,
                [Reg(key), Operand::Label(ok), Reg(old)],
                P4::None,
                u16::from(SQLITE_NOTNULL),
            )?;
        }
    }
    Ok(ConflictKey {
        first: key,
        width,
        temporary: !canonical,
    })
}

fn do_update<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    checks: &ConstraintCheck<'_>,
    index: Option<IndexId>,
    cursor: CursorId,
) -> DbResult<()> {
    let target = checks.row.target;
    let source = checks
        .source
        .ok_or_else(|| internal("missing UPSERT target source"))?;
    let body = lowerer.0.with_ast_copy(|copy| {
        prepare_upsert_update(
            context,
            target,
            source,
            checks.upsert,
            index,
            cursor,
            copy,
        )
    })?;
    context.with_upsert_target(target.id, Some(body.registers), |context, scope| {
        sqlite3_update(
            context,
            lowerer,
            UpdateInput {
                source: body.source,
                changes: body.set,
                predicate: body.predicate,
                order: ExprList::default(),
                limit: None,
            },
            ConflictAction::Abort,
            Some(UpsertUpdate {
                clause: body.clause,
                scope,
            }),
            checks.inherited,
        )
    })
}

pub(crate) fn sqlite3_generate_constraint_checks<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    checks: ConstraintCheck<'_>,
) -> DbResult<bool> {
    let row = checks.row;
    if row.indexes.len() != row.table.indexes.len()
        || checks
            .changes
            .is_some_and(|map| map.len() != row.table.columns.len())
    {
        return Err(internal("inconsistent INSERT constraint layout"));
    }
    not_null_checks(context, lowerer, &checks)?;
    let mut affinity = check_constraints(context, lowerer, &checks)?;
    let primary = primary_index(context, row.target.db, row.table)?
        .map(|(_, index)| context.catalog_index_owned(row.target.db, index))
        .transpose()?;
    let rowid = row.table.has_rowid() && checks.changes_key;
    let action_for = |index: Option<IndexId>, declared| {
        upsert_of_index(checks.upsert, index).map_or_else(
            || constraint_action(checks.conflict, declared),
            |clause| {
                if clause.set.is_some() {
                    ConflictAction::Update
                } else {
                    ConflictAction::Ignore
                }
            },
        )
    };
    let rowid_action = action_for(
        None,
        context
            .catalog_table(row.target.db, row.target.id)?
            .key_conflict,
    );
    let defer_rowid = rowid_action == ConflictAction::Replace
        && checks.conflict != ConflictAction::Replace
        && !row.table.indexes.is_empty();
    let mut terms = index_iterator_first(row.table, checks.upsert, rowid, defer_rowid)?;
    let (delete_triggers, _) = if context
        .connection()
        .flags
        .contains(ConnectionFlags::RECURSIVE_TRIGGERS)
    {
        triggers_exist(
            context,
            row.target,
            TriggerOp::Delete,
            None,
            checks.inherited,
        )?
    } else {
        (Vec::new(), TriggerTiming::default())
    };
    let replace_can_reenter = !delete_triggers.is_empty()
        || fk_required(context, row.target, None, false)? != FkRequirement::None;
    let recheck = if replace_can_reenter {
        // Avoid a counter when every conflict resolves without deleting a row.
        let mut can_replace = rowid && rowid_action == ConflictAction::Replace;
        if !can_replace {
            for &id in &row.table.indexes {
                let index = context.catalog_index(row.target.db, id)?;
                if index.is_unique()
                    && action_for(Some(id), index.on_error) == ConflictAction::Replace
                {
                    can_replace = true;
                    break;
                }
            }
        }
        if can_replace {
            let counter = context.alloc_registers(ONE)?;
            op(context, Opcode::Integer, [ZERO, Reg(counter), ZERO])?;
            Some(counter)
        } else {
            None
        }
    } else {
        None
    };
    let mut index_rechecks = Vec::new();
    if recheck.is_some() {
        index_rechecks.try_reserve_exact(row.table.indexes.len())?;
    }
    let mut seen_replace = false;
    while let Some(term) = index_iterator_next(&mut terms) {
        let ok = label(context)?;
        let (id, index, action, cursor, key) = match term {
            IndexListTerm::Rowid => {
                if rowid_action == ConflictAction::Update && !affinity {
                    sqlite3_table_affinity(context, row.target, row.table, Some(row.first()?))?;
                    affinity = true;
                }
                probe_rowid(context, row, checks.old, ok)?;
                (
                    None,
                    None,
                    rowid_action,
                    row.cursors.data,
                    ConflictKey {
                        first: row.new,
                        width: 1,
                        temporary: false,
                    },
                )
            }
            IndexListTerm::Index { id, ordinal } => {
                let Some(record) = row.index_record(ordinal)? else {
                    context.resolve_label(ok)?;
                    continue;
                };
                let index = context.catalog_index_owned(row.target.db, id)?;
                let cursor = cursor_at(row.cursors.first_index, ordinal)?;
                if !affinity {
                    sqlite3_table_affinity(context, row.target, row.table, Some(row.first()?))?;
                    affinity = true;
                }
                if seen_replace && (index.predicate.is_some() || index.has_expression) {
                    multi_write(context)?;
                }
                let first = prepare_index_record(context, &mut lowerer.0, row, &index, record, ok)?;
                if !index.is_unique()
                    || (primary.is_some()
                        && cursor == row.cursors.data
                        && checks.old.is_some()
                        && !checks.changes_key)
                {
                    context.resolve_label(ok)?;
                    continue;
                }
                let action = action_for(Some(id), index.on_error);
                let key = probe_index(
                    context,
                    &checks,
                    primary.as_ref(),
                    &index,
                    (cursor, first),
                    action == ConflictAction::Replace,
                    ok,
                )?;
                if recheck.is_some() {
                    index_rechecks.push((id, cursor, record));
                }
                (Some(id), Some(index), action, cursor, key)
            }
        };
        match action {
            ConflictAction::Rollback | ConflictAction::Abort | ConflictAction::Fail => {
                uniqueness_error(context, row.table, index.as_ref(), action)?;
            }
            ConflictAction::Ignore => goto(context, Operand::Label(checks.ignore))?,
            ConflictAction::Update => {
                do_update(context, lowerer, &checks, id, cursor)?;
                goto(context, Operand::Label(checks.ignore))?;
            }
            ConflictAction::Replace => {
                if index.is_some() || recheck.is_some() {
                    if recheck.is_some() {
                        multi_write(context)?;
                    }
                    let locked =
                        !delete_triggers.is_empty() && checks.old.is_some() && index.is_some();
                    if locked {
                        op(
                            context,
                            Opcode::CursorLock,
                            [Cursor(row.cursors.data), ZERO, ZERO],
                        )?;
                    }
                    generate_row_delete(
                        context,
                        lowerer,
                        RowDelete {
                            target: row.target,
                            data: row.cursors.data,
                            first_index: row.cursors.first_index,
                            key: key.first,
                            key_width: key.width,
                            count: false,
                            conflict: ConflictAction::Replace,
                            mode: if cursor == row.cursors.data {
                                OnePass::Single
                            } else {
                                OnePass::Off
                            },
                            positioned_index: id.map(|_| cursor),
                            triggers: &delete_triggers,
                            inherited: checks.inherited,
                        },
                    )?;
                    if locked {
                        op(
                            context,
                            Opcode::CursorUnlock,
                            [Cursor(row.cursors.data), ZERO, ZERO],
                        )?;
                    }
                    if let Some(counter) = recheck {
                        op(context, Opcode::AddImm, [Reg(counter), Int(1), ZERO])?;
                    }
                } else {
                    emit(
                        context,
                        Opcode::Delete,
                        [
                            Cursor(row.cursors.data),
                            Int(i32::from(OPFLAG_ISNOOP)),
                            ZERO,
                        ],
                        P4::Table(row.target.id),
                        0,
                    )?;
                    if !row.table.indexes.is_empty() {
                        multi_write(context)?;
                        generate_row_index_delete(
                            context,
                            &mut lowerer.0,
                            row.target,
                            row.cursors.data,
                            row.cursors.first_index,
                            None,
                            None,
                        )?;
                    }
                }
                seen_replace = true;
            }
            _ => return Err(internal("invalid uniqueness conflict action")),
        }
        context.resolve_label(ok)?;
        if key.temporary {
            release(context, key.first, usize::from(key.width))?;
        }
    }
    if let Some(counter) = recheck.filter(|_| seen_replace) {
        let done = label(context)?;
        op(
            context,
            Opcode::IfNot,
            [Reg(counter), Operand::Label(done), ZERO],
        )?;
        if row.table.has_rowid() {
            let ok = label(context)?;
            probe_rowid(context, row, checks.old, ok)?;
            uniqueness_error(context, row.table, None, ConflictAction::Abort)?;
            context.resolve_label(ok)?;
        }
        for (id, cursor, record) in index_rechecks {
            let index = context.catalog_index_owned(row.target.db, id)?;
            let ok = label(context)?;
            if index.predicate.is_some() {
                op(
                    context,
                    Opcode::IsNull,
                    [Reg(record), Operand::Label(ok), ZERO],
                )?;
            }
            let key = probe_index(
                context,
                &checks,
                primary.as_ref(),
                &index,
                (cursor, register_at(record, 1)?),
                false,
                ok,
            )?;
            uniqueness_error(context, row.table, Some(&index), ConflictAction::Abort)?;
            context.resolve_label(ok)?;
            if key.temporary {
                release(context, key.first, usize::from(key.width))?;
            }
        }
        context.resolve_label(done)?;
    }
    if row.table.has_rowid() {
        let record = row
            .record
            .ok_or_else(|| internal("missing table record register"))?;
        op(
            context,
            Opcode::MakeRecord,
            [
                Reg(row.first()?),
                Int(i32::from(row.table.non_virtual_columns)),
                Reg(record),
            ],
        )?;
        if !affinity {
            sqlite3_table_affinity(context, row.target, row.table, None)?;
        }
    }
    Ok(seen_replace)
}

fn code_without_rowid_preupdate(
    context: &mut Context<'_, '_, '_>,
    table: TriggerTable,
    cursor: CursorId,
    record: Register,
) -> DbResult<()> {
    let zero_rowid = temp(context, 1)?;
    op(context, Opcode::Integer, [ZERO, Reg(zero_rowid), ZERO])?;
    emit(
        context,
        Opcode::Insert,
        [Cursor(cursor), Reg(record), Reg(zero_rowid)],
        P4::Table(table.id),
        u16::from(OPFLAG_ISNOOP),
    )?;
    release(context, zero_rowid, 1)
}

pub(crate) fn sqlite3_complete_insertion(
    context: &mut Context<'_, '_, '_>,
    row: RowWrite<'_>,
    update_flags: u8,
    append_bias: bool,
    use_seek_result: bool,
) -> DbResult<()> {
    if ![0, OPFLAG_ISUPDATE, OPFLAG_ISUPDATE | OPFLAG_SAVEPOSITION].contains(&update_flags) {
        return Err(internal("invalid row insertion flags"));
    }
    let seek = if use_seek_result {
        OPFLAG_USESEEKRESULT
    } else {
        0
    };
    for (ordinal, &id) in row.table.indexes.iter().enumerate() {
        let Some(record) = row.index_record(ordinal)? else {
            continue;
        };
        let index = context.catalog_index_owned(row.target.db, id)?;
        let cursor = cursor_at(row.cursors.first_index, ordinal)?;
        let skip = if index.predicate.is_some() || (update_flags != 0 && index.has_expression) {
            let skip = label(context)?;
            op(
                context,
                Opcode::IsNull,
                [Reg(record), Operand::Label(skip), ZERO],
            )?;
            Some(skip)
        } else {
            None
        };
        let mut flags = seek;
        if !row.table.has_rowid() && index.is_primary_key() {
            flags |= OPFLAG_NCHANGE | (update_flags & OPFLAG_SAVEPOSITION);
            if update_flags == 0 {
                code_without_rowid_preupdate(context, row.target, cursor, record)?;
            }
        }
        let fields = if index.unique_not_null {
            i32::from(index.key_columns)
        } else {
            int(index.columns.len())?.as_i32()?
        };
        emit(
            context,
            Opcode::IdxInsert,
            [Cursor(cursor), Reg(record), Reg(register_at(record, 1)?)],
            P4::Int32(fields),
            u16::from(flags),
        )?;
        if let Some(skip) = skip {
            context.resolve_label(skip)?;
        }
    }
    if row.table.has_rowid() {
        let (flags, table) = if context.is_nested() {
            (0, P4::None)
        } else {
            (
                OPFLAG_NCHANGE
                    | if update_flags != 0 {
                        update_flags
                    } else {
                        OPFLAG_LASTROWID
                    },
                P4::Table(row.target.id),
            )
        };
        emit(
            context,
            Opcode::Insert,
            [
                Cursor(row.cursors.data),
                Reg(row
                    .record
                    .ok_or_else(|| internal("missing table record register"))?),
                Reg(row.new),
            ],
            table,
            u16::from(flags | seek | if append_bias { OPFLAG_APPEND } else { 0 }),
        )?;
    }
    Ok(())
}

fn collation_name(collation: &KeyCollation) -> &[u8] {
    match collation {
        KeyCollation::IntrinsicBinary => b"BINARY",
        KeyCollation::Named(name) => name,
    }
}

fn xfer_compatible_index(source: &Index, dest: &Index) -> DbResult<bool> {
    if source.key_columns != dest.key_columns
        || source.columns.len() != dest.columns.len()
        || source.on_error != dest.on_error
    {
        return Ok(false);
    }
    for i in 0..usize::from(source.key_columns) {
        let ts = source
            .columns
            .get(i)
            .ok_or_else(|| internal("invalid transfer key width"))?;
        let td = dest
            .columns
            .get(i)
            .ok_or_else(|| internal("invalid transfer key width"))?;
        let cs = source
            .collations
            .get(i)
            .ok_or_else(|| internal("missing transfer collation"))?;
        let cd = dest
            .collations
            .get(i)
            .ok_or_else(|| internal("missing transfer collation"))?;
        if ts != td
            || source.sort_orders.get(i) != dest.sort_orders.get(i)
            || !collation_name(cs).eq_ignore_ascii_case(collation_name(cd))
        {
            return Ok(false);
        }
        if *ts == IndexedColumn::Expression {
            let es = source
                .expressions
                .0
                .get(i)
                .ok_or_else(|| internal("missing transfer index expression"))?;
            let ed = dest
                .expressions
                .0
                .get(i)
                .ok_or_else(|| internal("missing transfer index expression"))?;
            if expr_compare(None, Some(&es.expr), Some(&ed.expr), None)? != ExprComparison::Equal {
                return Ok(false);
            }
        }
    }
    Ok(expr_compare(
        None,
        source.predicate.as_ref(),
        dest.predicate.as_ref(),
        None,
    )? == ExprComparison::Equal)
}

fn xfer_check_rowid(expr: &Expr) -> bool {
    expr.op == ExprOp::Column && expr.column_or_variable < 0
}

fn xfer_compatible_check(source: &Table, dest: &Table) -> DbResult<bool> {
    if expr_list_compare(
        Some(&source.checks_or_view_column_names),
        Some(&dest.checks_or_view_column_names),
        None,
    )? != ExprListComparison::Equal
    {
        return Ok(false);
    }
    Ok(dest.integer_primary_key_column.is_some()
        || !dest
            .checks_or_view_column_names
            .0
            .iter()
            .any(|item| any_expr(&item.expr, xfer_check_rowid)))
}

fn same_transfer_default(from: Option<&Expr>, to: Option<&Expr>) -> bool {
    use core::sqliteint::ExprLiteral::Token;
    match (from, to) {
        (None, None) => true,
        (Some(from), Some(to)) => matches!((&from.literal, &to.literal),
            (Token(from), Token(to)) if from == to),
        _ => false,
    }
}

fn xfer_compatible_tables(source: &Table, dest: &Table, vacuum: bool) -> DbResult<bool> {
    if !source.is_ordinary()
        || (source.root == dest.root && source.schema == dest.schema)
        || source.has_rowid() != dest.has_rowid()
        || source.columns.len() != dest.columns.len()
        || source.integer_primary_key_column != dest.integer_primary_key_column
    {
        return Ok(false);
    }
    let strict = dest.flags.contains(TableFlags::STRICT);
    if strict && !source.flags.contains(TableFlags::STRICT) {
        return Ok(false);
    }
    for (i, (from, to)) in source.columns.iter().zip(&dest.columns).enumerate() {
        if strict
            && to.standard_type != ColumnType::Any
            && to.standard_type != from.standard_type
            && !matches!(
                (to.standard_type, from.standard_type),
                (ColumnType::Int, ColumnType::Integer) | (ColumnType::Integer, ColumnType::Int)
            )
        {
            return Ok(false);
        }
        let generated = to.flags.intersects(ColumnFlags::GENERATED);
        let same_collation = match (from.collation.as_deref(), to.collation.as_deref()) {
            (None, None) => true,
            (Some(from), Some(to)) => from.eq_ignore_ascii_case(to),
            _ => false,
        };
        if (from.flags.0 & ColumnFlags::GENERATED.0) != (to.flags.0 & ColumnFlags::GENERATED.0)
            || from.affinity != to.affinity
            || !same_collation
            || (to.not_null != ConflictAction::None && from.not_null == ConflictAction::None)
        {
            return Ok(false);
        }
        if generated {
            if expr_compare(
                None,
                column_expression(source, from)?,
                column_expression(dest, to)?,
                None,
            )? != ExprComparison::Equal
            {
                return Ok(false);
            }
        } else if i > 0
            && !same_transfer_default(
                column_expression(source, from)?,
                column_expression(dest, to)?,
            )
        {
            return Ok(false);
        }
    }
    Ok(vacuum
        || dest.checks_or_view_column_names.0.is_empty()
        || xfer_compatible_check(source, dest)?)
}

fn xfer_candidate(select: &Select) -> Option<&SrcItem> {
    let [source] = select.source.0.as_slice() else {
        return None;
    };
    let [result] = select.result.0.as_slice() else {
        return None;
    };
    (!matches!(source.binding, SourceBinding::Subquery(_))
        && !matches!(
            source.arguments,
            SourceArguments::IndexedBy { .. } | SourceArguments::TableFunction(_)
        )
        && result.expr.op == ExprOp::Token(TK_ASTERISK)
        && select.predicate.is_none()
        && select.having.is_none()
        && select.group_by.0.is_empty()
        && select.order_by.0.is_empty()
        && select.limit.is_none()
        && select.prior.is_none()
        && select.with.is_none()
        && !select.flags.contains(SelectFlags::DISTINCT))
    .then_some(source)
}

fn xfer_optimization<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    target: TriggerTable,
    dest: &PlanningTable,
    select: &Select,
    on_error: ConflictAction,
) -> DbResult<bool> {
    if !dest.is_view && !dest.is_virtual && context.tail().with.is_none() {
        let Some(item) = xfer_candidate(select) else {
            return Ok(false);
        };
        return xfer_candidate_rows(context, lowerer, target, dest, item, on_error);
    }
    Ok(false)
}

fn xfer_candidate_rows<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    target: TriggerTable,
    dest: &PlanningTable,
    item: &SrcItem,
    on_error: ConflictAction,
) -> DbResult<bool> {
    let flags = context.connection().db_flags;
    let vacuum = flags.contains(DbFlags::VACUUM);
    let (from_db, from_id) = lowerer.0.lookup_table(context, item)?;
    let source = context.catalog_table_owned(from_db, from_id)?;
    if source.is_virtual || source.is_view {
        return Ok(false);
    }
    let source_def = table_transfer_definition(context, lowerer, from_db, from_id, &source)?;
    if !xfer_compatible_tables(
        &source_def,
        context.catalog_table(target.db, target.id)?,
        vacuum,
    )? {
        return Ok(false);
    }
    let mut pairs = Vec::new();
    pairs.try_reserve_exact(dest.indexes.len())?;
    let mut unique = false;
    for &to in &dest.indexes {
        let to_index = context.catalog_index_owned(target.db, to)?;
        unique |= to_index.is_unique();
        let mut matched = None;
        for &from in &source.indexes {
            let from_index = context.catalog_index(from_db, from)?;
            if xfer_compatible_index(from_index, &to_index)? {
                if from_index.root == to_index.root
                    && from_index.schema == to_index.schema
                    && core::util::fault_sim(411) == ResultCode::OK
                {
                    return Ok(false);
                }
                let binary = from_index
                    .collations
                    .iter()
                    .all(|col| collation_name(col).eq_ignore_ascii_case(b"BINARY"));
                matched = Some((from, to, binary, to_index.is_primary_key()));
                break;
            }
        }
        let Some(pair) = matched else {
            return Ok(false);
        };
        pairs.push(pair);
    }
    if fk_required(context, target, None, false)? != FkRequirement::None
        || context
            .connection()
            .flags
            .contains(ConnectionFlags::COUNT_ROWS)
    {
        return Ok(false);
    }
    if context.has_authorizer() {
        if auth_check(context, SQLITE_SELECT, None, None, None)? != AuthorizerDecision::Allow {
            parse_status(context)?;
            return Ok(false);
        }
        for column in &source.columns {
            if auth_read_col(context, &source.name, &column.name, from_db)?
                != AuthorizerDecision::Allow
            {
                parse_status(context)?;
                return Ok(false);
            }
        }
    }
    context.code_verify_schema(from_db)?;
    let source_cursor = context.alloc_cursors(NonZeroU32::new(2).unwrap())?;
    let dest_cursor = cursor_at(source_cursor, 1)?;
    let counter = auto_inc_begin(context, target, dest)?;
    let record = temp(context, 1)?;
    let rowid = temp(context, 1)?;
    op(context, Opcode::Null, [ZERO, Reg(record), ZERO])?;
    sqlite3_open_table(context, target.db, dest, dest_cursor, Opcode::OpenWrite)?;
    let declared = if dest.integer_primary_key_column.is_some() {
        context.catalog_table(target.db, target.id)?.key_conflict
    } else {
        ConflictAction::Abort
    };
    let on_error = constraint_action(on_error, declared);
    let conditional = !vacuum
        && ((dest.integer_primary_key_column.is_none() && !pairs.is_empty())
            || unique
            || !matches!(on_error, ConflictAction::Abort | ConflictAction::Rollback));
    let fallback = if conditional {
        let begin = label(context)?;
        let fallback = label(context)?;
        op(
            context,
            Opcode::Rewind,
            [Cursor(dest_cursor), Operand::Label(begin), ZERO],
        )?;
        goto(context, Operand::Label(fallback))?;
        context.resolve_label(begin)?;
        Some(fallback)
    } else {
        None
    };
    let empty_source = if source.has_rowid() {
        sqlite3_open_table(context, from_db, &source, source_cursor, Opcode::OpenRead)?;
        let empty = label(context)?;
        op(
            context,
            Opcode::Rewind,
            [Cursor(source_cursor), Operand::Label(empty), ZERO],
        )?;
        let loop_top = pc(context)?;
        if dest.integer_primary_key_column.is_some() {
            op(
                context,
                Opcode::Rowid,
                [Cursor(source_cursor), Reg(rowid), ZERO],
            )?;
            if !vacuum {
                let ok = label(context)?;
                op(
                    context,
                    Opcode::NotExists,
                    [Cursor(dest_cursor), Operand::Label(ok), Reg(rowid)],
                )?;
                uniqueness_error(context, dest, None, on_error)?;
                context.resolve_label(ok)?;
            }
            auto_inc_step(context, counter, rowid)?;
        } else if pairs.is_empty() && !flags.contains(DbFlags::VACUUM_INTO) {
            op(
                context,
                Opcode::NewRowid,
                [Cursor(dest_cursor), Reg(rowid), ZERO],
            )?;
        } else {
            op(
                context,
                Opcode::Rowid,
                [Cursor(source_cursor), Reg(rowid), ZERO],
            )?;
        }
        let (p4, p5) = if vacuum {
            op(context, Opcode::SeekEnd, [Cursor(dest_cursor), ZERO, ZERO])?;
            op(
                context,
                Opcode::RowCell,
                [Cursor(dest_cursor), Cursor(source_cursor), Reg(rowid)],
            )?;
            (
                P4::None,
                OPFLAG_APPEND | OPFLAG_USESEEKRESULT | OPFLAG_PREFORMAT,
            )
        } else {
            op(
                context,
                Opcode::RowData,
                [Cursor(source_cursor), Reg(record), Int(1)],
            )?;
            (
                P4::Table(target.id),
                OPFLAG_NCHANGE | OPFLAG_LASTROWID | OPFLAG_APPEND,
            )
        };
        emit(
            context,
            Opcode::Insert,
            [Cursor(dest_cursor), Reg(record), Reg(rowid)],
            p4,
            u16::from(p5),
        )?;
        op(
            context,
            Opcode::Next,
            [Cursor(source_cursor), Address(loop_top), ZERO],
        )?;
        op(context, Opcode::Close, [Cursor(source_cursor), ZERO, ZERO])?;
        op(context, Opcode::Close, [Cursor(dest_cursor), ZERO, ZERO])?;
        Some(empty)
    } else {
        table_lock(context, from_db, &source, false)?;
        None
    };
    for (from, to, binary, primary) in pairs {
        open_index(context, from_db, from, source_cursor, Opcode::OpenRead, 0)?;
        open_index(
            context,
            target.db,
            to,
            dest_cursor,
            Opcode::OpenWrite,
            OPFLAG_BULKCSR,
        )?;
        let empty = label(context)?;
        op(
            context,
            Opcode::Rewind,
            [Cursor(source_cursor), Operand::Label(empty), ZERO],
        )?;
        let loop_top = pc(context)?;
        let mut flags = OPFLAG_APPEND;
        if vacuum && binary {
            op(context, Opcode::SeekEnd, [Cursor(dest_cursor), ZERO, ZERO])?;
            op(
                context,
                Opcode::RowCell,
                [Cursor(dest_cursor), Cursor(source_cursor), ZERO],
            )?;
            flags |= OPFLAG_USESEEKRESULT | OPFLAG_PREFORMAT;
        } else {
            op(
                context,
                Opcode::RowData,
                [Cursor(source_cursor), Reg(record), Int(1)],
            )?;
            if !vacuum && !dest.has_rowid() && primary {
                flags |= OPFLAG_NCHANGE;
                code_without_rowid_preupdate(context, target, dest_cursor, record)?;
            }
        }
        emit(
            context,
            Opcode::IdxInsert,
            [Cursor(dest_cursor), Reg(record), ZERO],
            P4::None,
            u16::from(flags),
        )?;
        op(
            context,
            Opcode::Next,
            [Cursor(source_cursor), Address(loop_top), ZERO],
        )?;
        context.resolve_label(empty)?;
        op(context, Opcode::Close, [Cursor(source_cursor), ZERO, ZERO])?;
        op(context, Opcode::Close, [Cursor(dest_cursor), ZERO, ZERO])?;
    }
    if let Some(empty_source) = empty_source {
        context.resolve_label(empty_source)?;
    }
    release(context, record, 1)?;
    release(context, rowid, 1)?;
    if let Some(fallback) = fallback {
        if top_level(context) {
            sqlite3_autoincrement_end(context)?;
        }
        op(context, Opcode::Halt, [ZERO; 3])?;
        context.resolve_label(fallback)?;
        op(context, Opcode::Close, [Cursor(dest_cursor), ZERO, ZERO])?;
        return Ok(false);
    }
    Ok(true)
}

fn table_transfer_definition<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    db: DbId,
    id: core::sqliteint::TableId,
    table: &PlanningTable,
) -> DbResult<Table> {
    let descriptor = context.catalog_table(db, id)?;
    let TableKind::Ordinary { defaults, .. } = &descriptor.kind else {
        return Err(internal("raw transfer from non-table"));
    };
    let (defaults, checks) = lowerer.0.with_ast_copy(|copy| {
        Ok((
            copy.expr_list_dup(defaults, false)?,
            copy.expr_list_dup(&descriptor.checks_or_view_column_names, false)?,
        ))
    })?;
    let mut columns = Vec::new();
    columns.try_reserve_exact(table.columns.len())?;
    for column in &table.columns {
        columns.push(Column {
            name: copy_bytes(&column.name)?,
            declared_type: column
                .declared_type
                .as_deref()
                .map(copy_bytes)
                .transpose()?,
            collation: column.collation.as_deref().map(copy_bytes).transpose()?,
            ..*column
        });
    }
    Ok(Table {
        name: copy_bytes(&table.name)?,
        columns,
        indexes: Vec::new(),
        affinities: Vec::new(),
        checks_or_view_column_names: checks,
        root: table.root,
        flags: table.flags,
        integer_primary_key_column: table.integer_primary_key_column,
        non_virtual_columns: table.non_virtual_columns,
        row_estimate: table.row_estimate,
        row_size_estimate: table.row_size_estimate,
        key_conflict: descriptor.key_conflict,
        kind: TableKind::Ordinary {
            add_column_offset: 0,
            foreign_keys: Vec::new(),
            defaults,
        },
        triggers: Vec::new(),
        schema: table.schema,
        column_hashes: [0; 16],
    })
}

struct ColumnMap {
    slots: Vec<Option<usize>>,
    rowid: Option<usize>,
    width: usize,
}

fn insert_target_name(item: &SrcItem) -> DbResult<FormattedString> {
    let mut format = sqlite3_str_accum_init(None, u32::MAX, SQLITE_PRINTF_INTERNAL);
    sqlite3_str_appendf(
        &mut format,
        b"%S",
        &[PrintfArg::Source(item)],
        &mut PrintfContext::default(),
    )?;
    sqlite3_str_accum_finish(format)?.ok_or_else(|| internal("missing INSERT target name"))
}

fn map_columns(
    context: &mut Context<'_, '_, '_>,
    table: &PlanningTable,
    target: &SrcItem,
    columns: Option<&IdList>,
    default_values: bool,
) -> DbResult<ColumnMap> {
    let mut slots = Vec::new();
    slots.try_reserve_exact(table.columns.len())?;
    slots.resize(table.columns.len(), None);
    let mut rowid = None;
    let mut width = 0;
    if let Some(columns) = columns {
        for (pos, id) in columns.0.iter().enumerate() {
            if let Some(column) = table
                .columns
                .iter()
                .position(|column| column.name.eq_ignore_ascii_case(&id.name))
            {
                if table.columns[column]
                    .flags
                    .intersects(ColumnFlags::GENERATED)
                {
                    return Err(error_parts(
                        ResultCode::ERROR,
                        &[
                            b"cannot INSERT into generated column \"",
                            &table.columns[column].name,
                            b"\"",
                        ],
                    ));
                }
                if table.integer_primary_key_column == Some(column as u16) {
                    rowid = Some(pos);
                }
                if slots[column].is_none() {
                    slots[column] = Some(pos);
                }
            } else if table.has_rowid() && is_rowid(&id.name) {
                rowid = Some(pos);
            } else {
                context.with_parse(|parse| {
                    parse.check_schema = true;
                    Ok(())
                })?;
                return Err(error_parts(
                    ResultCode::ERROR,
                    &[
                        b"table ",
                        &insert_target_name(target)?,
                        b" has no column named ",
                        &id.name,
                    ],
                ));
            }
        }
        width = columns.0.len();
    } else if !default_values {
        for (pos, column) in table.columns.iter().enumerate() {
            if !column.flags.intersects(ColumnFlags::NO_INSERT) {
                slots[pos] = Some(width);
                if table.integer_primary_key_column == Some(pos as u16) {
                    rowid = Some(width);
                }
                width += 1;
            }
        }
    }
    Ok(ColumnMap {
        slots,
        rowid,
        width,
    })
}

#[derive(Clone, Copy)]
enum InsertInput<'a> {
    Default,
    Values(&'a ExprList),
    Coroutine {
        first: Register,
        next: Register,
        width: usize,
    },
    Materialized {
        cursor: CursorId,
        width: usize,
    },
}

impl InsertInput<'_> {
    fn width(self) -> usize {
        match self {
            Self::Default => 0,
            Self::Values(list) => list.0.len(),
            Self::Coroutine { width, .. } | Self::Materialized { width, .. } => width,
        }
    }

    fn load(
        self,
        context: &mut Context<'_, '_, '_>,
        services: &mut impl ExprEmitServices,
        position: usize,
        dest: Register,
    ) -> DbResult<()> {
        match self {
            Self::Default => Err(internal("DEFAULT VALUES has no input column")),
            Self::Values(list) => {
                let expr = &list
                    .0
                    .get(position)
                    .ok_or_else(|| internal("VALUES column out of range"))?
                    .expr;
                ExprEmitter::new(context, services).expr_code(Some(expr), dest)
            }
            Self::Coroutine { first, .. } => {
                op(
                    context,
                    Opcode::SCopy,
                    [Reg(register_at(first, position)?), Reg(dest), ZERO],
                )?;
                Ok(())
            }
            Self::Materialized { cursor, .. } => {
                op(
                    context,
                    Opcode::Column,
                    [Cursor(cursor), int(position)?, Reg(dest)],
                )?;
                Ok(())
            }
        }
    }

    fn explicit_null(self, position: usize) -> bool {
        matches!(self, Self::Values(list)
                if list.0.get(position).is_some_and(|item| item.expr.op == ExprOp::Token(TK_NULL)))
    }
}

fn select_input<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    select: &mut Select,
) -> DbResult<Option<InsertInput<'static>>> {
    if select.prior.is_none() {
        if let Some((source, subquery)) = values_coroutine(select) {
            if context.explain_mode() == 2 {
                let mut detail = Vec::new();
                detail.try_reserve_exact(b"SCAN ".len())?;
                detail.extend_from_slice(b"SCAN ");
                append_source_name(&mut detail, source, ExplainSourceName::AliasFirst)?;
                context.with_vdbe(|vdbe| vdbe.explain(false, false, Arc::from(detail)))?;
            }
            return Ok(Some(InsertInput::Coroutine {
                first: subquery
                    .result_register
                    .ok_or_else(|| internal("missing VALUES output registers"))?,
                next: subquery
                    .return_register
                    .ok_or_else(|| internal("missing VALUES return register"))?,
                width: subquery.select.result.0.len(),
            }));
        }
    }
    let next = context.alloc_registers(ONE)?;
    let body = label(context)?;
    let end = label(context)?;
    op(
        context,
        Opcode::InitCoroutine,
        [Reg(next), Operand::Label(end), Operand::Label(body)],
    )?;
    context.resolve_label(body)?;
    let mut dest = select_dest_init(SelectDestKind::Coroutine, Reg(next).as_i32()?);
    let emission = sqlite3_select(context, lowerer, select, &mut dest)?;
    context.with_vdbe(|vdbe| vdbe.end_coroutine(next).map(|_| ()))?;
    context.resolve_label(end)?;
    if matches!(emission, SelectEmission::Ignored) {
        return Ok(None);
    }
    Ok(Some(InsertInput::Coroutine {
        first: dest
            .first_register
            .ok_or_else(|| internal("missing SELECT output registers"))?,
        next,
        width: select.result.0.len(),
    }))
}

fn materialize_input<'a>(
    context: &mut Context<'_, '_, '_>,
    input: InsertInput<'a>,
) -> DbResult<InsertInput<'a>> {
    let InsertInput::Coroutine { first, next, width } = input else {
        return Ok(input);
    };
    let cursor = context.alloc_cursors(ONE)?;
    let record = temp(context, 1)?;
    let rowid = temp(context, 1)?;
    let width_op = int(width)?;
    op(
        context,
        Opcode::OpenEphemeral,
        [Cursor(cursor), width_op, ZERO],
    )?;
    let done = label(context)?;
    let loop_top = pc(context)?;
    op(
        context,
        Opcode::Yield,
        [Reg(next), Operand::Label(done), ZERO],
    )?;
    op(
        context,
        Opcode::MakeRecord,
        [Reg(first), width_op, Reg(record)],
    )?;
    op(
        context,
        Opcode::NewRowid,
        [Cursor(cursor), Reg(rowid), ZERO],
    )?;
    op(
        context,
        Opcode::Insert,
        [Cursor(cursor), Reg(record), Reg(rowid)],
    )?;
    goto(context, Address(loop_top))?;
    context.resolve_label(done)?;
    release(context, record, 1)?;
    release(context, rowid, 1)?;
    Ok(InsertInput::Materialized { cursor, width })
}

fn row_register(table: &PlanningTable, first: Register, column: usize) -> DbResult<Register> {
    let offset = storage_offset(&table.columns, table.non_virtual_columns, column as u16)?;
    register_at(first, offset)
}

fn input_columns(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    (target, table): (TriggerTable, &PlanningTable),
    mapping: &ColumnMap,
    input: InsertInput<'_>,
    rowid: Register,
    before_trigger: bool,
) -> DbResult<()> {
    for (pos, column) in table.columns.iter().enumerate() {
        let reg = row_register(table, rowid, pos)?;
        if table.integer_primary_key_column == Some(pos as u16)
            || (before_trigger && column.flags.contains(ColumnFlags::STORED))
        {
            op(context, Opcode::SoftNull, [Reg(reg), ZERO, ZERO])?;
        } else if !column.flags.intersects(ColumnFlags::GENERATED) {
            if let Some(input_pos) = mapping.slots[pos] {
                input.load(context, services, input_pos, reg)?;
            } else {
                column_default(context, services, target, column, reg)?;
            }
        }
    }
    Ok(())
}

fn load_rowid(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    input: InsertInput<'_>,
    source: Option<usize>,
    rowid: Register,
    data: Option<CursorId>,
    counter: Option<Register>,
) -> DbResult<bool> {
    let generated = source.is_none_or(|pos| input.explicit_null(pos) && data.is_some());
    let auto_reg = counter.map_or(ZERO, Reg);
    if generated {
        if let Some(cursor) = data {
            op(
                context,
                Opcode::NewRowid,
                [Cursor(cursor), Reg(rowid), auto_reg],
            )?;
        } else {
            op(context, Opcode::Null, [ZERO, Reg(rowid), ZERO])?;
        }
        return Ok(data.is_some());
    }
    input.load(
        context,
        services,
        source.ok_or_else(|| internal("missing rowid input"))?,
        rowid,
    )?;
    let check = label(context)?;
    let done = label(context)?;
    if let Some(cursor) = data {
        op(
            context,
            Opcode::NotNull,
            [Reg(rowid), Operand::Label(check), ZERO],
        )?;
        op(
            context,
            Opcode::NewRowid,
            [Cursor(cursor), Reg(rowid), auto_reg],
        )?;
    } else {
        op(
            context,
            Opcode::IsNull,
            [Reg(rowid), Operand::Label(done), ZERO],
        )?;
    }
    context.resolve_label(check)?;
    op(context, Opcode::MustBeInt, [Reg(rowid), ZERO, ZERO])?;
    may_abort(context)?;
    context.resolve_label(done)?;
    Ok(false)
}

pub(crate) fn sqlite3_insert<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    (mut source, columns): (SrcList, Option<IdList>),
    mut select: Option<Select>,
    conflict: ConflictAction,
    mut upsert: Vec<Upsert>,
    inherited: Option<&ReturningScope>,
) -> DbResult<()> {
    parse_status(context)?;
    if source.0.len() != 1 {
        return Err(internal("INSERT requires one target"));
    }
    let target = src_list_lookup(context, &mut lowerer.0, &mut source)?;
    let db_name = database_name(context, target.db)?;
    let name = copy_bytes(&context.catalog_table(target.db, target.id)?.name)?;
    if auth_check(context, SQLITE_INSERT, Some(&name), None, Some(&db_name))?
        != AuthorizerDecision::Allow
    {
        return parse_status(context);
    }
    let (triggers, timings) = triggers_exist(context, target, TriggerOp::Insert, None, inherited)?;
    if context.catalog_table(target.db, target.id)?.is_view() {
        lowerer.0.copy_view(context, target.db, target.id)?;
    }
    let mut table = context.catalog_table_owned(target.db, target.id)?;
    let instance = is_read_only(context, target, &table, &triggers)?;
    if instance.is_some() {
        table = context.catalog_table_owned(target.db, target.id)?;
    }
    let values = if select.as_ref().is_some_and(|select| {
        select.flags.contains(SelectFlags::VALUES)
            && select.prior.is_none()
            && select.source.0.is_empty()
    }) {
        select.take().map(|select| select.result)
    } else {
        None
    };
    context.mark_count_changes();
    context.begin_write_operation(target.db, select.is_some() || !triggers.is_empty())?;
    if columns.is_none() && triggers.is_empty() {
        if let Some(select) = &select {
            if xfer_optimization(context, lowerer, target, &table, select, conflict)? {
                return if top_level(context) {
                    sqlite3_autoincrement_end(context)
                } else {
                    Ok(())
                };
            }
        }
    }
    let counter = auto_inc_begin(context, target, &table)?;
    let item = &source.0[0];
    let mapping = map_columns(
        context,
        &table,
        item,
        columns.as_ref(),
        select.is_none() && values.is_none(),
    )?;
    let mut values = values;
    let input = if let Some(select) = &mut select {
        let Some(input) = select_input(context, lowerer, select)? else {
            return Ok(());
        };
        if !triggers.is_empty() || reads_table(context, target.db, &table, instance)? {
            materialize_input(context, input)?
        } else {
            input
        }
    } else if let Some(values) = &mut values {
        let mut scopes = ResolverScopes::default();
        let scope = scopes.push(NameContext::new(None, None))?;
        Resolver::new(&mut lowerer.0, &mut scopes)
            .resolve_expr_list_names(context, scope, values)?;
        InsertInput::Values(values)
    } else {
        InsertInput::Default
    };
    let supplied = input.width();
    if supplied != mapping.width {
        let message = if columns.is_some() {
            format!("{supplied} values for {} columns", mapping.width)
        } else {
            format!(
                " has {} columns but {supplied} values were supplied",
                mapping.width
            )
        };
        return Err(if columns.is_some() {
            DbError::new(ResultCode::ERROR, message)
        } else {
            error_parts(
                ResultCode::ERROR,
                &[b"table ", &insert_target_name(item)?, message.as_bytes()],
            )
        });
    }
    let row_count = if top_level(context)
        && context
            .connection()
            .flags
            .contains(ConnectionFlags::COUNT_ROWS)
        && context.with_parse(|parse| Ok(parse.returning.is_none()))?
    {
        let reg = context.alloc_registers(ONE)?;
        op(context, Opcode::Integer, [ZERO, Reg(reg), ZERO])?;
        Some(reg)
    } else {
        None
    };
    let mut index_registers = Vec::new();
    let ordinary = !table.is_view && instance.is_none();
    let cursors = if ordinary {
        let cursors = sqlite3_open_table_and_indices(
            context,
            target.db,
            &table,
            Opcode::OpenWrite,
            0,
            None,
            None,
        )?
        .ok_or_else(|| internal("missing ordinary INSERT cursors"))?;
        index_registers.try_reserve_exact(table.indexes.len())?;
        for &index in &table.indexes {
            let fields = context.catalog_index(target.db, index)?.columns.len();
            index_registers.push(Some(context.alloc_registers(width(1 + fields)?)?));
        }
        Some(cursors)
    } else {
        None
    };
    let record = if ordinary && table.has_rowid() {
        Some(context.alloc_registers(ONE)?)
    } else {
        None
    };
    let row_width = table.columns.len() + 1;
    let prefix = if triggers.is_empty() {
        usize::from(instance.is_some())
    } else {
        row_width
    };
    let frame = context.alloc_registers(width(prefix + row_width)?)?;
    let rowid = register_at(frame, prefix)?;
    let first = register_at(rowid, 1)?;
    if !upsert.is_empty() {
        let Some(cursors) = cursors else {
            return Err(if table.is_view {
                DbError::new(ResultCode::ERROR, "cannot UPSERT a view")
            } else {
                error_parts(
                    ResultCode::ERROR,
                    &[b"UPSERT not implemented for virtual table \"", &name, b"\""],
                )
            });
        };
        reject_explicit_nulls(&upsert)?;
        source.0[0].cursor = Some(cursors.data);
        for clause in &mut upsert {
            clause.data_register = Some(first);
            clause.data_cursor = Some(cursors.data);
            clause.index_cursor = Some(cursors.first_index);
        }
        upsert_analyze_target(context, &mut lowerer.0, target.db, &mut source, &mut upsert)?;
    }

    let ignore = label(context)?;
    let end = label(context)?;
    let loop_top = match input {
        InsertInput::Materialized { cursor, .. } => {
            op(
                context,
                Opcode::Rewind,
                [Cursor(cursor), Operand::Label(end), ZERO],
            )?;
            pc(context)?
        }
        InsertInput::Coroutine { next, .. } => {
            let top = pc(context)?;
            op(
                context,
                Opcode::Yield,
                [Reg(next), Operand::Label(end), ZERO],
            )?;
            top
        }
        _ => pc(context)?,
    };
    let before = timings.contains(TriggerTiming::BEFORE);
    let row_triggers = RowTriggers {
        triggers: &triggers,
        table: target,
        changes: None,
    };
    input_columns(
        context,
        &mut lowerer.0,
        (target, &table),
        &mapping,
        input,
        rowid,
        before,
    )?;
    if before {
        let before_frame = temp(context, row_width * 2)?;
        let before_rowid = register_at(before_frame, row_width)?;
        let before_first = register_at(before_rowid, 1)?;
        if let Some(pos) = mapping.rowid {
            input.load(context, &mut lowerer.0, pos, before_rowid)?;
            let valid = label(context)?;
            op(
                context,
                Opcode::NotNull,
                [Reg(before_rowid), Operand::Label(valid), ZERO],
            )?;
            op(context, Opcode::Integer, [Int(-1), Reg(before_rowid), ZERO])?;
            context.resolve_label(valid)?;
            op(context, Opcode::MustBeInt, [Reg(before_rowid), ZERO, ZERO])?;
            may_abort(context)?;
        } else {
            op(context, Opcode::Integer, [Int(-1), Reg(before_rowid), ZERO])?;
        }
        op(
            context,
            Opcode::Copy,
            [
                Reg(first),
                Reg(before_first),
                Int(i32::from(table.non_virtual_columns) - 1),
            ],
        )?;
        if table.flags.intersects(TableFlags::HAS_GENERATED) {
            sqlite3_compute_generated_columns(context, lowerer, target, &table, before_first)?;
        }
        if !table.is_view {
            sqlite3_table_affinity(context, target, &table, Some(before_first))?;
        }
        code_row_trigger(
            context,
            lowerer,
            row_triggers,
            TriggerOp::Insert,
            TriggerTiming::BEFORE,
            RowTriggerCall {
                row: before_frame,
                conflict,
                ignore: Operand::Label(ignore),
            },
            inherited,
        )?;
        release(context, before_frame, row_width * 2)?;
    }
    if !table.is_view {
        let append = load_rowid(
            context,
            &mut lowerer.0,
            input,
            mapping.rowid,
            rowid,
            cursors
                .filter(|_| table.has_rowid())
                .map(|cursor| cursor.data),
            counter,
        )?;
        auto_inc_step(context, counter, rowid)?;
        if table.flags.intersects(TableFlags::HAS_GENERATED) {
            sqlite3_compute_generated_columns(context, lowerer, target, &table, first)?;
        }
        if let Some(instance) = instance {
            let old = Register(rowid.0 - 1);
            op(context, Opcode::Null, [ZERO, Reg(old), ZERO])?;
            context.register_vtab_write(target.db, target.id)?;
            let action = constraint_action(conflict, ConflictAction::Abort);
            emit(
                context,
                Opcode::VUpdate,
                [Int(1), int(table.columns.len() + 2)?, Reg(old)],
                P4::VirtualTable(instance),
                action as u16,
            )?;
            may_abort(context)?;
        } else if let Some(cursors) = cursors {
            let row = RowWrite {
                target,
                table: &table,
                cursors,
                new: rowid,
                indexes: &index_registers,
                record,
            };
            let replace = sqlite3_generate_constraint_checks(
                context,
                lowerer,
                ConstraintCheck {
                    row,
                    old: None,
                    changes: None,
                    changes_key: mapping.rowid.is_some(),
                    conflict,
                    ignore,
                    upsert: &upsert,
                    source: Some(&source),
                    inherited,
                },
            )?;
            fk_check(context, lowerer, target, FkRow::New(rowid), None, false)?;
            let use_seek = !replace
                || (context.active_trigger_id().is_none()
                    && context
                        .with_vdbe(|vdbe| Ok(vdbe.code().metadata.subprograms.is_empty()))?);
            sqlite3_complete_insertion(context, row, 0, append, use_seek)?;
        } else {
            return Err(internal("missing INSERT destination"));
        }
    }
    if let Some(reg) = row_count {
        op(context, Opcode::AddImm, [Reg(reg), Int(1), ZERO])?;
    }
    if !triggers.is_empty() {
        code_row_trigger(
            context,
            lowerer,
            row_triggers,
            TriggerOp::Insert,
            TriggerTiming::AFTER,
            RowTriggerCall {
                row: frame,
                conflict,
                ignore: Operand::Label(ignore),
            },
            inherited,
        )?;
    }
    context.resolve_label(ignore)?;
    match input {
        InsertInput::Materialized { cursor, .. } => {
            op(
                context,
                Opcode::Next,
                [Cursor(cursor), Address(loop_top), ZERO],
            )?;
            context.resolve_label(end)?;
            op(context, Opcode::Close, [Cursor(cursor), ZERO, ZERO])?;
        }
        InsertInput::Coroutine { .. } => {
            goto(context, Address(loop_top))?;
            context.resolve_label(end)?;
        }
        _ => context.resolve_label(end)?,
    }
    if top_level(context) {
        sqlite3_autoincrement_end(context)?;
    }
    if let Some(reg) = row_count {
        context.with_vdbe(|vdbe| code_change_count(vdbe, reg, b"rows inserted"))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{ExprDetail, ExprLiteral, ExprOrigin, IdListItem, IndexKind, SchemaRoot};
    use std::num::NonZeroU16;
    use syntax::parse::{TK_DOT, TK_FUNCTION, TK_ID, TK_INTEGER, TK_PLUS};

    use crate::delete::tests::{column, compile, target, Host, Services, CHILD, INDEX, PARENT};
    use crate::expr::ast_affinity::{expr, expr_attach_subtrees, expr_list_append};
    use crate::fkey::tests::unique_index;

    fn example() -> Host {
        let mut host = Host::new();
        host.parent.columns = vec![
            column(b"id", Affinity::Integer),
            column(b"value", Affinity::Text),
        ];
        host.parent.integer_primary_key_column = Some(0);
        host.parent.non_virtual_columns = 2;
        host
    }

    fn values(exprs: impl IntoIterator<Item = Expr>) -> Select {
        let mut result = ExprList::default();
        for expr in exprs {
            expr_list_append(&mut result, expr).unwrap();
        }
        Select {
            result,
            flags: SelectFlags::VALUES,
            ..Select::default()
        }
    }

    fn integer(n: u32) -> Expr {
        let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
        expr.flags.insert(ExprFlags::INT_VALUE);
        expr.literal = ExprLiteral::Integer(n);
        expr
    }

    fn col(number: i16) -> Expr {
        let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
        expr.detail = ExprDetail::Table(Some(PARENT));
        expr.table_or_register = -1;
        expr.column_or_variable = number;
        expr
    }

    #[test]
    fn upsert_lowers_excluded_values_with_update_on_the_insert_cursor() {
        let mut host = example();
        let mut excluded = expr(ExprOp::Token(TK_DOT), None).unwrap();
        expr_attach_subtrees(
            &mut excluded,
            Some(expr(ExprOp::Token(TK_ID), Some(b"excluded")).unwrap()),
            Some(expr(ExprOp::Token(TK_ID), Some(b"value")).unwrap()),
        );
        let mut assignments = values([excluded]).result;
        assignments.0[0].name = Some(b"value".as_slice().into());
        let clause = crate::upsert::upsert_new(None, None, Some(assignments), None);
        let program = compile(&mut host, |context, lowerer| {
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                Some(values([integer(1), integer(7)])),
                ConflictAction::Default,
                vec![clause],
                None,
            )
        })
        .unwrap();
        let ops = program.instructions();
        let mut opens = ops.iter().filter(|op| op.opcode == Opcode::OpenWrite);
        let cursor = opens.next().unwrap().p1;
        assert!(opens.next().is_none());
        let mut writes = ops.iter().filter(|op| op.opcode == Opcode::Insert);
        let update = writes.next().unwrap();
        assert_eq!(update.p1, cursor);
        assert_ne!(update.p5 & u16::from(OPFLAG_ISUPDATE), 0);
        assert_eq!(writes.next().unwrap().p1, cursor);
    }

    #[test]
    fn insert_rowid_constraint_retains_raw_key_name_with_small_length_limit() {
        let mut host = example();
        host.parent.columns[0].name = Box::from(&b"i\xff"[..]);
        host.limits[0] = 3;
        let program = compile(&mut host, |context, lowerer| {
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                Some(values([integer(1), integer(7)])),
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        })
        .unwrap();
        let halt = program
            .instructions()
            .iter()
            .find(|op| op.opcode == Opcode::Halt && op.p1 == Int(1555))
            .unwrap();
        assert_eq!(halt.p2, Int(ConflictAction::Abort as i32));
        assert_eq!(halt.p5, 2);
        assert!(matches!(&halt.p4, P4::Bytes(bytes) if bytes.as_ref() == b"p.i\xff"));
    }

    #[test]
    fn insert_rejects_an_ignored_function_in_a_stored_default() {
        let mut host = example();
        host.ignore_function = Some(b"hidden");
        crate::build::catalog::column_set_expr(
            &mut host.parent,
            1,
            expr(ExprOp::Token(TK_FUNCTION), Some(b"hidden")).unwrap(),
        )
        .unwrap();
        let result = compile(&mut host, |context, lowerer| {
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                None,
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        });
        let Err(error) = result else {
            panic!("INSERT accepted an unauthorized stored default");
        };
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"not authorized to use function: hidden"
        );
    }

    #[test]
    fn table_and_index_affinities_handle_virtuals_and_numeric_keys() {
        let mut host = example();
        let mut virtual_col = column(b"virtual", Affinity::Real);
        virtual_col.flags.insert(ColumnFlags::VIRTUAL);
        host.parent.columns.insert(1, virtual_col);
        host.parent.columns.push(column(b"ignored", Affinity::Blob));
        assert_eq!(
            sqlite3_table_affinity_str(&host.parent.columns).unwrap(),
            [Affinity::Integer, Affinity::Text]
        );

        let mut index = unique_index();
        index.table = PARENT;
        index.columns = vec![
            IndexedColumn::Column(1),
            IndexedColumn::Column(2),
            IndexedColumn::Rowid,
        ];
        index.affinities.clear();
        assert_eq!(
            sqlite3_index_affinity_str(&host.parent, &mut index).unwrap(),
            [Affinity::Numeric, Affinity::Text, Affinity::Numeric]
        );
    }

    #[test]
    fn update_dependency_distinguishes_rowid_from_column_updates() {
        let mut expr = Expr::new(ExprOp::Token(TK_PLUS), ExprOrigin::Offset(0));
        expr.left = Some(Box::new(col(1)));
        expr.right = Some(Box::new(col(-1)));
        assert!(!sqlite3_expr_references_updated_column(
            &expr,
            &[Some(0), None],
            false
        ));
        assert!(sqlite3_expr_references_updated_column(
            &expr,
            &[Some(0), None],
            true
        ));
        assert!(sqlite3_expr_references_updated_column(
            &expr,
            &[None, Some(0)],
            false
        ));
    }

    #[test]
    fn strict_default_insert_checks_before_packing() {
        let mut host = example();
        host.parent.flags.insert(TableFlags::STRICT);
        host.parent.columns[0].standard_type = ColumnType::Integer;
        host.parent.columns[1].standard_type = ColumnType::Text;
        let program = compile(&mut host, |context, lowerer| {
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                None,
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        })
        .unwrap();
        let ops = program.instructions();
        let pack = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::MakeRecord)
            .unwrap();
        let check = &ops[pack - 1];
        assert_eq!(check.opcode, Opcode::TypeCheck);
        assert_eq!(
            (check.p1, check.p2, check.p3),
            (ops[pack].p1, ops[pack].p2, ZERO)
        );
        assert!(matches!(check.p4, P4::Table(PARENT)));
        assert!(ops[..pack - 1]
            .iter()
            .any(|insn| insn.opcode == Opcode::NewRowid));
    }

    #[test]
    fn insert_reports_arity_and_protects_generated_columns() {
        let mut host = example();
        let result = compile(&mut host, |context, lowerer| {
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                Some(values([integer(1)])),
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        });
        let Err(error) = result else {
            panic!("wrong arity accepted")
        };
        assert_eq!(
            error.message_bytes(),
            b"table p has 2 columns but 1 values were supplied"
        );
        host.parent.columns[1].flags.insert(ColumnFlags::STORED);
        let result = compile(&mut host, |context, lowerer| {
            let names = IdList(vec![IdListItem {
                name: b"VALUE".as_slice().into(),
            }]);
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), Some(names)),
                Some(values([integer(1)])),
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        });
        let Err(error) = result else {
            panic!("generated column accepted")
        };
        assert_eq!(
            error.message_bytes(),
            b"cannot INSERT into generated column \"value\""
        );
    }

    #[test]
    fn ignore_branches_around_all_writes_on_not_null_failure() {
        let mut host = example();
        host.parent.columns[1].not_null = ConflictAction::Abort;
        let program = compile(&mut host, |context, lowerer| {
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                None,
                ConflictAction::Ignore,
                Vec::new(),
                None,
            )
        })
        .unwrap();
        let ops = program.instructions();
        let jump = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::IsNull)
            .unwrap();
        let insert = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::Insert)
            .unwrap();
        let destination = ops[jump].p2.as_address().unwrap().0 as usize;
        assert!(jump < insert && insert < destination);
        assert_eq!(ops[destination].opcode, Opcode::Halt);
    }

    #[test]
    fn autoincrement_reports_bad_sequence_and_uses_root_counter() {
        let mut host = example();
        host.parent.flags.insert(TableFlags::AUTOINCREMENT);
        for sequence in [None, Some(CHILD)] {
            host.schema.sequence_table = sequence;
            let result = compile(&mut host, |context, lowerer| {
                sqlite3_insert(
                    context,
                    lowerer,
                    (target(b"p"), None),
                    None,
                    ConflictAction::Default,
                    Vec::new(),
                    None,
                )
            });
            let Err(error) = result else {
                panic!("missing or malformed sqlite_sequence accepted")
            };
            assert_eq!(error.code, CORRUPT_SEQUENCE);
            assert_eq!(error.message_bytes(), b"database disk image is malformed");
        }
        host.child.columns = vec![
            column(b"name", Affinity::Blob),
            column(b"seq", Affinity::Blob),
        ];
        host.child.non_virtual_columns = 2;
        let program = compile(&mut host, |context, lowerer| {
            let table = context.catalog_table_owned(DbId::MAIN, PARENT)?;
            let target_table = TriggerTable {
                db: DbId::MAIN,
                id: PARENT,
            };
            assert_eq!(
                auto_inc_begin(context, target_table, &table)?,
                Some(Register(2))
            );
            sqlite3_autoincrement_begin(context)?;
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                None,
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        })
        .unwrap();
        let ops = program.instructions();
        let init = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::String8)
            .unwrap();
        let step = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::MemMax)
            .unwrap();
        let writeback = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::Le)
            .unwrap();
        assert!(init < step && step < writeback);
        assert_eq!(ops[step].p1, Reg(Register(2)));
        assert_eq!(
            ops.iter().filter(|insn| insn.opcode == Opcode::Le).count(),
            1
        );
    }

    #[test]
    fn transfer_copies_raw_rowid_table_record_without_a_column_decode() {
        let mut host = example();
        host.child.columns = host.parent.columns.clone();
        host.child.integer_primary_key_column = Some(0);
        host.child.non_virtual_columns = 2;
        let program = compile(&mut host, |context, lowerer| {
            let mut select = values([Expr::new(ExprOp::Token(TK_ASTERISK), ExprOrigin::Offset(0))]);
            select.flags.remove(SelectFlags::VALUES);
            select.source = target(b"child");
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                Some(select),
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        })
        .unwrap();
        assert!(program
            .instructions()
            .iter()
            .any(|insn| insn.opcode == Opcode::RowData));
        assert!(program
            .instructions()
            .iter()
            .any(|insn| insn.opcode == Opcode::NotExists));
        assert!(!program
            .instructions()
            .iter()
            .any(|insn| matches!(insn.opcode, Opcode::Column | Opcode::MakeRecord)));
        host.child.root = SchemaRoot::Page(2);
        assert!(!xfer_compatible_tables(&host.child, &host.parent, false).unwrap());
    }

    #[test]
    fn values_keeps_union_all_under_with_and_targets_indexes_in_clause_order() {
        let mut host = example();
        compile(&mut host, |context, lowerer| {
            context.with_parse(|parse| {
                parse.has_with = true;
                Ok(())
            })?;
            let select = sqlite3_multi_values(
                context,
                lowerer,
                values([integer(1)]),
                values([integer(2)]).result,
            )?;
            assert_eq!(select.compound_op, Some(CompoundOp::UnionAll));
            assert!(select.flags.contains(SelectFlags::MULTI_VALUE));
            assert!(select.prior.is_some() && select.source.0.is_empty());
            let mut table = context.catalog_table_owned(DbId::MAIN, PARENT)?;
            table.indexes = vec![IndexId(1), IndexId(2)];
            let mut clause =
                crate::upsert::upsert_new(Some(values([col(1)]).result), None, None, None);
            clause.index = Some(IndexId(2));
            let mut redundant =
                crate::upsert::upsert_new(Some(values([col(1)]).result), None, None, None);
            redundant.index = clause.index;
            redundant.duplicate = true;
            let ipk = crate::upsert::upsert_new(Some(values([col(0)]).result), None, None, None);
            let mut iter = index_iterator_first(&table, &[clause, redundant, ipk], true, false)?;
            assert_eq!(
                index_iterator_next(&mut iter),
                Some(IndexListTerm::Index {
                    id: IndexId(2),
                    ordinal: 1
                })
            );
            assert_eq!(index_iterator_next(&mut iter), Some(IndexListTerm::Rowid));
            assert_eq!(
                index_iterator_next(&mut iter),
                Some(IndexListTerm::Index {
                    id: IndexId(1),
                    ordinal: 0
                })
            );
            assert_eq!(index_iterator_next(&mut iter), None);
            op(context, Opcode::Noop, [ZERO; 3])?;
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn evaluates_forward_generated_dependencies_and_rejects_cycles() {
        let mut host = example();
        host.parent.flags.insert(TableFlags::HAS_STORED);
        for (pos, name) in [b"earlier".as_slice(), b"later"].into_iter().enumerate() {
            let mut generated = column(name, Affinity::Integer);
            generated.flags.insert(ColumnFlags::STORED);
            generated.default_index = NonZeroU16::new(pos as u16 + 1);
            host.parent.columns.push(generated);
        }
        host.parent.non_virtual_columns = 4;
        let TableKind::Ordinary { defaults, .. } = &mut host.parent.kind else {
            unreachable!()
        };
        expr_list_append(defaults, col(3)).unwrap();
        expr_list_append(defaults, integer(71)).unwrap();
        let emit = |context: &mut Context<'_, '_, '_>, lowerer: &mut WhereLowerer<Services>| {
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                None,
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        };
        let program = compile(&mut host, emit).unwrap();
        let ops = program.instructions();
        let constant = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::Integer && insn.p1 == Int(71))
            .unwrap();
        let copy = ops
            .iter()
            .enumerate()
            .position(|(i, insn)| {
                i > constant && insn.opcode == Opcode::SCopy && insn.p1 == ops[constant].p2
            })
            .unwrap();
        assert_eq!(
            ops[copy].p2.as_register().unwrap().0 + 1,
            ops[constant].p2.as_register().unwrap().0
        );
        let TableKind::Ordinary { defaults, .. } = &mut host.parent.kind else {
            unreachable!()
        };
        defaults.0[1].expr = col(2);
        let cycle = visit_generated_columns(&host.parent.columns, |_, column, flags| {
            let expr = column_expression(&host.parent, column)?.unwrap();
            Ok(!expr_column_flag_union(expr, flags).contains(ColumnFlags::NOT_AVAILABLE))
        })
        .unwrap()
        .unwrap();
        assert_eq!(&*cycle.name, b"later");
    }

    #[test]
    fn without_rowid_checks_primary_key_and_emits_preupdate_before_insertion() {
        let mut host = example();
        host.parent.flags.insert(TableFlags::WITHOUT_ROWID);
        host.parent.integer_primary_key_column = None;
        host.parent.indexes.push(INDEX);
        let mut index = unique_index();
        index.kind = IndexKind::PrimaryKey;
        index.key_columns = 1;
        index.columns.pop();
        index.collations.pop();
        index.sort_orders.pop();
        index.root = host.parent.root;
        host.index = Some(index);
        let program = compile(&mut host, |context, lowerer| {
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                Some(values([integer(1), integer(2)])),
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        })
        .unwrap();
        let ops = program.instructions();
        let check = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::NoConflict)
            .unwrap();
        let preupdate = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::Insert)
            .unwrap();
        let insert = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::IdxInsert)
            .unwrap();
        assert!(check < preupdate && preupdate < insert);
        assert_eq!(ops[preupdate].p5, u16::from(OPFLAG_ISNOOP));
        assert_eq!(ops[preupdate].p1, ops[insert].p1);
        assert!(matches!(ops[preupdate].p4, P4::Table(PARENT)));
        assert!(!ops.iter().any(|insn| insn.opcode == Opcode::NewRowid));
    }

    #[test]
    fn values_coroutine_handoff_materializes_reads_of_destination() {
        let mut host = example();
        let program = compile(&mut host, |context, lowerer| {
            let next = context.alloc_registers(ONE)?;
            let output = context.alloc_registers(width(4)?)?;
            let output = register_at(output, 2)?;
            let entry = Pc(pc(context)?.0 + 1);
            op(
                context,
                Opcode::InitCoroutine,
                [Reg(next), ZERO, Address(entry)],
            )?;
            let read = context.alloc_cursors(ONE)?;
            let table = context.catalog_table_owned(DbId::MAIN, PARENT)?;
            sqlite3_open_table(context, DbId::MAIN, &table, read, Opcode::OpenRead)?;
            op(context, Opcode::Integer, [Int(9), Reg(output), ZERO])?;
            op(
                context,
                Opcode::Integer,
                [Int(10), Reg(register_at(output, 1)?), ZERO],
            )?;
            op(context, Opcode::Yield, [Reg(next), ZERO, ZERO])?;
            let mut left = Select {
                source: SrcList(vec![SrcItem {
                    arguments: SourceArguments::ValuesRowCount(1),
                    via_coroutine: true,
                    binding: SourceBinding::Subquery(Subquery {
                        select: Box::new(values([integer(9), integer(10)])),
                        materialize_entry: Some(entry),
                        return_register: Some(next),
                        result_register: Some(output),
                    }),
                    ..SrcItem::default()
                }]),
                flags: SelectFlags::VALUES,
                ..Select::default()
            };
            left = sqlite3_multi_values(
                context,
                lowerer,
                left,
                values([integer(11), integer(12)]).result,
            )?;
            sqlite3_multi_values_end(context, &left)?;
            sqlite3_insert(
                context,
                lowerer,
                (target(b"p"), None),
                Some(left),
                ConflictAction::Default,
                Vec::new(),
                None,
            )
        })
        .unwrap();
        let ops = program.instructions();
        let init = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::InitCoroutine)
            .unwrap();
        let end = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::EndCoroutine)
            .unwrap();
        let materialize = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::OpenEphemeral)
            .unwrap();
        let write = ops
            .iter()
            .position(|insn| insn.opcode == Opcode::OpenWrite)
            .unwrap();
        assert_eq!(ops[init].p2, Address(Pc(materialize as u32)));
        assert_eq!(
            ops[init + 1..end]
                .iter()
                .filter(|insn| insn.opcode == Opcode::Yield)
                .count(),
            2
        );
        assert!(materialize < write);
    }
}
