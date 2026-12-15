//! Lower UPDATE and the UPDATE arm of an INSERT ... ON CONFLICT.

use std::{num::NonZeroU32, sync::Arc};

use core::sqliteint::{
    Affinity, AuthorizerDecision, ColumnFlags, ConflictAction, ConnectionFlags, CursorId, DbError,
    DbResult, Expr, ExprList, ExprOp, ExprOrigin, FkRequirement, Index, IndexId, IndexedColumn,
    KeyCollation, KeyField, KeyInfo, NameContext, NameContextUse, NameFlags, OnePass, Pc, Register,
    ResolverScopes, ResultCode, SelectDestKind, SelectFlags, SelectSpec, SourceUse, SrcList,
    TableFlags, TriggerOp, TriggerTiming, Upsert, UpsertId, VirtualTableId, WhereAuxiliary,
    WhereFlags, WherePlanOptions, OPFLAG_ISNOOP, OPFLAG_ISUPDATE, OPFLAG_NOCHNG,
    OPFLAG_SAVEPOSITION,
};
use core::vdbemem::{value_from_expr, ValueSettings};
use syntax::parse::TK_ROW;
use vm::Operand::{Address, Cursor, Int, Register as Reg};
use vm::{Label, Opcode, Operand, P4};

use crate::auth::{auth_check, auth_context_pop, auth_context_push};
use crate::build::catalog::{authorize_column_default, column_expr};
use crate::build::sources_txn::{may_abort, multi_write};
use crate::delete::{
    code_change_count, column_affinity_prefix, database_name, emit, error_parts,
    generate_row_index_delete, internal, is_read_only, label, materialize_view, op, parse_status,
    register_at, src_list_lookup, storage_offset, DmlServices,
};
use crate::expr::analysis_subqueries::{expr_contains_subquery, is_rowid};
use crate::expr::ast_affinity::expr_list_append;
use crate::expr::emit::{ExprEmitServices, ExprEmitter};
use crate::fkey::{fk_actions, fk_check, fk_oldmask, fk_required, FkRow};
use crate::insert::{
    sqlite3_autoincrement_end, sqlite3_complete_insertion, sqlite3_compute_generated_columns,
    sqlite3_expr_references_updated_column, sqlite3_generate_constraint_checks,
    sqlite3_open_table_and_indices, sqlite3_table_affinity, ConstraintCheck, RowWrite,
    WriteCursors,
};
use crate::resolve::Resolver;
use crate::select::emit::{sqlite3_select, SelectEmitServices};
use crate::select::output::{column_index, select_dest_init, select_new};
use crate::spine::CompileContext;
use crate::trigger::{
    code_row_trigger, trigger_colmask, triggers_exist, ReturningScope, RowTrigger, RowTriggerCall,
    RowTriggers, TriggerTable,
};
use crate::where_plan::{
    emit::{where_begin, where_end, WhereBegin},
    terms_stats::{where_ok_one_pass, where_uses_deferred_seek},
};
use crate::wherecode::WhereLowerer;
use crate::whereint::PlanningTable;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const ONE: NonZeroU32 = NonZeroU32::MIN;
const ZERO: Operand = Int(0);
const SQLITE_UPDATE: i32 = 23;
const LENGTH_LIMIT: usize = 0;

fn width(n: usize) -> DbResult<NonZeroU32> {
    u32::try_from(n)
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or_else(|| internal("invalid UPDATE register or cursor count"))
}

fn int(n: usize) -> DbResult<Operand> {
    i32::try_from(n)
        .map(Int)
        .map_err(|_| internal("UPDATE operand out of range"))
}

fn cursor_at(first: CursorId, offset: usize) -> DbResult<CursorId> {
    register_at(Register(first.0), offset).map(|reg| CursorId(reg.0))
}

fn column_default_uncommon_case(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    target: TriggerTable,
    column: u16,
    instruction: Pc,
) -> DbResult<()> {
    let (expr, affinity) = {
        let table = context.catalog_table(target.db, target.id)?;
        let column = table
            .columns
            .get(usize::from(column))
            .ok_or_else(|| internal("missing column for UPDATE default"))?;
        let expr = column_expr(table, column)
            .ok_or_else(|| internal("missing UPDATE column default expression"))?;
        (services.duplicate_expr(expr)?, column.affinity)
    };
    authorize_column_default(context, &expr)?;
    let connection = context.connection();
    let settings = ValueSettings {
        length_limit: usize::try_from(connection.limits[LENGTH_LIMIT])
            .map_err(|_| internal("invalid connection length limit"))?,
        ..ValueSettings::default()
    };
    if let Some(value) = value_from_expr(&settings, Some(&expr), connection.encoding, affinity)? {
        context.with_vdbe(|vdbe| {
            let op = vdbe.code().instruction_mut(instruction)?;
            if op.opcode != Opcode::Column {
                return Err(internal("column default requires an OP_Column"));
            }
            op.p4 = P4::Value(Arc::new(value));
            Ok(())
        })?;
    }
    Ok(())
}

/// Complete a Column read, including the value used for records written before
/// ALTER TABLE ADD COLUMN and the read-side conversion of integer-stored REALs.
pub(crate) fn sqlite3_column_default(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    target: TriggerTable,
    column: u16,
    dest: Register,
    instruction: Pc,
) -> DbResult<()> {
    let table = context.catalog_table(target.db, target.id)?;
    let descriptor = table
        .columns
        .get(usize::from(column))
        .ok_or_else(|| internal("missing column for UPDATE default"))?;
    let has_default = descriptor.default_index.is_some();
    let real = descriptor.affinity == Affinity::Real;
    if has_default {
        column_default_uncommon_case(context, services, target, column, instruction)?;
    }
    if real {
        op(context, Opcode::RealAffinity, [Reg(dest), ZERO, ZERO])?;
    }
    Ok(())
}

fn index_column_is_being_updated(
    index: &Index,
    position: usize,
    changes: &[Option<usize>],
    rowid: bool,
) -> DbResult<bool> {
    match index.columns.get(position) {
        Some(&IndexedColumn::Column(column)) => changes
            .get(usize::from(column))
            .map(Option::is_some)
            .ok_or_else(|| internal("index refers to a missing UPDATE column")),
        Some(IndexedColumn::Expression) => {
            let term = index
                .expressions
                .0
                .get(position)
                .ok_or_else(|| internal("missing expression index term"))?;
            Ok(sqlite3_expr_references_updated_column(
                &term.expr, changes, rowid,
            ))
        }
        Some(IndexedColumn::Rowid) => Ok(rowid),
        None => Err(internal("missing index key term")),
    }
}

fn index_where_clause_might_change(index: &Index, changes: &[Option<usize>], rowid: bool) -> bool {
    index
        .predicate
        .as_ref()
        .is_some_and(|expr| sqlite3_expr_references_updated_column(expr, changes, rowid))
}

fn expr_row_column(column: Option<u16>) -> DbResult<Expr> {
    let mut expr = Expr::new(ExprOp::Token(TK_ROW), ExprOrigin::Offset(0));
    expr.column_or_variable = i16::try_from(column.map_or(0, |col| u32::from(col) + 1))
        .map_err(|_| internal("UPDATE FROM column out of range"))?;
    Ok(expr)
}

struct PrimaryIndex {
    slot: usize,
    id: IndexId,
    index: Index,
}

impl PrimaryIndex {
    fn key(&self) -> DbResult<&[IndexedColumn]> {
        let count = usize::from(self.index.key_columns);
        self.index
            .columns
            .get(..count)
            .filter(|key| !key.is_empty())
            .ok_or_else(|| internal("invalid UPDATE primary key"))
    }
}

fn primary_index(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    table: &PlanningTable,
) -> DbResult<Option<PrimaryIndex>> {
    if table.has_rowid() {
        return Ok(None);
    }
    for (slot, &id) in table.indexes.iter().enumerate() {
        if context.catalog_index(target.db, id)?.is_primary_key() {
            return Ok(Some(PrimaryIndex {
                slot,
                id,
                index: context.catalog_index_owned(target.db, id)?,
            }));
        }
    }
    Err(internal("WITHOUT ROWID UPDATE target has no primary index"))
}

fn key_column(column: IndexedColumn) -> DbResult<u16> {
    match column {
        IndexedColumn::Column(col) => Ok(col),
        _ => Err(internal("invalid column in UPDATE primary key")),
    }
}

fn virtual_primary_column(primary: &PrimaryIndex) -> DbResult<u16> {
    let [column] = primary.key()? else {
        return Err(internal("virtual table primary key must have one column"));
    };
    key_column(*column)
}

fn update_from_select<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    cursor: CursorId,
    update: &UpdateTarget<'_>,
    source: &SrcList,
    predicate: Option<&Expr>,
    values: ExprList,
) -> DbResult<()> {
    let (mut sources, predicate) = lowerer.0.with_ast_copy(|copy| {
        Ok((
            copy.src_list_dup(source, false)?,
            predicate
                .map(|expr| copy.expr_dup(expr, false))
                .transpose()?,
        ))
    })?;
    let (result, kind) = update_from_projection(update.table, update.primary, &mut sources, values)?;
    let mut select = context.with_parse(|parse| {
        select_new(
            parse,
            SelectSpec {
                result: Some(result),
                sources,
                predicate,
                group_by: ExprList::default(),
                having: None,
                order_by: ExprList::default(),
                flags: SelectFlags::UPDATE_FROM_SRC_CHECK
                    .union(SelectFlags::INCLUDE_HIDDEN)
                    .union(SelectFlags::UPDATE_FROM)
                    .union(SelectFlags::ORDER_BY_REQUIRED),
                limit: None,
            },
        )
    })?;
    let mut dest = select_dest_init(kind, Cursor(cursor).as_i32()?);
    dest.second_parameter = update.primary.map_or(-1, |pk| i32::from(pk.index.key_columns));
    sqlite3_select(context, lowerer, &mut select, &mut dest)?;
    Ok(())
}

fn update_from_projection(
    table: &PlanningTable,
    primary: Option<&PrimaryIndex>,
    sources: &mut SrcList,
    values: ExprList,
) -> DbResult<(ExprList, SelectDestKind)> {
    let [first, _, ..] = &mut sources.0[..] else {
        return Err(internal("UPDATE FROM requires more than one source"));
    };
    first.cursor = None;
    first.table = None;
    first.col_used = 0;
    first.rowid_used = false;
    let mut projection = ExprList::default();
    if let Some(primary) = primary {
        for &column in primary.key()? {
            let column = key_column(column)?;
            first.record_use(SourceUse::Column(column))?;
            expr_list_append(&mut projection, expr_row_column(Some(column))?)?;
        }
    } else if table.is_view {
        let columns = u16::try_from(table.columns.len())
            .map_err(|_| internal("UPDATE view has too many columns"))?;
        first.record_use(SourceUse::AllColumns(columns))?;
        for i in 0..columns {
            expr_list_append(&mut projection, expr_row_column(Some(i))?)?;
        }
    } else {
        first.record_use(SourceUse::Rowid)?;
        expr_list_append(&mut projection, expr_row_column(None)?)?;
    }
    if table.is_virtual {
        // The resolver's synthetic TK_ROW references bypass normal usage tracking.
        first.col_used = u64::MAX;
    }
    projection.0.try_reserve(values.0.len())?;
    for item in values.0 {
        expr_list_append(&mut projection, item.expr)?;
    }
    let kind = if table.is_view || table.is_virtual {
        SelectDestKind::Table
    } else {
        SelectDestKind::UpdateFrom
    };
    Ok((projection, kind))
}

struct Assignments {
    columns: Vec<Option<usize>>,
    rowid_rhs: Option<usize>,
    changes_rowid: bool,
    changes_primary_key: bool,
}

impl Assignments {
    fn changes_key(&self) -> bool {
        self.changes_rowid || self.changes_primary_key
    }
}

fn bind_assignments(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl DmlServices,
    update: &UpdateTarget<'_>,
    source: &mut SrcList,
    changes: &mut ExprList,
    scope_id: Option<UpsertId>,
) -> DbResult<Assignments> {
    let mut columns = Vec::new();
    columns.try_reserve_exact(update.table.columns.len())?;
    columns.resize(update.table.columns.len(), None);
    let mut bound = Assignments {
        columns,
        rowid_rhs: None,
        changes_rowid: false,
        changes_primary_key: false,
    };
    let from = source.0.len() > 1;
    let db_name = database_name(context, update.target.db)?;
    let mut scopes = ResolverScopes::default();
    let source_id = scopes.add_sources(source)?;
    let mut names = NameContext::new(Some(source_id), None);
    if let Some(id) = scope_id {
        names.context_use = NameContextUse::Upsert(id);
        names.flags.insert(NameFlags::U_UPSERT);
    }
    let scope = scopes.push(names)?;
    for (position, change) in changes.0.iter_mut().enumerate() {
        if !from {
            Resolver::new(services, &mut scopes).resolve_expr_names(
                context,
                scope,
                &mut change.expr,
            )?;
        }
        let name = change
            .name
            .as_deref()
            .ok_or_else(|| internal("UPDATE assignment has no column name"))?;
        let column = column_index(
            context.catalog_table(update.target.db, update.target.id)?,
            name,
        );
        let auth_name = if let Some(column) = column {
            let descriptor = update
                .table
                .columns
                .get(usize::from(column))
                .ok_or_else(|| internal("missing UPDATE target column"))?;
            if descriptor.flags.intersects(ColumnFlags::GENERATED) {
                return Err(error_parts(
                    ResultCode::ERROR,
                    &[
                        b"cannot UPDATE generated column \"",
                        &descriptor.name,
                        b"\"",
                    ],
                ));
            }
            if update.primary.is_some() && descriptor.flags.contains(ColumnFlags::PRIMARY_KEY) {
                bound.changes_primary_key = true;
            }
            bound.columns[usize::from(column)] = Some(position);
            descriptor.name.as_ref()
        } else if update.primary.is_none() && is_rowid(name) {
            b"ROWID"
        } else {
            context.with_parse(|parse| {
                parse.check_schema = true;
                Ok(())
            })?;
            return Err(error_parts(ResultCode::ERROR, &[b"no such column: ", name]));
        };
        let rowid = column.is_none() || column == update.table.integer_primary_key_column;
        if rowid {
            bound.rowid_rhs = Some(position);
            bound.changes_rowid = true;
        }
        match auth_check(
            context,
            SQLITE_UPDATE,
            Some(&update.table.name),
            Some(auth_name),
            Some(&db_name),
        )? {
            AuthorizerDecision::Allow => {}
            AuthorizerDecision::Ignore if rowid => bound.changes_rowid = false,
            AuthorizerDecision::Ignore => {
                if let Some(column) = column {
                    bound.columns[usize::from(column)] = None;
                }
            }
            AuthorizerDecision::Deny => {
                parse_status(context)?;
                return Err(DbError::new(ResultCode::AUTH, "not authorized"));
            }
        }
    }
    if update.table.flags.intersects(TableFlags::HAS_GENERATED) {
        let table = context.catalog_table(update.target.db, update.target.id)?;
        // A generated column can depend on one declared later. Iterate to closure.
        loop {
            let mut progress = false;
            for (position, column) in table.columns.iter().enumerate() {
                if bound.columns[position].is_none()
                    && column.flags.intersects(ColumnFlags::GENERATED)
                {
                    let expr = column_expr(table, column)
                        .ok_or_else(|| internal("missing UPDATE generation expression"))?;
                    if sqlite3_expr_references_updated_column(
                        expr,
                        &bound.columns,
                        bound.changes_rowid,
                    ) {
                        // Marks a dependency, not an expression in the SET list.
                        bound.columns[position] = Some(changes.0.len());
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }
    }
    if !from {
        crate::expr::ast_affinity::bind_vector_assignments(context, changes, |expr| {
            ExprEmitServices::duplicate_expr(services, expr)
        })?;
    }
    Ok(bound)
}

fn resolve_predicate(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl DmlServices,
    source: &mut SrcList,
    predicate: Option<&mut Expr>,
    scope_id: Option<UpsertId>,
) -> DbResult<bool> {
    let Some(predicate) = predicate else {
        return Ok(false);
    };
    let mut scopes = ResolverScopes::default();
    let source = scopes.add_sources(source)?;
    let mut names = NameContext::new(Some(source), None);
    if let Some(id) = scope_id {
        names.context_use = NameContextUse::Upsert(id);
        names.flags.insert(NameFlags::U_UPSERT);
    }
    let scope = scopes.push(names)?;
    Resolver::new(services, &mut scopes).resolve_expr_names(context, scope, predicate)?;
    Ok(scopes.context(scope).flags.contains(NameFlags::SUBQUERY)
        || expr_contains_subquery(predicate))
}

struct UpdateTarget<'a> {
    target: TriggerTable,
    table: &'a PlanningTable,
    primary: Option<&'a PrimaryIndex>,
    cursors: WriteCursors,
}

impl UpdateTarget<'_> {
    fn load(
        &self,
        context: &mut Context<'_, '_, '_>,
        services: &mut impl ExprEmitServices,
        column: u16,
        dest: Register,
    ) -> DbResult<()> {
        let descriptor = self
            .table
            .columns
            .get(usize::from(column))
            .ok_or_else(|| internal("missing column in UPDATE row"))?;
        if self.table.integer_primary_key_column == Some(column)
            || descriptor.flags.contains(ColumnFlags::VIRTUAL)
        {
            return ExprEmitter::new(context, services).expr_code_get_column_of_table(
                self.target.id,
                self.cursors.data,
                i32::from(column),
                dest,
            );
        }
        let offset = if let Some(primary) = self.primary {
            primary
                .index
                .columns
                .iter()
                .position(|term| *term == IndexedColumn::Column(column))
                .ok_or_else(|| internal("column missing from UPDATE primary record"))?
        } else {
            storage_offset(&self.table.columns, self.table.non_virtual_columns, column)? - 1
        };
        let instruction = op(
            context,
            Opcode::Column,
            [Cursor(self.cursors.data), int(offset)?, Reg(dest)],
        )?;
        sqlite3_column_default(context, services, self.target, column, dest, instruction)
    }
}

/// The caller binds `scope` to the INSERT's excluded-row registers for this call.
pub(crate) struct UpsertUpdate<'a> {
    pub(crate) clause: &'a Upsert,
    pub(crate) scope: UpsertId,
}

pub(crate) struct UpdateInput {
    pub(crate) source: SrcList,
    pub(crate) changes: ExprList,
    pub(crate) predicate: Option<Expr>,
    pub(crate) order: ExprList,
    pub(crate) limit: Option<Expr>,
}

pub(crate) fn sqlite3_update<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    UpdateInput {
        mut source,
        mut changes,
        mut predicate,
        order,
        limit,
    }: UpdateInput,
    conflict: ConflictAction,
    upsert: Option<UpsertUpdate<'_>>,
    inherited: Option<&ReturningScope>,
) -> DbResult<()> {
    parse_status(context)?;
    // SQLITE_ENABLE_UPDATE_DELETE_LIMIT is not in the active profile.
    if !order.0.is_empty() || limit.is_some() {
        return Err(DbError::new(
            ResultCode::ERROR,
            "ORDER BY or LIMIT is not supported on UPDATE",
        ));
    }
    let from = source.0.len() > 1;
    if changes.0.is_empty() || (from && upsert.is_some()) {
        return Err(internal("invalid UPDATE assignment list or source"));
    }
    let target = src_list_lookup(context, &mut lowerer.0, &mut source)?;
    let (triggers, timing) = triggers_exist(
        context,
        target,
        TriggerOp::Update,
        Some(&changes),
        inherited,
    )?;
    if context.catalog_table(target.db, target.id)?.is_view() {
        lowerer.0.copy_view(context, target.db, target.id)?;
    }
    let mut table = context.catalog_table_owned(target.db, target.id)?;
    let instance = is_read_only(context, target, &table, &triggers)?;
    if instance.is_some() {
        table = context.catalog_table_owned(target.db, target.id)?;
    }
    let primary = primary_index(context, target, &table)?;
    let (base, cursors) = if let Some(upsert) = &upsert {
        (
            None,
            WriteCursors {
                data: upsert
                    .clause
                    .data_cursor
                    .ok_or_else(|| internal("UPSERT update has no data cursor"))?,
                first_index: upsert
                    .clause
                    .index_cursor
                    .ok_or_else(|| internal("UPSERT update has no index cursor"))?,
            },
        )
    } else {
        let base = context.alloc_cursors(width(table.indexes.len() + 1)?)?;
        let first_index = cursor_at(base, 1)?;
        (
            Some(base),
            WriteCursors {
                data: primary
                    .as_ref()
                    .map_or(Ok(base), |pk| cursor_at(first_index, pk.slot))?,
                first_index,
            },
        )
    };
    let mut update = UpdateTarget {
        target,
        table: &table,
        primary: primary.as_ref(),
        cursors,
    };
    source.0[0].cursor = Some(cursors.data);
    let scope = upsert.as_ref().map(|upsert| upsert.scope);
    let assigned = bind_assignments(
        context,
        &mut lowerer.0,
        &update,
        &mut source,
        &mut changes,
        scope,
    )?;
    source.0[0].col_used = if table.is_virtual { u64::MAX } else { 0 };
    let fk = fk_required(
        context,
        target,
        Some(&assigned.columns),
        assigned.changes_key(),
    )?;
    let indexes = update_indexes(context, &update, &assigned, fk, conflict)?;
    if !context.is_nested() {
        context.mark_count_changes();
    }
    context.begin_write_operation(target.db, !triggers.is_empty() || fk != FkRequirement::None)?;
    let saved_auth = table
        .is_view
        .then(|| auth_context_push(context.tail(), Some(Arc::from(table.name.as_ref()))));
    let result = (|| {
        if table.is_view && !from {
            materialize_view(
                context,
                lowerer,
                target.db,
                &table.name,
                predicate.as_ref(),
                (ExprList::default(), None),
                cursors.data,
            )?;
        }
        let subquery = if from {
            false
        } else {
            resolve_predicate(
                context,
                &mut lowerer.0,
                &mut source,
                predicate.as_mut(),
                scope,
            )?
        };
        if let Some(instance) = instance {
            return update_virtual_table(
                context,
                lowerer,
                &update,
                &mut source,
                (&mut changes, predicate.as_ref()),
                &assigned,
                (instance, conflict),
            );
        }
        let top_level = !context.is_nested() && context.active_trigger_id().is_none();
        let counter = if top_level
            && upsert.is_none()
            && context
                .connection()
                .flags
                .contains(ConnectionFlags::COUNT_ROWS)
            && context.with_parse(|parse| Ok(parse.returning.is_none()))?
        {
            let counter = context.alloc_registers(ONE)?;
            op(context, Opcode::Integer, [ZERO, Reg(counter), ZERO])?;
            Some(counter)
        } else {
            None
        };
        lower_update(
            context,
            lowerer,
            &mut update,
            base,
            &mut source,
            indexes,
            UpdateRows {
                changes: &changes,
                predicate: predicate.as_ref(),
                assigned: &assigned,
                triggers: &triggers,
                timing,
                fk,
                subquery,
                conflict,
                counter,
                inherited,
            },
        )?;
        if top_level && upsert.is_none() {
            sqlite3_autoincrement_end(context)?;
        }
        if let Some(counter) = counter {
            context.with_vdbe(|vdbe| code_change_count(vdbe, counter, b"rows updated"))?;
        }
        Ok(())
    })();
    if let Some(saved) = saved_auth {
        auth_context_pop(context.tail(), saved);
    }
    result
}

struct AffectedIndexes {
    records: Vec<Option<Register>>,
    replace: bool,
}

fn update_indexes(
    context: &mut Context<'_, '_, '_>,
    update: &UpdateTarget<'_>,
    assigned: &Assignments,
    fk: FkRequirement,
    conflict: ConflictAction,
) -> DbResult<AffectedIndexes> {
    let mut records = Vec::new();
    records.try_reserve_exact(update.table.indexes.len())?;
    let mut replace = conflict == ConflictAction::Replace
        || (conflict == ConflictAction::Default
            && assigned.changes_rowid
            && context
                .catalog_table(update.target.db, update.target.id)?
                .key_conflict
                == ConflictAction::Replace);
    for &id in &update.table.indexes {
        let index = context.catalog_index(update.target.db, id)?;
        let mut affected = assigned.changes_key()
            || fk == FkRequirement::CheckAfterRemovingOldRow
            || update.primary.is_some_and(|pk| pk.id == id)
            || index_where_clause_might_change(index, &assigned.columns, assigned.changes_rowid);
        if !affected {
            for i in 0..usize::from(index.key_columns) {
                if index_column_is_being_updated(
                    index,
                    i,
                    &assigned.columns,
                    assigned.changes_rowid,
                )? {
                    affected = true;
                    break;
                }
            }
        }
        if affected {
            replace |=
                conflict == ConflictAction::Default && index.on_error == ConflictAction::Replace;
            let registers = width(index.columns.len() + 1)?;
            records.push(Some(context.alloc_registers(registers)?));
        } else {
            records.push(None);
        }
    }
    Ok(AffectedIndexes { records, replace })
}

fn ephemeral_key(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    primary: &PrimaryIndex,
    fields_needed: usize,
) -> DbResult<Arc<KeyInfo>> {
    let key = context.catalog_index_key_info(target.db, primary.id)?;
    let KeyInfo::Index {
        encoding, fields, ..
    } = key.as_ref()
    else {
        return Err(internal("UPDATE primary key is not an index key"));
    };
    let prefix = fields
        .get(..usize::from(primary.index.key_columns))
        .ok_or_else(|| internal("missing UPDATE primary key metadata"))?;
    if fields_needed < prefix.len() {
        return Err(internal("invalid ephemeral UPDATE key width"));
    }
    let mut result = Vec::new();
    result.try_reserve_exact(fields_needed)?;
    for field in prefix {
        let collation = match &field.collation {
            KeyCollation::IntrinsicBinary => KeyCollation::IntrinsicBinary,
            KeyCollation::Named(name) => KeyCollation::Named(crate::delete::copy_bytes(name)?),
        };
        result.push(KeyField {
            collation,
            sort: field.sort,
        });
    }
    result.resize_with(fields_needed, || KeyField {
        collation: KeyCollation::IntrinsicBinary,
        sort: Default::default(),
    });
    Ok(Arc::new(KeyInfo::Index {
        encoding: *encoding,
        key_fields: primary.index.key_columns,
        fields: result,
    }))
}

#[derive(Clone, Copy)]
enum OldKey {
    Rowid(Register),
    Primary(Register, u16),
}

impl OldKey {
    fn seek(
        self,
        context: &mut Context<'_, '_, '_>,
        cursor: CursorId,
        skip: Label,
    ) -> DbResult<()> {
        let skip = Operand::Label(skip);
        match self {
            Self::Rowid(reg) => {
                op(context, Opcode::NotExists, [Cursor(cursor), skip, Reg(reg)])?;
            }
            Self::Primary(reg, count) => {
                emit(
                    context,
                    Opcode::NotFound,
                    [Cursor(cursor), skip, Reg(reg)],
                    P4::Int32(i32::from(count)),
                    0,
                )?;
            }
        }
        Ok(())
    }

    fn register(self) -> Register {
        match self {
            Self::Rowid(reg) | Self::Primary(reg, _) => reg,
        }
    }
}

fn load_primary_key(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    update: &UpdateTarget<'_>,
    first: Register,
) -> DbResult<()> {
    let pk = update
        .primary
        .ok_or_else(|| internal("missing UPDATE primary key"))?;
    for (offset, &column) in pk.key()?.iter().enumerate() {
        update.load(
            context,
            services,
            key_column(column)?,
            register_at(first, offset)?,
        )?;
    }
    Ok(())
}

fn read_rowid(context: &mut Context<'_, '_, '_>, cursor: CursorId, reg: Register) -> DbResult<()> {
    op(context, Opcode::Rowid, [Cursor(cursor), Reg(reg), ZERO]).map(|_| ())
}

fn read_ephemeral(
    context: &mut Context<'_, '_, '_>,
    cursor: CursorId,
    offset: usize,
    reg: Register,
) -> DbResult<()> {
    op(
        context,
        Opcode::Column,
        [Cursor(cursor), int(offset)?, Reg(reg)],
    )
    .map(|_| ())
}

fn begin_scan<S: SelectEmitServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    source: &mut SrcList,
    predicate: Option<&Expr>,
    flags: WhereFlags,
    auxiliary: WhereAuxiliary,
) -> DbResult<crate::whereint::WhereInfo> {
    where_begin(
        context,
        lowerer,
        WhereBegin {
            source,
            predicate,
            order_by: None,
            result: None,
            select: None,
            options: WherePlanOptions {
                select: None,
                flags,
                auxiliary,
            },
        },
    )
}

#[derive(Clone, Copy)]
struct PendingRows {
    cursor: CursorId,
    value_offset: usize,
}

struct UpdateRows<'a> {
    changes: &'a ExprList,
    predicate: Option<&'a Expr>,
    assigned: &'a Assignments,
    triggers: &'a [RowTrigger],
    timing: TriggerTiming,
    fk: FkRequirement,
    subquery: bool,
    conflict: ConflictAction,
    counter: Option<Register>,
    inherited: Option<&'a ReturningScope>,
}

fn lower_update<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    update: &mut UpdateTarget<'_>,
    base: Option<CursorId>,
    source: &mut SrcList,
    indexes: AffectedIndexes,
    rows: UpdateRows<'_>,
) -> DbResult<()> {
    let UpdateRows {
        changes,
        predicate,
        assigned,
        triggers,
        fk,
        subquery,
        ..
    } = rows;
    let from = source.0.len() > 1;
    let has_fk = fk != FkRequirement::None;
    let table = update.table;
    let columns = table.columns.len();
    let record = context.alloc_registers(ONE)?;
    let needs_old = assigned.changes_primary_key || !triggers.is_empty() || has_fk;
    let old = context.alloc_registers(width(if needs_old { columns + 1 } else { 1 })?)?;
    // Keep OLD and NEW contiguous for OP_Program, with the key before each row.
    let new = if needs_old || assigned.changes_key() {
        context.alloc_registers(width(columns + 1)?)?
    } else {
        context.alloc_registers(width(columns)?)?;
        old
    };
    let pk_len = update.primary.map_or(0, |pk| pk.index.key_columns);
    let key = if pk_len == 0 {
        OldKey::Rowid(old)
    } else {
        OldKey::Primary(
            context.alloc_registers(width(usize::from(pk_len))?)?,
            pk_len,
        )
    };
    let done = label(context)?;
    let value_offset = if table.is_view {
        columns
    } else {
        usize::from(pk_len)
    };
    let mut scan = None;
    let mut opened = [None; 2];
    let mut finish_seek = false;
    let mut loop_top = None;
    let mut skip = done;

    let (mode, key, pending) = if let Some(base) = base {
        let cursor = context.alloc_cursors(ONE)?;
        let empty = if pk_len == 0 && !from {
            let empty = context.alloc_registers(ONE)?;
            op(context, Opcode::Null, [ZERO, Reg(empty), ZERO])?;
            op(context, Opcode::Null, [ZERO, Reg(old), ZERO])?;
            Some(empty)
        } else {
            if pk_len != 0 && !from {
                let first = key.register();
                let last = register_at(first, usize::from(pk_len) - 1)?;
                op(context, Opcode::Null, [ZERO, Reg(first), Reg(last)])?;
            } else if pk_len == 0 {
                op(context, Opcode::Null, [ZERO, Reg(old), ZERO])?;
            }
            None
        };
        let fields = if from {
            value_offset + changes.0.len()
        } else {
            usize::from(pk_len)
        };
        let info = update
            .primary
            .map(|pk| ephemeral_key(context, update.target, pk, fields))
            .transpose()?;
        let open = emit(
            context,
            Opcode::OpenEphemeral,
            [Cursor(cursor), int(fields)?, empty.map_or(ZERO, Reg)],
            info.map_or(P4::None, P4::KeyInfo),
            0,
        )?;
        let mut mode = OnePass::Off;
        let mut key = key;
        if from {
            let values = lowerer.0.with_ast_copy(|copy| {
                copy.expr_list_dup_with_materializations(changes, context.select_materializations())
            })?;
            update_from_select(context, lowerer, cursor, update, source, predicate, values)?;
            multi_write(context)?;
            if table.is_view {
                update.cursors.data = cursor;
            }
        } else {
            let mut flags = WhereFlags::ONEPASS_DESIRED;
            if !context.is_nested()
                && triggers.is_empty()
                && !has_fk
                && !assigned.changes_key()
                && !indexes.replace
                && !subquery
            {
                flags.insert(WhereFlags::ONEPASS_MULTIROW);
            }
            let info = begin_scan(
                context,
                lowerer,
                source,
                predicate,
                flags,
                WhereAuxiliary::IndexCursor(update.cursors.first_index),
            )?;
            (mode, opened) = where_ok_one_pass(&info);
            finish_seek = where_uses_deferred_seek(&info);
            if mode != OnePass::Single {
                multi_write(context)?;
                if mode == OnePass::Multiple {
                    if let Some(index) = opened[1].filter(|&idx| idx != update.cursors.data) {
                        let slot = index
                            .0
                            .checked_sub(update.cursors.first_index.0)
                            .and_then(|n| indexes.records.get(n as usize))
                            .ok_or_else(|| internal("WHERE UPDATE cursor is not a target index"))?;
                        if slot.is_some() {
                            // A growing index key could otherwise be visited repeatedly.
                            mode = OnePass::Off;
                        }
                    }
                }
            }
            if let Some(pk) = update.primary {
                let first = key.register();
                load_primary_key(context, &mut lowerer.0, update, first)?;
                if mode == OnePass::Off {
                    let packed = context.alloc_registers(ONE)?;
                    emit(
                        context,
                        Opcode::MakeRecord,
                        [Reg(first), Int(i32::from(pk_len)), Reg(packed)],
                        column_affinity_prefix(table, pk.key()?)?,
                        0,
                    )?;
                    emit(
                        context,
                        Opcode::IdxInsert,
                        [Cursor(cursor), Reg(packed), Reg(first)],
                        P4::Int32(i32::from(pk_len)),
                        0,
                    )?;
                    key = OldKey::Primary(packed, 0);
                }
            } else {
                read_rowid(context, update.cursors.data, old)?;
                if mode == OnePass::Off {
                    let empty = empty.ok_or_else(|| internal("missing empty UPDATE record"))?;
                    op(
                        context,
                        Opcode::Insert,
                        [Cursor(cursor), Reg(empty), Reg(old)],
                    )?;
                }
            }
            if mode != OnePass::Off {
                context.with_vdbe(|vdbe| vdbe.code().change_to_noop(open))?;
            }
            if mode == OnePass::Multiple {
                scan = Some(info);
            } else {
                where_end(context, lowerer, source, info)?;
            }
        }

        if !table.is_view {
            let mut to_open = Vec::new();
            to_open.try_reserve_exact(indexes.records.len() + 1)?;
            to_open.push(true);
            to_open.extend(
                indexes
                    .records
                    .iter()
                    .map(|reg| indexes.replace || reg.is_some()),
            );
            if mode != OnePass::Off {
                for cursor in opened.into_iter().flatten() {
                    let slot = cursor
                        .0
                        .checked_sub(base.0)
                        .and_then(|n| to_open.get_mut(n as usize))
                        .ok_or_else(|| {
                            internal("WHERE UPDATE cursor outside write cursor range")
                        })?;
                    *slot = false;
                }
            }
            let once = (mode == OnePass::Multiple && to_open.iter().any(|&open| open))
                .then(|| op(context, Opcode::Once, [ZERO; 3]))
                .transpose()?;
            sqlite3_open_table_and_indices(
                context,
                update.target.db,
                table,
                Opcode::OpenWrite,
                0,
                Some(base),
                Some(&to_open),
            )?;
            if let Some(once) = once {
                context.with_vdbe(|vdbe| vdbe.code().jump_here_or_pop(once))?;
            }
        }

        if mode == OnePass::Off {
            skip = label(context)?;
            op(
                context,
                Opcode::Rewind,
                [Cursor(cursor), Operand::Label(done), ZERO],
            )?;
            loop_top = Some((cursor, context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?));
            match key {
                OldKey::Rowid(reg) => read_rowid(context, cursor, reg)?,
                OldKey::Primary(reg, count) if from => {
                    for i in 0..usize::from(count) {
                        read_ephemeral(context, cursor, i, register_at(reg, i)?)?;
                    }
                }
                OldKey::Primary(reg, _) => {
                    op(context, Opcode::RowData, [Cursor(cursor), Reg(reg), ZERO])?;
                }
            }
            // UPDATE FROM places a view's column values in the work table.
            // A plain view UPDATE stores only rowids and must seek its snapshot.
            if !table.is_view || !from {
                key.seek(context, update.cursors.data, skip)?;
            }
            finish_seek = false;
        } else {
            if mode == OnePass::Multiple {
                skip = label(context)?;
            }
            op(
                context,
                Opcode::IsNull,
                [Reg(key.register()), Operand::Label(done), ZERO],
            )?;
            if !table.is_view && !opened.contains(&Some(update.cursors.data)) {
                key.seek(context, update.cursors.data, done)?;
            }
        }
        (
            mode,
            key,
            from.then_some(PendingRows {
                cursor,
                value_offset,
            }),
        )
    } else {
        if let Some(predicate) = predicate {
            ExprEmitter::new(context, &mut lowerer.0).expr_if_false(
                predicate,
                Operand::Label(done),
                true,
            )?;
        }
        if pk_len == 0 {
            read_rowid(context, update.cursors.data, old)?;
        } else {
            load_primary_key(context, &mut lowerer.0, update, key.register())?;
        }
        (OnePass::Single, key, None)
    };

    write_update_row(
        context,
        lowerer,
        update,
        &rows,
        &indexes.records,
        UpdateRow {
            key,
            old,
            new,
            record,
            pending,
            mode,
            finish_seek,
            skip,
        },
    )?;
    if let Some(scan) = scan {
        context.resolve_label(skip)?;
        where_end(context, lowerer, source, scan)?;
    } else if let Some((cursor, top)) = loop_top {
        context.resolve_label(skip)?;
        op(context, Opcode::Next, [Cursor(cursor), Address(top), ZERO])?;
    }
    context.resolve_label(done)
}

struct UpdateRow {
    key: OldKey,
    old: Register,
    new: Register,
    record: Register,
    pending: Option<PendingRows>,
    mode: OnePass,
    finish_seek: bool,
    skip: Label,
}

fn write_update_row<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    update: &UpdateTarget<'_>,
    rows: &UpdateRows<'_>,
    indexes: &[Option<Register>],
    UpdateRow {
        key,
        old,
        new,
        record,
        pending,
        mode,
        finish_seek,
        skip,
    }: UpdateRow,
) -> DbResult<()> {
    let UpdateRows {
        changes,
        assigned,
        triggers,
        timing,
        fk,
        conflict,
        counter,
        inherited,
        ..
    } = *rows;
    let table = update.table;
    let target = update.target;
    let row_triggers = RowTriggers {
        triggers,
        table: target,
        changes: Some(changes),
    };
    let data = update.cursors.data;
    let has_fk = fk != FkRequirement::None;
    let changes_key = assigned.changes_key();
    let before = timing.contains(TriggerTiming::BEFORE);
    let generated = table.flags.intersects(TableFlags::HAS_GENERATED);
    let first = register_at(new, 1)?;
    let skip_operand = Operand::Label(skip);
    let call = RowTriggerCall {
        row: old,
        conflict,
        ignore: skip_operand,
    };

    let evaluate = |context: &mut Context<'_, '_, '_>, services: &mut S, pos: usize, reg| {
        let change = changes
            .0
            .get(pos)
            .ok_or_else(|| internal("missing UPDATE assignment"))?;
        if let Some(pending) = pending {
            read_ephemeral(context, pending.cursor, pending.value_offset + pos, reg)
        } else {
            ExprEmitter::new(context, services).expr_code(Some(&change.expr), reg)
        }
    };
    if let Some(pos) = assigned.rowid_rhs.filter(|_| assigned.changes_rowid) {
        evaluate(context, &mut lowerer.0, pos, new)?;
        op(context, Opcode::MustBeInt, [Reg(new), ZERO, ZERO])?;
        may_abort(context)?;
    }

    let column_register = |base, col| {
        register_at(
            base,
            storage_offset(&table.columns, table.non_virtual_columns, col)?,
        )
    };
    if assigned.changes_primary_key || !triggers.is_empty() || has_fk {
        let mut mask = if has_fk {
            fk_oldmask(context, target)?
        } else {
            0
        };
        mask |= trigger_colmask(
            context,
            lowerer,
            row_triggers,
            TriggerTiming::BEFORE.union(TriggerTiming::AFTER),
            conflict,
            false,
            inherited,
        )?;
        for (i, column) in table.columns.iter().enumerate() {
            let reg = column_register(old, i as u16)?;
            if mask == u32::MAX
                || (i < 32 && mask & (1 << i) != 0)
                || column.flags.contains(ColumnFlags::PRIMARY_KEY)
            {
                update.load(context, &mut lowerer.0, i as u16, reg)?;
            } else {
                op(context, Opcode::Null, [ZERO, Reg(reg), ZERO])?;
            }
        }
    }
    if !assigned.changes_rowid && table.has_rowid() && new != old {
        op(context, Opcode::Copy, [Reg(old), Reg(new), ZERO])?;
    }

    let mut new_mask = if before {
        trigger_colmask(
            context,
            lowerer,
            row_triggers,
            TriggerTiming::BEFORE,
            conflict,
            true,
            inherited,
        )?
    } else {
        0
    };
    if generated
        && table.columns.iter().enumerate().any(|(i, column)| {
            column.flags.intersects(ColumnFlags::GENERATED) && new_mask & (1 << i.min(31)) != 0
        })
    {
        new_mask = u32::MAX;
    }
    for (i, column) in table.columns.iter().enumerate() {
        let col = i as u16;
        let reg = column_register(new, col)?;
        if table.integer_primary_key_column == Some(col) {
            op(context, Opcode::Null, [ZERO, Reg(reg), ZERO])?;
        } else if !column.flags.intersects(ColumnFlags::GENERATED) {
            if let Some(pos) = assigned.columns[i] {
                evaluate(context, &mut lowerer.0, pos, reg)?;
            } else if !before || i > 31 || new_mask & (1 << i) != 0 {
                update.load(context, &mut lowerer.0, col, reg)?;
            } else {
                op(context, Opcode::Null, [ZERO, Reg(reg), ZERO])?;
            }
        }
    }
    if generated {
        sqlite3_compute_generated_columns(context, lowerer, target, table, first)?;
    }
    if before {
        sqlite3_table_affinity(context, target, table, Some(first))?;
        code_row_trigger(
            context,
            lowerer,
            row_triggers,
            TriggerOp::Update,
            TriggerTiming::BEFORE,
            call,
            inherited,
        )?;
        if !table.is_view {
            key.seek(context, data, skip)?;
            // Preserve SET results; only unchanged columns can take values from
            // a write performed by the BEFORE trigger on the same row.
            for (i, column) in table.columns.iter().enumerate() {
                if assigned.columns[i].is_none()
                    && table.integer_primary_key_column != Some(i as u16)
                    && !column.flags.intersects(ColumnFlags::GENERATED)
                {
                    update.load(
                        context,
                        &mut lowerer.0,
                        i as u16,
                        column_register(new, i as u16)?,
                    )?;
                }
            }
            if generated {
                sqlite3_compute_generated_columns(context, lowerer, target, table, first)?;
            }
        }
    }

    if !table.is_view {
        let row = RowWrite {
            target,
            table,
            cursors: update.cursors,
            new,
            indexes,
            record: Some(record),
        };
        let map = Some(assigned.columns.as_slice());
        let replace = sqlite3_generate_constraint_checks(
            context,
            lowerer,
            ConstraintCheck {
                row,
                old: Some(old),
                changes: map,
                changes_key,
                conflict,
                ignore: skip,
                upsert: &[],
                source: None,
                inherited,
            },
        )?;
        if replace || changes_key {
            key.seek(context, data, skip)?;
        }
        if has_fk {
            fk_check(context, lowerer, target, FkRow::Old(old), map, changes_key)?;
        }
        generate_row_index_delete(
            context,
            &mut lowerer.0,
            target,
            data,
            update.cursors.first_index,
            Some(indexes),
            None,
        )?;
        if finish_seek && !before && !replace && !changes_key {
            op(context, Opcode::FinishSeek, [Cursor(data), ZERO, ZERO])?;
        }
        let delete = changes_key || fk == FkRequirement::CheckAfterRemovingOldRow;
        let flags = OPFLAG_ISUPDATE | if delete { 0 } else { OPFLAG_ISNOOP };
        let save = if mode == OnePass::Multiple {
            OPFLAG_SAVEPOSITION
        } else {
            0
        };
        let hook = if context.is_nested() {
            P4::None
        } else {
            P4::Table(target.id)
        };
        emit(
            context,
            Opcode::Delete,
            [Cursor(data), Int(i32::from(flags)), Reg(new)],
            hook,
            u16::from(save),
        )?;
        if has_fk {
            fk_check(context, lowerer, target, FkRow::New(new), map, changes_key)?;
        }
        sqlite3_complete_insertion(context, row, OPFLAG_ISUPDATE | save, false, false)?;
        if has_fk {
            fk_actions(
                context,
                lowerer,
                target,
                Some(changes),
                old,
                (map, changes_key),
                inherited,
            )?;
        }
    }
    if let Some(counter) = counter {
        op(context, Opcode::AddImm, [Reg(counter), Int(1), ZERO])?;
    }
    if timing.contains(TriggerTiming::AFTER) {
        code_row_trigger(
            context,
            lowerer,
            row_triggers,
            TriggerOp::Update,
            TriggerTiming::AFTER,
            call,
            inherited,
        )?;
    }
    Ok(())
}

fn update_virtual_table<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    update: &UpdateTarget<'_>,
    source: &mut SrcList,
    (changes, predicate): (&mut ExprList, Option<&Expr>),
    assigned: &Assignments,
    (instance, conflict): (VirtualTableId, ConflictAction),
) -> DbResult<()> {
    let data = update.cursors.data;
    let n_arg = update.table.columns.len() + 2;
    let first = context.alloc_registers(width(n_arg)?)?;
    let new_key = register_at(first, 1)?;
    let ephemeral = context.alloc_cursors(ONE)?;
    let open = op(
        context,
        Opcode::OpenEphemeral,
        [Cursor(ephemeral), int(n_arg)?, ZERO],
    )?;
    let primary_col = update.primary.map(virtual_primary_column).transpose()?;
    if primary_col.is_some_and(|col| usize::from(col) >= assigned.columns.len()) {
        return Err(internal(
            "virtual table primary key refers to a missing column",
        ));
    }
    let scan = if source.0.len() > 1 {
        let values = lowerer.0.with_ast_copy(|copy| {
            let mut values = ExprList::default();
            let key_assignment =
                primary_col.map_or(assigned.rowid_rhs, |c| assigned.columns[c as usize]);
            let new_key = match key_assignment {
                Some(pos) => copy.duplicate_update_from_assignment(changes, pos)?,
                None => expr_row_column(primary_col)?,
            };
            expr_list_append(&mut values, new_key)?;
            for (i, pos) in assigned.columns.iter().enumerate() {
                let expr = match *pos {
                    Some(pos) => copy.duplicate_update_from_assignment(changes, pos)?,
                    None => {
                        let mut expr = expr_row_column(Some(i as u16))?;
                        expr.op2 = OPFLAG_NOCHNG;
                        expr
                    }
                };
                expr_list_append(&mut values, expr)?;
            }
            Ok(values)
        })?;
        update_from_select(
            context,
            lowerer,
            ephemeral,
            update,
            source,
            predicate,
            values,
        )?;
        multi_write(context)?;
        None
    } else {
        let assignment = |pos: usize| {
            changes
                .0
                .get(pos)
                .map(|item| &item.expr)
                .ok_or_else(|| internal("missing virtual table UPDATE assignment"))
        };
        let scan = begin_scan(
            context,
            lowerer,
            source,
            predicate,
            WhereFlags::ONEPASS_DESIRED,
            WhereAuxiliary::None,
        )?;
        for (i, pos) in assigned.columns.iter().enumerate() {
            let dest = register_at(first, i + 2)?;
            if let Some(pos) = *pos {
                ExprEmitter::new(context, &mut lowerer.0)
                    .expr_code(Some(assignment(pos)?), dest)?;
            } else {
                emit(
                    context,
                    Opcode::VColumn,
                    [Cursor(data), int(i)?, Reg(dest)],
                    P4::None,
                    u16::from(OPFLAG_NOCHNG),
                )?;
            }
        }
        if let Some(col) = primary_col {
            op(
                context,
                Opcode::VColumn,
                [Cursor(data), Int(i32::from(col)), Reg(first)],
            )?;
            op(
                context,
                Opcode::SCopy,
                [
                    Reg(register_at(first, usize::from(col) + 2)?),
                    Reg(new_key),
                    ZERO,
                ],
            )?;
        } else {
            read_rowid(context, data, first)?;
            if let Some(pos) = assigned.rowid_rhs {
                ExprEmitter::new(context, &mut lowerer.0)
                    .expr_code(Some(assignment(pos)?), new_key)?;
            } else {
                read_rowid(context, data, new_key)?;
            }
        }
        match scan.one_pass {
            OnePass::Single => {
                context.with_vdbe(|vdbe| vdbe.code().change_to_noop(open))?;
                op(context, Opcode::Close, [Cursor(data), ZERO, ZERO])?;
                Some(scan)
            }
            OnePass::Off => {
                multi_write(context)?;
                let record = context.alloc_registers(ONE)?;
                let rowid = context.alloc_registers(ONE)?;
                op(
                    context,
                    Opcode::MakeRecord,
                    [Reg(first), int(n_arg)?, Reg(record)],
                )?;
                op(
                    context,
                    Opcode::NewRowid,
                    [Cursor(ephemeral), Reg(rowid), ZERO],
                )?;
                op(
                    context,
                    Opcode::Insert,
                    [Cursor(ephemeral), Reg(record), Reg(rowid)],
                )?;
                where_end(context, lowerer, source, scan)?;
                None
            }
            OnePass::Multiple => {
                return Err(internal(
                    "virtual table UPDATE cannot use multi-row one-pass",
                ))
            }
        }
    };

    let sweep = if scan.is_none() {
        let done = label(context)?;
        op(
            context,
            Opcode::Rewind,
            [Cursor(ephemeral), Operand::Label(done), ZERO],
        )?;
        let top = context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?;
        for i in 0..n_arg {
            read_ephemeral(context, ephemeral, i, register_at(first, i)?)?;
        }
        Some((top, done))
    } else {
        None
    };
    context.register_vtab_write(update.target.db, update.target.id)?;
    let conflict = if conflict == ConflictAction::Default {
        ConflictAction::Abort
    } else {
        conflict
    };
    emit(
        context,
        Opcode::VUpdate,
        [ZERO, int(n_arg)?, Reg(first)],
        P4::VirtualTable(instance),
        conflict as u16,
    )?;
    may_abort(context)?;
    if let Some((top, done)) = sweep {
        op(
            context,
            Opcode::Next,
            [Cursor(ephemeral), Address(top), ZERO],
        )?;
        context.resolve_label(done)?;
        op(context, Opcode::Close, [Cursor(ephemeral), ZERO, ZERO])?;
    } else if let Some(scan) = scan {
        where_end(context, lowerer, source, scan)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{DbId, ExprFlags, IndexKind, Value};
    use syntax::parse::{TK_INTEGER, TK_NULL};
    use vm::Program;

    use crate::build::catalog::column_set_expr;
    use crate::delete::tests::{column, compile, target, Host, INDEX, PARENT};
    use crate::expr::ast_affinity::{expr, expr_int32};
    use crate::fkey::tests::unique_index;
    use crate::upsert::upsert_new;

    fn set(assignments: &[(&[u8], i32)]) -> ExprList {
        let mut list = ExprList::default();
        for &(name, value) in assignments {
            expr_list_append(&mut list, expr_int32(value).unwrap()).unwrap();
            list.0.last_mut().unwrap().name = Some(name.into());
        }
        list
    }

    fn update(
        host: &mut Host,
        source: SrcList,
        assignments: ExprList,
        predicate: Option<Expr>,
        conflict: ConflictAction,
    ) -> DbResult<Arc<Program>> {
        compile(host, |ctx, lowerer| {
            sqlite3_update(
                ctx,
                lowerer,
                UpdateInput {
                    source,
                    changes: assignments,
                    predicate,
                    order: ExprList::default(),
                    limit: None,
                },
                conflict,
                None,
                None,
            )
        })
    }

    fn schema() -> Host {
        let mut host = Host::new();
        host.parent.columns = vec![
            column(b"a", Affinity::Integer),
            column(b"b", Affinity::Integer),
            column(b"c", Affinity::Real),
        ];
        host.parent.non_virtual_columns = 3;
        host
    }

    #[test]
    fn last_assignment_wins_and_column_reads_attach_defaults() {
        let mut host = schema();
        let literal = expr(ExprOp::Token(TK_INTEGER), Some(b"9007199254740993")).unwrap();
        column_set_expr(&mut host.parent, 1, literal).unwrap();
        let program = update(
            &mut host,
            target(b"p"),
            set(&[(b"A", 91), (b"a", 92)]),
            None,
            ConflictAction::Default,
        )
        .unwrap();
        let ops = program.instructions();
        assert!(ops
            .iter()
            .any(|op| op.opcode == Opcode::Integer && op.p1 == Int(92)));
        assert!(!ops
            .iter()
            .any(|op| op.opcode == Opcode::Integer && op.p1 == Int(91)));
        let default = ops
            .iter()
            .find(|op| op.opcode == Opcode::Column && op.p2 == Int(1))
            .unwrap();
        assert!(matches!(&default.p4, P4::Value(value)
            if **value == Value::Integer(9_007_199_254_740_993)));
        assert!(ops.windows(2).any(|pair| {
            pair[0].opcode == Opcode::Column
                && pair[0].p2 == Int(2)
                && pair[1].opcode == Opcode::RealAffinity
                && pair[1].p1 == pair[0].p3
        }));
        assert!(!ops.iter().any(|op| op.opcode == Opcode::OpenEphemeral));
    }

    #[test]
    fn scanning_an_index_updated_by_set_snapshots_rows_first() {
        let mut host = schema();
        host.parent.indexes.push(INDEX);
        host.index = Some(unique_index());
        host.schema
            .indexes
            .insert(b"u".as_slice().into(), Some(INDEX))
            .unwrap();
        let mut source = target(b"p");
        source.0[0].arguments = core::sqliteint::SourceArguments::IndexedBy {
            name: b"u".as_slice().into(),
            index: None,
        };
        let program = update(
            &mut host,
            source,
            set(&[(b"a", 2)]),
            None,
            ConflictAction::Ignore,
        )
        .unwrap();
        let ops = program.instructions();
        let open = ops
            .iter()
            .find(|op| op.opcode == Opcode::OpenEphemeral)
            .unwrap();
        assert_eq!(open.p2, ZERO);
        let snapshot = ops
            .iter()
            .position(|op| op.opcode == Opcode::Insert && op.p1 == open.p1)
            .unwrap();
        let seek = ops
            .iter()
            .position(|op| op.opcode == Opcode::NotExists)
            .unwrap();
        let mutate = ops
            .iter()
            .position(|op| op.opcode == Opcode::IdxDelete)
            .unwrap();
        assert!(snapshot < seek && seek < mutate);
        assert!(ops
            .iter()
            .any(|op| op.opcode == Opcode::Next && op.p1 == open.p1));
    }

    #[test]
    fn changed_without_rowid_primary_key_uses_a_composite_snapshot() {
        let mut host = schema();
        host.parent.flags.insert(TableFlags::WITHOUT_ROWID);
        for col in &mut host.parent.columns[..2] {
            col.flags.insert(ColumnFlags::PRIMARY_KEY);
        }
        host.parent.indexes.push(INDEX);
        let mut index = unique_index();
        index.kind = IndexKind::PrimaryKey;
        index.root = host.parent.root;
        index.columns[2] = IndexedColumn::Column(2);
        host.index = Some(index);
        let program = update(
            &mut host,
            target(b"p"),
            set(&[(b"b", 12)]),
            None,
            ConflictAction::Abort,
        )
        .unwrap();
        let ops = program.instructions();
        let open = ops
            .iter()
            .find(|op| op.opcode == Opcode::OpenEphemeral)
            .unwrap();
        assert_eq!(open.p2, Int(2));
        assert!(matches!(open.p4, P4::KeyInfo(ref key)
            if matches!(key.as_ref(), KeyInfo::Index { key_fields: 2, fields, .. } if fields.len() == 2)));
        assert!(ops.windows(2).any(|pair| {
            pair[0].opcode == Opcode::RowData
                && pair[0].p1 == open.p1
                && pair[1].opcode == Opcode::NotFound
                && pair[1].p3 == pair[0].p2
                && matches!(pair[1].p4, P4::Int32(0))
        }));
        assert!(ops
            .iter()
            .any(|op| op.opcode == Opcode::Delete && op.p2 == Int(i32::from(OPFLAG_ISUPDATE))));
    }

    #[test]
    fn rowid_changes_require_integer_keys_and_count_successful_rows() {
        let mut host = schema();
        host.parent.integer_primary_key_column = Some(0);
        host.flags.insert(ConnectionFlags::COUNT_ROWS);
        let program = update(
            &mut host,
            target(b"p"),
            set(&[(b"a", 3), (b"_rowid_", 4)]),
            None,
            ConflictAction::Default,
        )
        .unwrap();
        let ops = program.instructions();
        let check = ops
            .iter()
            .find(|op| op.opcode == Opcode::MustBeInt)
            .unwrap();
        assert!(ops
            .iter()
            .any(|op| op.opcode == Opcode::Integer && op.p1 == Int(4) && op.p2 == check.p1));
        assert!(!ops
            .iter()
            .any(|op| op.opcode == Opcode::Integer && op.p1 == Int(3)));
        let delete = ops
            .iter()
            .position(|op| op.opcode == Opcode::Delete)
            .unwrap();
        let write = ops
            .iter()
            .rposition(|op| op.opcode == Opcode::Insert)
            .unwrap();
        let counted = ops
            .iter()
            .position(|op| op.opcode == Opcode::AddImm)
            .unwrap();
        assert_eq!(ops[delete].p3, check.p1);
        assert_eq!(ops[write].p3, check.p1);
        assert!(delete < write && write < counted);
    }

    #[test]
    fn generated_and_unknown_columns_cannot_be_assigned() {
        let mut host = schema();
        host.parent.columns[1].flags.insert(ColumnFlags::STORED);
        host.parent.flags.insert(TableFlags::HAS_STORED);
        for (name, message) in [
            (&b"b"[..], "cannot UPDATE generated column \"b\""),
            (&b"does_not_exist"[..], "no such column: does_not_exist"),
        ] {
            let error = update(
                &mut host,
                target(b"p"),
                set(&[(name, 1)]),
                None,
                ConflictAction::Default,
            )
            .err()
            .unwrap();
            assert_eq!(error, DbError::new(ResultCode::ERROR, message));
        }
    }

    #[test]
    fn expression_and_partial_indexes_consider_independent_dependencies() {
        let column_ref = |col| {
            let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
            expr.column_or_variable = col;
            expr.flags.insert(ExprFlags::LEAF);
            expr
        };
        let mut index = unique_index();
        index.columns[0] = IndexedColumn::Expression;
        expr_list_append(&mut index.expressions, column_ref(1)).unwrap();
        index.predicate = Some(column_ref(-1));
        assert!(!index_column_is_being_updated(&index, 0, &[Some(0), None], true).unwrap());
        assert!(index_column_is_being_updated(&index, 0, &[None, Some(0)], false).unwrap());
        assert!(!index_where_clause_might_change(
            &index,
            &[None, Some(0)],
            false
        ));
        assert!(index_where_clause_might_change(&index, &[None, None], true));
    }

    #[test]
    fn update_from_projects_target_identity_before_set_values() {
        let mut host = schema();
        compile(&mut host, |context, _| {
            let mut table = context.catalog_table_owned(DbId::MAIN, PARENT)?;
            let mut index = unique_index();
            index.columns.swap(0, 1);
            let primary = PrimaryIndex {
                index,
                id: INDEX,
                slot: 0,
            };
            for (pk, view, expected, kind) in [
                (None, false, &[0][..], SelectDestKind::UpdateFrom),
                (
                    Some(&primary),
                    false,
                    &[2, 1][..],
                    SelectDestKind::UpdateFrom,
                ),
                (None, true, &[1, 2, 3][..], SelectDestKind::Table),
            ] {
                table.is_view = view;
                let mut sources = target(b"p");
                sources.0.extend(target(b"child").0);
                sources.0[0].cursor = Some(CursorId(99));
                sources.0[0].table = Some(PARENT);
                let (projection, dest) =
                    update_from_projection(&table, pk, &mut sources, set(&[(b"a", 6)]))?;
                assert_eq!(dest, kind);
                assert_eq!(sources.0[0].cursor, None);
                assert_eq!(sources.0[0].table, None);
                assert_eq!(projection.0.len(), expected.len() + 1);
                for (field, &reference) in projection.0.iter().zip(expected) {
                    assert_eq!(field.expr.op, ExprOp::Token(TK_ROW));
                    assert_eq!(field.expr.column_or_variable, reference);
                }
                assert_eq!(
                    projection.0.last().unwrap().expr.op,
                    ExprOp::Token(TK_INTEGER)
                );
                assert!(projection.0.last().unwrap().name.is_none());
            }
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn generated_dependencies_propagate_in_reverse_declaration_order() {
        let mut host = schema();
        let generated_ref = |col| {
            let mut expr = Expr::new(ExprOp::Column, ExprOrigin::Offset(0));
            expr.column_or_variable = col;
            expr
        };
        host.parent.flags.insert(TableFlags::HAS_STORED);
        for i in [1, 2] {
            host.parent.columns[i].flags.insert(ColumnFlags::STORED);
        }
        column_set_expr(&mut host.parent, 1, generated_ref(2)).unwrap();
        column_set_expr(&mut host.parent, 2, generated_ref(0)).unwrap();
        compile(&mut host, |context, lowerer| {
            let mut source = target(b"p");
            let target = src_list_lookup(context, &mut lowerer.0, &mut source)?;
            let table = context.catalog_table_owned(DbId::MAIN, PARENT)?;
            let update = UpdateTarget {
                target,
                table: &table,
                primary: None,
                cursors: WriteCursors {
                    data: CursorId(0),
                    first_index: CursorId(1),
                },
            };
            let assignments = bind_assignments(
                context,
                &mut lowerer.0,
                &update,
                &mut source,
                &mut set(&[(b"a", 6)]),
                None,
            )?;
            assert!(assignments.columns.iter().all(Option::is_some));
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn upsert_reuses_the_insert_cursor_and_null_where_skips_the_write() {
        let mut host = schema();
        let program = compile(&mut host, |context, lowerer| {
            let table = context.catalog_table_owned(DbId::MAIN, PARENT)?;
            let cursors = sqlite3_open_table_and_indices(
                context,
                DbId::MAIN,
                &table,
                Opcode::OpenWrite,
                0,
                None,
                None,
            )?
            .unwrap();
            let mut clause = upsert_new(None, None, None, None);
            clause.data_cursor = Some(cursors.data);
            clause.index_cursor = Some(cursors.first_index);
            sqlite3_update(
                context,
                lowerer,
                UpdateInput {
                    source: target(b"p"),
                    changes: set(&[(b"a", 7)]),
                    predicate: Some(expr(ExprOp::Token(TK_NULL), None)?),
                    order: ExprList::default(),
                    limit: None,
                },
                ConflictAction::Abort,
                Some(UpsertUpdate {
                    clause: &clause,
                    scope: UpsertId(0),
                }),
                None,
            )
        })
        .unwrap();
        let ops = program.instructions();
        let opens: Vec<_> = ops
            .iter()
            .filter(|op| op.opcode == Opcode::OpenWrite)
            .collect();
        assert_eq!(opens.len(), 1);
        assert!(!ops
            .iter()
            .any(|op| matches!(op.opcode, Opcode::OpenEphemeral | Opcode::Rewind)));
        let write = ops
            .iter()
            .position(|op| op.opcode == Opcode::Insert)
            .unwrap();
        assert_eq!(ops[write].p1, opens[0].p1);
        assert!(ops[..write].iter().any(|op| {
            (op.opcode == Opcode::Goto || op.opcode == Opcode::IfNot && op.p3 == Int(1))
                && matches!(op.p2, Address(pc) if pc.0 as usize > write)
        }));
    }
}
