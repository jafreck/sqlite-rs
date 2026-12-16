//! Lower DELETE statements and the row/index operations shared with UPDATE and REPLACE.

use std::{num::NonZeroU32, sync::Arc};

use core::sqliteint::{
    Affinity, AuthorizerDecision, Column, ColumnFlags, ConflictAction, ConnectionFlags, CursorId,
    DbError, DbId, DbResult, Expr, ExprList, Index, IndexId, IndexedColumn, NameContext, NameFlags,
    OnePass, Pc, PrepareFlags, Register, ResolverScopes, ResultCode, SchemaRoot, SelectDestKind,
    SelectFlags, SelectSpec, SourceArguments, SourceBinding, SrcItem, SrcList, TableFlags,
    TableLock, TriggerOp, TriggerTiming, VirtualTableId, WhereAuxiliary, WhereFlags,
    WherePlanOptions, OPFLAG_AUXDELETE, OPFLAG_FORDELETE, OPFLAG_NCHANGE, OPFLAG_SAVEPOSITION,
};
use vm::vdbeaux::part_01::VdbeBuilder;
use vm::vdbeint::ColumnNameSlot;
use vm::Operand::{Address, Cursor, Database, Int, Register as Reg};
use vm::{Instruction, Label, Opcode, Operand, P4};

use crate::auth::{auth_check, auth_context_pop, auth_context_push, record_error};
use crate::build::sources_txn::{may_abort, multi_write};
use crate::expr::emit::{ExprEmitServices, ExprEmitter, SelfTable};
use crate::expr::matching_aggregates::{get_temp_range, release_temp_range};
use crate::fkey::{fk_actions, fk_check, fk_oldmask, fk_required, FkRow};
use crate::insert::sqlite3_autoincrement_end;
use crate::resolve::{Resolver, ResolverServices};
use crate::select::emit::{sqlite3_select, SelectEmitServices};
use crate::select::output::{select_dest_init, select_new};
use crate::select::rewrite::sqlite3_indexed_by_lookup;
use crate::spine::CompileContext;
use crate::trigger::{
    code_row_trigger, trigger_colmask, triggers_exist, ReturningScope, RowTrigger, RowTriggerCall,
    RowTriggers, TriggerCodeServices, TriggerTable,
};
use crate::where_plan::{
    emit::{where_begin, where_end, WhereBegin},
    terms_stats::{where_ok_one_pass, where_uses_deferred_seek},
};
use crate::wherecode::WhereLowerer;
use crate::whereint::PlanningTable;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const ZERO: Operand = Int(0);
const ONE: NonZeroU32 = NonZeroU32::MIN;
pub(super) const SQLITE_DELETE: i32 = 9;

pub(crate) trait DmlServices: SelectEmitServices + TriggerCodeServices {}

impl<S: SelectEmitServices + TriggerCodeServices> DmlServices for S {}

pub(super) fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

pub(super) fn error_parts(code: ResultCode, pieces: &[&[u8]]) -> DbError {
    let Some(size) = pieces
        .iter()
        .try_fold(0usize, |n, s| n.checked_add(s.len()))
    else {
        return DbError::new(ResultCode::TOOBIG, "error message is too large");
    };
    let mut message = Vec::new();
    if let Err(error) = message.try_reserve_exact(size) {
        return error.into();
    }
    for piece in pieces {
        message.extend_from_slice(piece);
    }
    DbError::from_bytes(code, message)
}

pub(super) fn emit(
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

pub(super) fn op(
    context: &mut Context<'_, '_, '_>,
    opcode: Opcode,
    operands: [Operand; 3],
) -> DbResult<Pc> {
    emit(context, opcode, operands, P4::None, 0)
}

pub(super) fn label(context: &mut Context<'_, '_, '_>) -> DbResult<Label> {
    context.with_vdbe(|vdbe| vdbe.new_label())
}

pub(super) fn register_at(first: Register, offset: usize) -> DbResult<Register> {
    let offset = u32::try_from(offset).map_err(|_| internal("register offset out of range"))?;
    first
        .0
        .checked_add(offset)
        .filter(|&n| n <= i32::MAX as u32)
        .map(Register)
        .ok_or_else(|| internal("register range out of bounds"))
}

fn cursor_at(first: CursorId, offset: usize) -> DbResult<CursorId> {
    let offset = u32::try_from(offset).map_err(|_| internal("cursor offset out of range"))?;
    first
        .0
        .checked_add(offset)
        .filter(|&n| n <= i32::MAX as u32)
        .map(CursorId)
        .ok_or_else(|| internal("cursor range out of bounds"))
}

fn count(n: usize) -> DbResult<NonZeroU32> {
    u32::try_from(n)
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or_else(|| internal("invalid DELETE operand width"))
}

pub(super) fn database_name(context: &Context<'_, '_, '_>, db: DbId) -> DbResult<Box<[u8]>> {
    let view = context.connection();
    let database = view
        .databases
        .get(db.index())
        .ok_or_else(|| internal("missing database for DML target"))?;
    copy_bytes(&database.schema_name)
}

pub(super) fn singleton_source(item: SrcItem) -> DbResult<SrcList> {
    let mut sources = Vec::new();
    sources.try_reserve_exact(1)?;
    sources.push(item);
    Ok(SrcList(sources))
}

pub(super) fn resolve_predicate(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ResolverServices,
    source: &mut SrcList,
    predicate: Option<&mut Expr>,
) -> DbResult<bool> {
    let Some(predicate) = predicate else {
        return Ok(false);
    };
    let mut scopes = ResolverScopes::default();
    let sources = scopes.add_sources(source)?;
    let scope = scopes.push(NameContext::new(Some(sources), None))?;
    Resolver::new(services, &mut scopes).resolve_expr_names(context, scope, predicate)?;
    Ok(scopes.context(scope).flags.contains(NameFlags::SUBQUERY))
}

pub(crate) fn src_list_lookup(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ResolverServices,
    source: &mut SrcList,
) -> DbResult<TriggerTable> {
    let item = source
        .0
        .first_mut()
        .ok_or_else(|| internal("missing DML target"))?;
    item.not_cte = true;
    item.table = None;
    if let SourceArguments::IndexedBy { index, .. } = &mut item.arguments {
        *index = None;
    }
    let (db, id) = services.lookup_table(context, item)?;
    item.table = Some(id);
    sqlite3_indexed_by_lookup(context, Some(db), item)?;
    Ok(TriggerTable { db, id })
}

pub(crate) fn code_change_count(
    vdbe: &mut VdbeBuilder<'_, '_>,
    counter: Register,
    name: &[u8],
) -> DbResult<()> {
    vdbe.code().emit_op0(Opcode::FkCheck)?;
    vdbe.code()
        .emit_op2(Opcode::ResultRow, Reg(counter).as_i32()?, 1)?;
    vdbe.set_num_columns(1)?;
    vdbe.result_columns()
        .set_name(0, ColumnNameSlot::Name, Some(name))
}

fn vtab_is_read_only(
    context: &mut Context<'_, '_, '_>,
    table: TriggerTable,
    instance: VirtualTableId,
    name: &[u8],
) -> DbResult<bool> {
    if !context.vtab_has_update(table.db, instance)? {
        return Ok(true);
    }
    let schema_code = context.active_trigger_id().is_some()
        || context
            .with_parse(|parse| Ok(u32::from(parse.prep_flags) & PrepareFlags::FROM_DDL.0 != 0))?;
    if schema_code {
        let trusted = context
            .connection()
            .flags
            .contains(ConnectionFlags::TRUSTED_SCHEMA);
        let risk = context.vtab_risk(table.db, instance)?;
        if risk as u8 > u8::from(trusted) {
            record_error(context, error_parts(
                ResultCode::ERROR,
                &[b"unsafe use of virtual table \"", name, b"\""],
            ))?;
        }
    }
    Ok(false)
}

fn system_table_read_only(flags: ConnectionFlags, nested: bool) -> bool {
    !nested
        && (!flags.contains(ConnectionFlags::WRITE_SCHEMA)
            || flags.contains(ConnectionFlags::DEFENSIVE))
}

fn tab_is_read_only(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    table: &PlanningTable,
    instance: Option<VirtualTableId>,
) -> DbResult<bool> {
    if let Some(instance) = instance {
        return vtab_is_read_only(context, target, instance, &table.name);
    }
    if table.flags.contains(TableFlags::READONLY) {
        return Ok(system_table_read_only(
            context.connection().flags,
            context.is_nested(),
        ));
    }
    if table.flags.contains(TableFlags::SHADOW) {
        return context.read_only_shadow_tables();
    }
    Ok(false)
}

/// Admit the write and return the connected module instance for a virtual table.
pub(crate) fn is_read_only(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    table: &PlanningTable,
    triggers: &[RowTrigger],
) -> DbResult<Option<VirtualTableId>> {
    let instance = check_writable_table(context, target, table, triggers)?;
    parse_status(context)?;
    Ok(instance)
}

fn check_writable_table(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    table: &PlanningTable,
    triggers: &[RowTrigger],
) -> DbResult<Option<VirtualTableId>> {
    let instance = table
        .is_virtual
        .then(|| context.connect_vtab(target.db, target.id))
        .transpose()?;
    if tab_is_read_only(context, target, table, instance)? {
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"table ", &table.name, b" may not be modified"],
        ));
    }
    if table.is_view
        && !triggers
            .iter()
            .any(|entry| matches!(entry, RowTrigger::Stored(..)))
    {
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"cannot modify ", &table.name, b" because it is a view"],
        ));
    }
    Ok(instance)
}

pub(super) fn parse_status(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    context.with_parse(|parse| match &parse.error {
        Some(error) => Err(error.clone()),
        None if parse.errors != 0 => Err(DbError::new(ResultCode::ERROR, "SQL compilation failed")),
        None => Ok(()),
    })
}

pub(crate) fn materialize_view<S: SelectEmitServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    db: DbId,
    view_name: &[u8],
    predicate: Option<&Expr>,
    (order, limit): (ExprList, Option<Expr>),
    cursor: CursorId,
) -> DbResult<()> {
    let sources = singleton_source(SrcItem {
        name: Some(copy_bytes(view_name)?),
        binding: SourceBinding::Database(database_name(context, db)?),
        ..SrcItem::default()
    })?;
    let predicate = predicate
        .map(|expr| ExprEmitServices::duplicate_expr(&mut lowerer.0, expr))
        .transpose()?;
    let mut select = context.with_parse(|parse| {
        select_new(
            parse,
            SelectSpec {
                result: None,
                sources,
                predicate,
                group_by: ExprList::default(),
                having: None,
                order_by: order,
                flags: SelectFlags::INCLUDE_HIDDEN,
                limit,
            },
        )
    })?;
    let mut dest = select_dest_init(SelectDestKind::EphemeralTable, Cursor(cursor).as_i32()?);
    sqlite3_select(context, lowerer, &mut select, &mut dest)?;
    Ok(())
}

pub(super) fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy.into_boxed_slice())
}

pub(super) fn storage_offset(columns: &[Column], non_virtual: u16, column: u16) -> DbResult<usize> {
    let index = usize::from(column);
    let col = columns
        .get(index)
        .ok_or_else(|| internal("table column out of range"))?;
    let before = columns[..index]
        .iter()
        .filter(|col| col.flags.contains(ColumnFlags::VIRTUAL))
        .count();
    Ok(if col.flags.contains(ColumnFlags::VIRTUAL) {
        usize::from(non_virtual) + before + 1
    } else {
        index - before + 1
    })
}

pub(super) fn table_lock(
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
        return Err(internal("table lock requires an assigned database root"));
    };
    context.with_parse(|parse| {
        if let Some(lock) = parse
            .table_locks
            .iter_mut()
            .find(|lock| lock.db == db && lock.root_page == root_page)
        {
            lock.write |= write;
        } else {
            parse.table_locks.try_reserve(1)?;
            parse.table_locks.push(TableLock {
                db,
                root_page,
                write,
                name: copy_bytes(&table.name)?,
            });
        }
        Ok(())
    })
}

pub(super) fn root_page(root: SchemaRoot) -> DbResult<Operand> {
    match root {
        SchemaRoot::Page(page) if page != 0 => Ok(Int(page as i32)),
        _ => Err(internal("DML cursor has no assigned database root")),
    }
}

pub(super) fn open_rowid_table(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
    cursor: CursorId,
    opcode: Opcode,
) -> DbResult<()> {
    emit(
        context,
        opcode,
        [Cursor(cursor), root_page(table.root)?, Database(db)],
        P4::Int32(i32::from(table.non_virtual_columns)),
        0,
    )?;
    Ok(())
}

pub(super) fn open_index(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    index: IndexId,
    cursor: CursorId,
    opcode: Opcode,
    flags: u8,
) -> DbResult<()> {
    let root = root_page(context.catalog_index(db, index)?.root)?;
    let key = context.catalog_index_key_info(db, index)?;
    emit(
        context,
        opcode,
        [Cursor(cursor), root, Database(db)],
        P4::KeyInfo(key),
        u16::from(flags),
    )?;
    Ok(())
}

pub(super) fn column_affinity_prefix(
    table: &PlanningTable,
    columns: &[IndexedColumn],
) -> DbResult<P4> {
    let mut affinities = Vec::new();
    affinities.try_reserve_exact(columns.len())?;
    for &column in columns {
        let affinity = match column {
            IndexedColumn::Rowid => Affinity::Integer,
            IndexedColumn::Column(n) => {
                table
                    .columns
                    .get(usize::from(n))
                    .ok_or_else(|| internal("index column out of range"))?
                    .affinity
            }
            IndexedColumn::Expression => {
                return Err(internal("expected a column key, not an expression"))
            }
        };
        affinities.push(match affinity {
            Affinity::Real | Affinity::Integer | Affinity::FlexNum | Affinity::Defer => {
                Affinity::Numeric
            }
            Affinity::None => Affinity::Blob,
            other => other,
        });
    }
    Ok(P4::Affinities(Arc::from(affinities)))
}

struct PrimaryIndex {
    id: IndexId,
    slot: usize,
    index: Index,
}

fn primary_index(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
) -> DbResult<Option<PrimaryIndex>> {
    if table.has_rowid() {
        return Ok(None);
    }
    for (slot, &id) in table.indexes.iter().enumerate() {
        if context.catalog_index(db, id)?.is_primary_key() {
            return Ok(Some(PrimaryIndex {
                id,
                slot,
                index: context.catalog_index_owned(db, id)?,
            }));
        }
    }
    Err(internal("WITHOUT ROWID DELETE target has no primary index"))
}

fn truncate_delete(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
    primary: Option<IndexId>,
    count: Option<Register>,
) -> DbResult<()> {
    table_lock(context, db, table, true)?;
    let count = count.map_or(Int(-1), Reg);
    if table.has_rowid() {
        emit(
            context,
            Opcode::Clear,
            [root_page(table.root)?, Database(db), count],
            P4::Bytes(Arc::from(copy_bytes(&table.name)?)),
            0,
        )?;
    }
    for &id in &table.indexes {
        let root = root_page(context.catalog_index(db, id)?.root)?;
        op(
            context,
            Opcode::Clear,
            [
                root,
                Database(db),
                if primary == Some(id) { count } else { ZERO },
            ],
        )?;
    }
    Ok(())
}

fn top_level(context: &Context<'_, '_, '_>) -> bool {
    !context.is_nested() && context.active_trigger_id().is_none()
}

pub(crate) fn delete_from<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    mut source: SrcList,
    mut predicate: Option<Expr>,
    order: ExprList,
    limit: Option<Expr>,
    inherited: Option<&ReturningScope>,
) -> DbResult<()> {
    parse_status(context)?;
    if source.0.len() != 1 {
        return Err(internal("DELETE requires exactly one target"));
    }
    // SQLITE_ENABLE_UPDATE_DELETE_LIMIT is not in the active profile.
    if !order.0.is_empty() || limit.is_some() {
        return Err(DbError::new(
            ResultCode::ERROR,
            "ORDER BY or LIMIT is not supported on DELETE",
        ));
    }
    let target = src_list_lookup(context, &mut lowerer.0, &mut source)?;
    let (triggers, _) = triggers_exist(context, target, TriggerOp::Delete, None, inherited)?;
    let mut complex = !triggers.is_empty()
        || fk_required(context, target, None, false)? != core::sqliteint::FkRequirement::None;
    if context.catalog_table(target.db, target.id)?.is_view() {
        lowerer.0.copy_view(context, target.db, target.id)?;
    }
    let table = context.catalog_table_owned(target.db, target.id)?;
    let instance = check_writable_table(context, target, &table, &triggers)?;
    let db_name = database_name(context, target.db)?;
    let auth = auth_check(
        context,
        SQLITE_DELETE,
        Some(&table.name),
        None,
        Some(&db_name),
    )?;
    if auth == AuthorizerDecision::Deny {
        return parse_status(context);
    }
    let table_cursor = context.alloc_cursors(count(table.indexes.len() + 1)?)?;
    let first_index = cursor_at(table_cursor, 1)?;
    source.0[0].cursor = Some(table_cursor);
    let saved_auth = table
        .is_view
        .then(|| auth_context_push(context.tail(), Some(Arc::from(table.name.as_ref()))));
    let result = (|| {
        context.mark_count_changes();
        context.begin_write_operation(target.db, complex)?;
        if table.is_view {
            let result = materialize_view(
                context,
                lowerer,
                target.db,
                &table.name,
                predicate.as_ref(),
                (order, limit),
                table_cursor,
            );
            match result {
                // Still bind the original predicate under the view's auth context.
                Err(error) if !context.is_recorded_parse_error(&error) => return Err(error),
                _ => {}
            }
        }
        complex |= resolve_predicate(context, &mut lowerer.0, &mut source, predicate.as_mut())?;
        parse_status(context)?;
        let counter = if top_level(context)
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
        let primary = primary_index(context, target.db, &table)?;
        if auth == AuthorizerDecision::Allow
            && predicate.is_none()
            && !complex
            && !table.is_virtual
            && !table.is_view
            && !context.has_preupdate_hook()?
        {
            truncate_delete(
                context,
                target.db,
                &table,
                primary.as_ref().map(|pk| pk.id),
                counter,
            )?;
        } else {
            scan_delete(
                context,
                lowerer,
                DeleteScan {
                    target,
                    table: &table,
                    triggers: &triggers,
                    source: &mut source,
                    predicate: predicate.as_ref(),
                    table_cursor,
                    first_index,
                    primary: primary.as_ref(),
                    complex,
                    instance,
                    counter,
                    inherited,
                },
            )?;
        }
        if top_level(context) && context.with_parse(|parse| Ok(!parse.autoincrement.is_empty()))? {
            sqlite3_autoincrement_end(context)?;
        }
        if let Some(counter) = counter {
            context.with_vdbe(|vdbe| code_change_count(vdbe, counter, b"rows deleted"))?;
        }
        Ok(())
    })();
    if let Some(saved) = saved_auth {
        auth_context_pop(context.tail(), saved);
    }
    result
}

struct DeleteScan<'a> {
    target: TriggerTable,
    table: &'a PlanningTable,
    triggers: &'a [RowTrigger],
    source: &'a mut SrcList,
    predicate: Option<&'a Expr>,
    table_cursor: CursorId,
    first_index: CursorId,
    primary: Option<&'a PrimaryIndex>,
    complex: bool,
    instance: Option<VirtualTableId>,
    counter: Option<Register>,
    inherited: Option<&'a ReturningScope>,
}

fn scan_delete<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    DeleteScan {
        target,
        table,
        triggers,
        source,
        predicate,
        table_cursor,
        first_index,
        primary,
        complex,
        instance,
        counter,
        inherited,
    }: DeleteScan<'_>,
) -> DbResult<()> {
    let (key, width, rowset, ephemeral) = if let Some(pk) = primary {
        let width = pk.index.key_columns;
        let key = context.alloc_registers(count(usize::from(width))?)?;
        let temporary = context.alloc_cursors(ONE)?;
        let info = context.catalog_index_key_info(target.db, pk.id)?;
        let open = emit(
            context,
            Opcode::OpenEphemeral,
            [Cursor(temporary), Int(i32::from(width)), ZERO],
            P4::KeyInfo(info),
            0,
        )?;
        (key, width, None, Some((temporary, open)))
    } else {
        let rowset = context.alloc_registers(ONE)?;
        op(context, Opcode::Null, [ZERO, Reg(rowset), ZERO])?;
        (context.alloc_registers(ONE)?, 1, Some(rowset), None)
    };
    let mut flags = WhereFlags::ONEPASS_DESIRED.union(WhereFlags::DUPLICATES_OK);
    if !complex {
        flags.insert(WhereFlags::ONEPASS_MULTIROW);
    }
    let scan = where_begin(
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
                auxiliary: WhereAuxiliary::IndexCursor(first_index),
            },
        },
    )?;
    let (mode, opened) = where_ok_one_pass(&scan);
    if mode != OnePass::Single {
        multi_write(context)?;
    }
    if where_uses_deferred_seek(&scan) {
        op(
            context,
            Opcode::FinishSeek,
            [Cursor(table_cursor), ZERO, ZERO],
        )?;
    }
    if let Some(counter) = counter {
        op(context, Opcode::AddImm, [Reg(counter), Int(1), ZERO])?;
    }
    let primary_columns = if let Some(pk) = primary {
        pk.index
            .columns
            .get(..usize::from(width))
            .ok_or_else(|| internal("truncated primary key descriptor"))?
    } else {
        &[IndexedColumn::Rowid]
    };
    for (position, column) in primary_columns.iter().enumerate() {
        let column = match *column {
            IndexedColumn::Column(col) => i32::from(col),
            IndexedColumn::Rowid => -1,
            IndexedColumn::Expression => return Err(internal("expression in DELETE primary key")),
        };
        ExprEmitter::new(context, &mut lowerer.0).expr_code_get_column_of_table(
            target.id,
            table_cursor,
            column,
            register_at(key, position)?,
        )?;
    }

    let (mut scan, key, key_width) = if mode == OnePass::Off {
        let row = if let Some((temporary, _)) = ephemeral {
            let record = context.alloc_registers(ONE)?;
            emit(
                context,
                Opcode::MakeRecord,
                [Reg(key), Int(i32::from(width)), Reg(record)],
                column_affinity_prefix(table, primary_columns)?,
                0,
            )?;
            emit(
                context,
                Opcode::IdxInsert,
                [Cursor(temporary), Reg(record), Reg(key)],
                P4::Int32(i32::from(width)),
                0,
            )?;
            (record, 0)
        } else {
            op(
                context,
                Opcode::RowSetAdd,
                [
                    Reg(rowset.ok_or_else(|| internal("missing DELETE rowset"))?),
                    Reg(key),
                    ZERO,
                ],
            )?;
            (key, 1)
        };
        where_end(context, lowerer, source, scan)?;
        (None, row.0, row.1)
    } else {
        if let Some((_, open)) = ephemeral {
            context.with_vdbe(|vdbe| vdbe.code().change_to_noop(open))?;
        }
        (Some(scan), key, width)
    };

    let data = if let Some(pk) = primary {
        cursor_at(first_index, pk.slot)?
    } else {
        table_cursor
    };
    if instance.is_none() && !table.is_view {
        let once = (mode == OnePass::Multiple)
            .then(|| op(context, Opcode::Once, [ZERO; 3]))
            .transpose()?;
        table_lock(context, target.db, table, true)?;
        if primary.is_none() && !opened.contains(&Some(table_cursor)) {
            open_rowid_table(context, target.db, table, table_cursor, Opcode::OpenWrite)?;
        }
        let mut flags = OPFLAG_FORDELETE;
        for (i, &id) in table.indexes.iter().enumerate() {
            let cursor = cursor_at(first_index, i)?;
            if cursor == data {
                flags = 0;
            }
            if !opened.contains(&Some(cursor)) {
                open_index(context, target.db, id, cursor, Opcode::OpenWrite, flags)?;
            }
        }
        if let Some(once) = once {
            context.with_vdbe(|vdbe| vdbe.code().jump_here_or_pop(once))?;
        }
    }
    let done = label(context)?;
    let mut loop_top = None;
    if scan.is_some() {
        if instance.is_none() && !opened.contains(&Some(data)) {
            emit(
                context,
                Opcode::NotFound,
                [Cursor(data), Operand::Label(done), Reg(key)],
                P4::Int32(i32::from(key_width)),
                0,
            )?;
        }
    } else if let Some((temporary, _)) = ephemeral {
        op(
            context,
            Opcode::Rewind,
            [Cursor(temporary), Operand::Label(done), ZERO],
        )?;
        loop_top = Some(context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?);
        if instance.is_some() {
            op(
                context,
                Opcode::Column,
                [Cursor(temporary), ZERO, Reg(key)],
            )?;
        } else {
            op(
                context,
                Opcode::RowData,
                [Cursor(temporary), Reg(key), ZERO],
            )?;
        }
    } else {
        loop_top = Some(op(
            context,
            Opcode::RowSetRead,
            [
                Reg(rowset.ok_or_else(|| internal("missing DELETE rowset"))?),
                Operand::Label(done),
                Reg(key),
            ],
        )?);
    }

    if let Some(instance) = instance {
        if mode == OnePass::Multiple {
            return Err(internal(
                "virtual table DELETE cannot use multi-row one-pass",
            ));
        }
        context.register_vtab_write(target.db, target.id)?;
        may_abort(context)?;
        if mode == OnePass::Single {
            op(context, Opcode::Close, [Cursor(table_cursor), ZERO, ZERO])?;
            if top_level(context) {
                context.with_parse(|parse| {
                    parse.multi_write = false;
                    Ok(())
                })?;
            }
        }
        emit(
            context,
            Opcode::VUpdate,
            [ZERO, Int(1), Reg(key)],
            P4::VirtualTable(instance),
            ConflictAction::Abort as u16,
        )?;
    } else {
        generate_row_delete(
            context,
            lowerer,
            RowDelete {
                target,
                data,
                first_index,
                key,
                key_width,
                count: !context.is_nested(),
                conflict: ConflictAction::Default,
                mode,
                positioned_index: opened[1],
                triggers,
                inherited,
            },
        )?;
    }

    if let Some(scan) = scan.take() {
        context.resolve_label(done)?;
        where_end(context, lowerer, source, scan)?;
    } else {
        let loop_top = Address(loop_top.ok_or_else(|| internal("missing DELETE loop"))?);
        if let Some((temporary, _)) = ephemeral {
            op(context, Opcode::Next, [Cursor(temporary), loop_top, ZERO])?;
        } else {
            op(context, Opcode::Goto, [ZERO, loop_top, ZERO])?;
        }
        context.resolve_label(done)?;
    }
    Ok(())
}

pub(crate) struct RowDelete<'a> {
    pub target: TriggerTable,
    pub data: CursorId,
    pub first_index: CursorId,
    pub key: Register,
    /// Zero means `key` contains a packed WITHOUT ROWID key.
    pub key_width: u16,
    pub count: bool,
    pub conflict: ConflictAction,
    pub mode: OnePass,
    pub positioned_index: Option<CursorId>,
    pub triggers: &'a [RowTrigger],
    pub inherited: Option<&'a ReturningScope>,
}

pub(crate) fn generate_row_delete<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    row: RowDelete<'_>,
) -> DbResult<()> {
    let RowDelete {
        target,
        data,
        first_index,
        key,
        key_width,
        count: count_changes,
        conflict,
        mode,
        mut positioned_index,
        triggers,
        inherited,
    } = row;
    let row_triggers = RowTriggers {
        triggers,
        table: target,
        changes: None,
    };
    let table = context.catalog_table_owned(target.db, target.id)?;
    let end = label(context)?;
    let exit = Operand::Label(end);
    let seek = if table.has_rowid() {
        Opcode::NotExists
    } else {
        Opcode::NotFound
    };
    let seek_to_row = |context: &mut Context<'_, '_, '_>| {
        emit(
            context,
            seek,
            [Cursor(data), exit, Reg(key)],
            P4::Int32(i32::from(key_width)),
            0,
        )
    };
    if mode == OnePass::Off {
        seek_to_row(context)?;
    }
    let mut old = None;
    if !triggers.is_empty()
        || fk_required(context, target, None, false)? != core::sqliteint::FkRequirement::None
    {
        let mask = trigger_colmask(
            context,
            lowerer,
            row_triggers,
            TriggerTiming::BEFORE.union(TriggerTiming::AFTER),
            conflict,
            false,
            inherited,
        )? | fk_oldmask(context, target)?;
        let base = context.alloc_registers(count(table.columns.len() + 1)?)?;
        old = Some(base);
        op(context, Opcode::Copy, [Reg(key), Reg(base), ZERO])?;
        for index in 0..table.columns.len() {
            if mask == u32::MAX || (index < 32 && (mask & (1 << index)) != 0) {
                let column =
                    u16::try_from(index).map_err(|_| internal("OLD column index out of range"))?;
                let dest = register_at(
                    base,
                    storage_offset(&table.columns, table.non_virtual_columns, column)?,
                )?;
                ExprEmitter::new(context, &mut lowerer.0).expr_code_get_column_of_table(
                    target.id,
                    data,
                    i32::from(column),
                    dest,
                )?;
            }
        }
        let call = RowTriggerCall {
            row: base,
            conflict,
            ignore: exit,
        };
        let before = context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))?;
        code_row_trigger(
            context,
            lowerer,
            row_triggers,
            TriggerOp::Delete,
            TriggerTiming::BEFORE,
            call,
            inherited,
        )?;
        if context.with_vdbe(|vdbe| Ok(vdbe.code().next_pc()))? != before {
            seek_to_row(context)?;
            positioned_index = None;
        }
        fk_check(context, lowerer, target, FkRow::Old(base), None, false)?;
    }
    if !table.is_view {
        generate_row_index_delete(
            context,
            &mut lowerer.0,
            target,
            data,
            first_index,
            None,
            positioned_index,
        )?;
        let separate_index = positioned_index.filter(|&index| index != data);
        let table_p4 = if !context.is_nested() || table.name.eq_ignore_ascii_case(b"sqlite_stat1") {
            P4::Table(target.id)
        } else {
            P4::None
        };
        let mut flags = if mode != OnePass::Off && separate_index.is_some() {
            OPFLAG_AUXDELETE
        } else {
            0
        };
        if mode == OnePass::Multiple && separate_index.is_none() {
            flags |= OPFLAG_SAVEPOSITION;
        }
        emit(
            context,
            Opcode::Delete,
            [
                Cursor(data),
                Int(if count_changes {
                    i32::from(OPFLAG_NCHANGE)
                } else {
                    0
                }),
                ZERO,
            ],
            table_p4,
            u16::from(flags),
        )?;
        if let Some(index) = separate_index {
            emit(
                context,
                Opcode::Delete,
                [Cursor(index), ZERO, ZERO],
                P4::None,
                if mode == OnePass::Multiple {
                    u16::from(OPFLAG_SAVEPOSITION)
                } else {
                    0
                },
            )?;
        }
    }
    if let Some(base) = old {
        fk_actions(context, lowerer, target, None, base, (None, false), inherited)?;
        code_row_trigger(
            context,
            lowerer,
            row_triggers,
            TriggerOp::Delete,
            TriggerTiming::AFTER,
            RowTriggerCall {
                row: base,
                conflict,
                ignore: exit,
            },
            inherited,
        )?;
    }
    context.resolve_label(end)
}

fn index_key_width(index: &Index, prefix_only: bool) -> DbResult<u16> {
    let width = if prefix_only && index.unique_not_null {
        usize::from(index.key_columns)
    } else {
        index.columns.len()
    };
    u16::try_from(width)
        .ok()
        .filter(|&width| width != 0 && usize::from(width) <= index.columns.len())
        .ok_or_else(|| internal("invalid index key width"))
}

pub(crate) fn generate_row_index_delete(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    target: TriggerTable,
    data: CursorId,
    first_index: CursorId,
    registers: Option<&[Option<Register>]>,
    positioned: Option<CursorId>,
) -> DbResult<()> {
    let table = context.catalog_table_owned(target.db, target.id)?;
    let mut prior = None;
    for (i, &id) in table.indexes.iter().enumerate() {
        let changed = match registers {
            Some(registers) => match registers
                .get(i)
                .ok_or_else(|| internal("missing UPDATE index register"))?
            {
                Some(reg) => Some(*reg),
                None => continue,
            },
            None => None,
        };
        let cursor = cursor_at(first_index, i)?;
        if positioned == Some(cursor) || cursor == data {
            continue;
        }
        let index = context.catalog_index_owned(target.db, id)?;
        let key = generate_index_key(
            context,
            services,
            IndexKeyInput {
                index: &index,
                data,
                output: None,
                prefix_only: true,
                skip_partial: true,
                prior: prior.as_ref().map(|(index, key)| (index, *key)),
            },
        )?;
        let new_key = changed.filter(|_| index.has_expression).map_or(ZERO, Reg);
        emit(
            context,
            Opcode::IdxDelete,
            [Cursor(cursor), Reg(key.first), new_key],
            P4::Index(id),
            key.width,
        )?;
        resolve_part_idx_label(context, key.skip)?;
        prior = Some((index, key));
    }
    Ok(())
}

pub(crate) struct IndexKeyInput<'a> {
    pub index: &'a Index,
    pub data: CursorId,
    pub output: Option<Register>,
    pub prefix_only: bool,
    pub skip_partial: bool,
    pub prior: Option<(&'a Index, IndexKey)>,
}

#[derive(Clone, Copy)]
pub(crate) struct IndexKey {
    pub first: Register,
    pub width: u16,
    pub skip: Option<Label>,
}

pub(crate) fn generate_index_key(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    input: IndexKeyInput<'_>,
) -> DbResult<IndexKey> {
    let IndexKeyInput {
        index,
        data,
        output,
        prefix_only,
        skip_partial,
        prior,
    } = input;
    let skip = if let Some(predicate) = index.predicate.as_ref().filter(|_| skip_partial) {
        let skip = label(context)?;
        ExprEmitter::new(context, services)
            .with_self_table(SelfTable::Cursor(data), |emitter| {
                emitter.expr_if_false_dup(predicate, Operand::Label(skip), true)
            })?;
        Some(skip)
    } else {
        None
    };
    let width = index_key_width(index, prefix_only)?;
    let first = context.with_parse(|parse| get_temp_range(parse, u32::from(width)))?;
    let prior = prior
        .filter(|(index, key)| first == key.first && skip.is_none() && index.predicate.is_none());
    let result = (|| {
        let db = services.database_for_table(context, index.table)?;
        for (position, &column) in index.columns[..usize::from(width)].iter().enumerate() {
            if column != IndexedColumn::Expression
                && prior.is_some_and(|(previous, key)| {
                    position < usize::from(key.width)
                        && previous.columns.get(position) == Some(&column)
                })
            {
                continue;
            }
            let virtual_column = if let IndexedColumn::Column(n) = column {
                context
                    .catalog_table(db, index.table)?
                    .columns
                    .get(usize::from(n))
                    .ok_or_else(|| internal("indexed column out of range"))?
                    .flags
                    .contains(ColumnFlags::VIRTUAL)
            } else {
                true
            };
            ExprEmitter::new(context, services).expr_code_load_index_column(
                index,
                data,
                position,
                register_at(first, position)?,
            )?;
            if !virtual_column {
                context.with_vdbe(|vdbe| {
                    if vdbe.code().last_instruction()?.opcode == Opcode::RealAffinity {
                        let at = Pc(vdbe.code().next_pc().0 - 1);
                        vdbe.code().change_to_noop(at)?;
                    }
                    Ok(())
                })?;
            }
        }
        if let Some(output) = output {
            op(
                context,
                Opcode::MakeRecord,
                [Reg(first), Int(i32::from(width)), Reg(output)],
            )?;
        }
        Ok(IndexKey { first, width, skip })
    })();
    context.with_parse(|parse| {
        release_temp_range(parse, first, u32::from(width));
        Ok(())
    })?;
    result
}

pub(crate) fn resolve_part_idx_label(
    context: &mut Context<'_, '_, '_>,
    skip: Option<Label>,
) -> DbResult<()> {
    if let Some(skip) = skip {
        context.resolve_label(skip)?;
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use core::sqliteint::*;
    use core::sqlitelimit::HARD_LIMITS;
    use core::util::str_i_hash;
    use core::vdbemem::Mem;
    use std::cmp::Ordering;
    use vm::Program;

    use crate::expr::ast_affinity::{self, AstCopy};
    use crate::expr::matching_aggregates::AggregateAst;
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::select::output::SelectOutputCatalog;
    use crate::select::resolve_aggregate::{SelectExpansion, SelectPrepServices};
    use crate::spine::CompileState;
    use crate::where_plan::{emit::WhereEmitServices, terms_stats};
    use crate::wherecode::{InLoopIndex, WhereCodeServices};
    use crate::whereint::{ComparisonCollation, WhereClause, WhereInfo, WherePlanner, WhereTerm};
    use crate::window::{WindowAst, WindowCompare, WindowRewriteHost};

    macro_rules! unused {
        ($([$($receiver:tt)*] fn $name:ident($($arg:ty),*) $(-> $ret:ty)?;)*) => {$(
            fn $name($($receiver)* self, $(_: $arg),*) $(-> $ret)? {
                panic!("unexpected test service: {}", stringify!($name))
            }
        )*};
    }

    pub(crate) const PARENT: TableId = TableId(7);
    pub(crate) const CHILD: TableId = TableId(8);
    pub(crate) const INDEX: IndexId = IndexId(3);
    pub(crate) const ALTER_SCHEMA: TableId = TableId(CHILD.0 + 1);
    pub(crate) const SECOND_CHILD: TableId = TableId(ALTER_SCHEMA.0 + 1);
    pub(crate) const KEY: ForeignKeyId = ForeignKeyId(9);
    const BEFORE: TriggerId = TriggerId(10);
    const ACTION: TriggerId = TriggerId(11);
    const SCHEMA: SchemaId = SchemaId(0);

    type FkAuthorizer = fn(AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision>;
    type AuthCall = (i32, Box<[u8]>, Option<Box<[u8]>>);

    pub(crate) struct Host {
        pub(crate) schema: Schema,
        databases: Vec<Db>,
        temp_schema: Option<Schema>,
        init: SchemaInitInfo,
        pub(crate) flags: ConnectionFlags,
        pub(crate) limits: [i32; HARD_LIMITS.len()],
        pub(crate) parent: Table,
        pub(crate) child: Table,
        pub(crate) second_child: Option<Table>,
        pub(crate) index: Option<Index>,
        pub(crate) preupdate: bool,
        pub(crate) delete_auth: Option<DbResult<AuthorizerDecision>>,
        pub(crate) alter_auth: Option<DbResult<AuthorizerDecision>>,
        pub(crate) deny_parent_read: Option<&'static [u8]>,
        pub(crate) fk_authorizer: Option<FkAuthorizer>,
        pub(crate) fk_auth_calls: Vec<AuthCall>,
        pub(crate) ignore_function: Option<&'static [u8]>,
        pub(crate) parent_reads: Vec<Box<[u8]>>,
        pub(crate) collation_requests: Vec<Box<[u8]>>,
        pub(crate) unresolved_collation: Option<&'static [u8]>,
        pub(crate) error_offset: core::printf::ErrorOffset,
        pub(crate) window_functions: FuncDefHash,
        pub(crate) alter_functions: FuncDefHash,
        function_registry: FunctionRegistry,
        pub(crate) schema_table: Option<Table>,
        before: Option<Trigger>,
        keys: Vec<(TableId, usize)>,
        actions: Vec<Arc<Trigger>>,
    }

    impl Host {
        pub(crate) fn new() -> Self {
            fn table(name: &[u8], root: u32) -> Table {
                Table {
                    name: name.into(),
                    columns: Vec::new(),
                    indexes: Vec::new(),
                    affinities: Vec::new(),
                    checks_or_view_column_names: ExprList::default(),
                    root: SchemaRoot::Page(root),
                    flags: TableFlags::default(),
                    integer_primary_key_column: None,
                    non_virtual_columns: 0,
                    row_estimate: 20,
                    row_size_estimate: 12,
                    key_conflict: ConflictAction::None,
                    kind: TableKind::Ordinary {
                        add_column_offset: 0,
                        defaults: ExprList::default(),
                        foreign_keys: Vec::new(),
                    },
                    triggers: Vec::new(),
                    schema: SCHEMA,
                    column_hashes: [0; 16],
                }
            }
            let mut schema = Schema::default();
            schema
                .tables
                .insert(b"p".as_slice().into(), Some(PARENT))
                .unwrap();
            schema
                .tables
                .insert(b"child".as_slice().into(), Some(CHILD))
                .unwrap();
            Self {
                schema,
                databases: vec![Db {
                    schema_name: b"main".as_slice().into(),
                    btree: Some(BtreeId(1)),
                    safety_level: 0,
                    explicit_synchronous: false,
                    schema: SCHEMA,
                }],
                temp_schema: None,
                init: SchemaInitInfo::default(),
                flags: ConnectionFlags::default(),
                limits: HARD_LIMITS,
                parent: table(b"p", 2),
                child: table(b"child", 4),
                second_child: None,
                index: None,
                preupdate: false,
                delete_auth: None,
                alter_auth: None,
                deny_parent_read: None,
                fk_authorizer: None,
                fk_auth_calls: Vec::new(),
                ignore_function: None,
                parent_reads: Vec::new(),
                collation_requests: Vec::new(),
                unresolved_collation: None,
                error_offset: Default::default(),
                window_functions: FuncDefHash::default(),
                alter_functions: FuncDefHash::default(),
                function_registry: FunctionRegistry::default(),
                schema_table: None,
                before: None,
                keys: Vec::new(),
                actions: Vec::new(),
            }
        }

        pub(crate) fn attach_empty_temp(&mut self) {
            self.databases.push(Db {
                schema_name: b"temp".as_slice().into(),
                btree: None,
                safety_level: 0,
                explicit_synchronous: false,
                schema: SchemaId(1),
            });
            self.temp_schema = Some(Schema::default());
        }

        pub(crate) fn attach_alter_temp(&mut self) {
            self.attach_empty_temp();
            self.databases[DbId::TEMP.index()].btree = Some(BtreeId(2));
            let main = self.schema_table.as_ref().unwrap();
            let table = Table {
                name: LEGACY_TEMP_SCHEMA_TABLE.into(),
                columns: main.columns.clone(),
                root: main.root,
                non_virtual_columns: main.non_virtual_columns,
                schema: self.databases[DbId::TEMP.index()].schema,
                ..Self::new().parent
            };
            self.temp_schema.as_mut().unwrap().tables
                .insert(table.name.clone(), Some(SECOND_CHILD)).unwrap();
            self.second_child = Some(table);
        }

        fn foreign_keys(&mut self, child: TableId) -> &mut Vec<FKey> {
            let table = match child {
                PARENT => &mut self.parent,
                CHILD => &mut self.child,
                SECOND_CHILD => self.second_child.as_mut().unwrap(),
                _ => panic!("unexpected foreign key child"),
            };
            let TableKind::Ordinary { foreign_keys, .. } = &mut table.kind else {
                unreachable!()
            };
            foreign_keys
        }

        pub(crate) fn add_key(&mut self, fkey: FKey) {
            let name = fkey.parent_name.clone();
            let child = fkey.child;
            let id = ForeignKeyId(KEY.0 + self.keys.len() as u32);
            let keys = self.foreign_keys(child);
            let ordinal = keys.len();
            keys.push(fkey);
            self.keys.push((child, ordinal));
            let mut references = self
                .schema
                .foreign_keys
                .find(&name)
                .cloned()
                .unwrap_or_default();
            references.insert(0, id);
            self.schema
                .foreign_keys
                .insert(name, Some(references))
                .unwrap();
        }
    }

    impl CompileHost for Host {
        fn database_is_read_only(&self, db: DbId) -> DbResult<bool> {
            assert_eq!(db, DbId::MAIN);
            Ok(false)
        }

        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(0),
                databases: &self.databases,
                encoding: Encoding::Utf8,
                flags: self.flags,
                db_flags: DbFlags::default(),
                disabled_optimizations: 0,
                limits: &self.limits,
                schema_load: &self.init,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }

        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            if db == DbId::TEMP {
                if let Some(schema) = &self.temp_schema {
                    return Ok(CatalogSchema {
                        id: self.databases[db.index()].schema,
                        schema,
                        shared_cache: false,
                    });
                }
            }
            assert_eq!(db, DbId::MAIN);
            Ok(CatalogSchema {
                id: SCHEMA,
                schema: &self.schema,
                shared_cache: false,
            })
        }

        fn table(&self, id: TableId) -> DbResult<&Table> {
            Ok(match id {
                PARENT => &self.parent,
                CHILD => &self.child,
                SECOND_CHILD => self.second_child.as_ref().unwrap(),
                id if id == ALTER_SCHEMA => self.schema_table.as_ref().unwrap(),
                _ => panic!("unexpected catalog table {id:?}"),
            })
        }

        fn index(&self, id: IndexId) -> DbResult<&Index> {
            assert_eq!(id, INDEX);
            Ok(self.index.as_ref().unwrap())
        }

        fn index_key_info(
            &mut self,
            _: &mut Parse<'_>,
            db: DbId,
            id: IndexId,
        ) -> DbResult<Arc<KeyInfo>> {
            assert_eq!(db, DbId::MAIN);
            let index = self.index(id)?;
            Ok(Arc::new(KeyInfo::Index {
                encoding: Encoding::Utf8,
                key_fields: index.key_columns,
                fields: index
                    .collations
                    .iter()
                    .map(|collation| KeyField {
                        collation: match collation {
                            KeyCollation::IntrinsicBinary => KeyCollation::IntrinsicBinary,
                            KeyCollation::Named(name) => KeyCollation::Named(name.clone()),
                        },
                        sort: SortFlags::default(),
                    })
                    .collect(),
            }))
        }

        fn trigger(&self, id: TriggerId) -> DbResult<&Trigger> {
            assert_eq!(id, BEFORE);
            Ok(self.before.as_ref().unwrap())
        }

        fn foreign_key_id(
            &self,
            db: DbId,
            child: TableId,
            ordinal: usize,
        ) -> DbResult<ForeignKeyId> {
            assert_eq!(db, DbId::MAIN);
            let slot = self
                .keys
                .iter()
                .position(|key| *key == (child, ordinal))
                .unwrap();
            Ok(ForeignKeyId(KEY.0 + slot as u32))
        }

        fn foreign_key(&self, db: DbId, id: ForeignKeyId) -> DbResult<&FKey> {
            assert_eq!(db, DbId::MAIN);
            let (child, ordinal) = self.keys[(id.0 - KEY.0) as usize];
            let TableKind::Ordinary { foreign_keys, .. } = &self.table(child)?.kind else {
                unreachable!()
            };
            Ok(&foreign_keys[ordinal])
        }

        fn foreign_key_action_trigger(&self, db: DbId, id: TriggerId) -> DbResult<Arc<Trigger>> {
            assert_eq!(db, DbId::MAIN);
            Ok(self.actions[(id.0 - ACTION.0) as usize].clone())
        }

        fn cache_foreign_key_action(
            &mut self,
            db: DbId,
            id: ForeignKeyId,
            event: TriggerOp,
            trigger: Trigger,
        ) -> DbResult<()> {
            assert_eq!((db, event), (DbId::MAIN, TriggerOp::Delete));
            let (child, ordinal) = self.keys[(id.0 - KEY.0) as usize];
            let trigger_id = TriggerId(ACTION.0 + self.actions.len() as u32);
            self.foreign_keys(child)[ordinal].action_triggers[0] = Some(trigger_id);
            self.actions.push(Arc::new(trigger));
            Ok(())
        }

        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            self
        }
        fn has_preupdate_hook(&self) -> DbResult<bool> {
            Ok(self.preupdate)
        }
        fn has_authorizer(&self) -> bool {
            self.delete_auth.is_some()
                || self.alter_auth.is_some()
                || self.deny_parent_read.is_some()
                || self.fk_authorizer.is_some()
                || self.ignore_function.is_some()
        }
        fn authorize(&mut self, req: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            if let Some(authorize) = self.fk_authorizer {
                if matches!(req.action, SQLITE_DELETE | crate::auth::SQLITE_READ) {
                    self.fk_auth_calls.push((
                        req.action,
                        req.detail1.unwrap().into(),
                        req.detail2.map(Box::from),
                    ));
                }
                return authorize(req);
            }
            if req.action == crate::alter::ALTER_TABLE {
                if let Some(decision) = &self.alter_auth {
                    return decision.clone();
                }
            }
            if req.action == SQLITE_DELETE {
                return self
                    .delete_auth
                    .clone()
                    .unwrap_or(Ok(AuthorizerDecision::Allow));
            }
            if req.action == crate::auth::SQLITE_READ && req.detail1 == Some(b"p") {
                let column = req.detail2.unwrap();
                self.parent_reads.push(column.into());
                if self.deny_parent_read == Some(column) {
                    return Ok(AuthorizerDecision::Deny);
                }
            }
            if req.action == crate::auth::SQLITE_FUNCTION
                && self.ignore_function.is_some()
                && req.detail2 == self.ignore_function
            {
                return Ok(AuthorizerDecision::Ignore);
            }
            Ok(AuthorizerDecision::Allow)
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

        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }

        fn find_function(
            &self, name: &[u8], arity: i16, encoding: Encoding, prefer_builtin: bool,
        ) -> FunctionResolution<'_> {
            let builtins = if prefer_builtin && !name.eq_ignore_ascii_case(b"row_number") {
                &self.alter_functions
            } else {
                &self.window_functions
            };
            self.function_registry.find_function(builtins, name, arity, encoding, prefer_builtin)
        }

        fn function_id(&self, func: &FuncDef) -> DbResult<FunctionId> {
            if func.flags & SQLITE_FUNC_INTERNAL != 0 {
                let id = match func.name.as_ref() {
                    b"sqlite_rename_column" => 2,
                    b"sqlite_fail" => 3,
                    b"sqlite_drop_constraint" => 4,
                    b"sqlite_add_constraint" => 5,
                    b"sqlite_rename_test" => 6,
                    b"sqlite_rename_quotefix" => 7,
                    b"sqlite_drop_column" => 8,
                    _ => panic!("unexpected ALTER function"),
                };
                return Ok(FunctionId(id));
            }
            let id = match func.name.as_ref() {
                b"row_number" => 1,
                b"like" if func.arity == 2 => 9,
                b"like" => 10,
                _ => panic!("unexpected function: {:?}", func.name),
            };
            Ok(FunctionId(id))
        }

        fn read_only_shadow_tables(&self) -> DbResult<bool> {
            Ok(self.flags.contains(ConnectionFlags::DEFENSIVE))
        }

        fn open_temp_database(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            assert!(self.databases[DbId::TEMP.index()].btree.is_some(), "expected an open TEMP fixture");
            Ok(())
        }

        fn locate_eponymous_table(&mut self, _: &[u8]) -> DbResult<Option<(DbId, TableId)>> {
            Ok(None) // This fixture has no registered virtual-table modules.
        }

        fn pragma_file_control(
            &mut self,
            db: DbId,
            _: &[u8],
            _: Option<&[u8]>,
        ) -> DbResult<std::ops::ControlFlow<Option<Box<[u8]>>>> {
            assert_eq!(db, DbId::MAIN);
            Ok(std::ops::ControlFlow::Continue(()))
        }

        unused! {
            [&] fn index_samples(IndexId) -> DbResult<&[IndexSample]>;
            [&] fn retained_binding(StatementId, NonZeroU32) -> DbResult<Option<&Mem<'_>>>;
            [&mut] fn install_schema_object(DbId, SchemaObject) -> DbResult<()>;
            [&mut] fn connect_vtab(&mut Parse<'_>, TableId) -> DbResult<VirtualTableId>;
            [&mut] fn best_index(VirtualTableId, VtabPlanRequest<'_>) -> DbResult<VtabPlan>;
            [&mut] fn set_text_encoding(Encoding) -> DbResult<()>;
            [&mut] fn set_connection_flags(ConnectionFlags, ConnectionFlags) -> DbResult<()>;
            [&mut] fn sql_host() -> &mut dyn SqlHost;
        }
    }

    impl DiagnosticHost for Host {
        fn error_msg(&mut self, parse: &mut Parse<'_>, error: DbError) {
            parse.errors += 1;
            parse.error = Some(error);
        }

        fn record_error_byte_offset(&mut self, offset: Option<usize>) {
            use core::printf::ErrorOffset;
            self.error_offset = offset.map_or(ErrorOffset::Unknown, ErrorOffset::Located);
        }

        fn record_error_offset_of_expr(&mut self, expr: &Expr) {
            core::printf::sqlite3_record_error_offset_of_expr(&mut self.error_offset, expr);
        }

        fn progress_check(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            Ok(())
        }

        unused! {
            [&mut] fn report_error(ResultCode, u32, &str) -> ResultCode;
            [&mut] fn corrupt_error(u32) -> ResultCode;
            [&mut] fn misuse_error(u32) -> ResultCode;
            [&mut] fn cantopen_error(u32) -> ResultCode;
            [&mut] fn error_to_parser(&mut Parse<'_>, ResultCode) -> ResultCode;
            [&mut] fn error(ResultCode);
            [&mut] fn error_clear();
            [&mut] fn error_with_msg(DbError);
            [&mut] fn system_error(ResultCode);
            [&mut] fn api_exit(ResultCode) -> ResultCode;
            [&] fn err_str(ResultCode) -> &'static str;
        }
    }

    fn binary() -> ResolvedCollation<'static> {
        ResolvedCollation {
            name: b"BINARY",
            encoding: Encoding::Utf8,
            compare: &<[u8]>::cmp,
            aligned: false,
        }
    }

    fn nocase() -> ResolvedCollation<'static> {
        ResolvedCollation {
            name: b"NOCASE",
            compare: &|left, right| left.iter().map(u8::to_ascii_lowercase)
                .cmp(right.iter().map(u8::to_ascii_lowercase)),
            ..binary()
        }
    }

    fn explicit_collation(expr: &Expr) -> Option<ResolvedCollation<'static>> {
        if expr.op != ExprOp::Token(syntax::parse::TK_COLLATE) {
            return None;
        }
        match &expr.literal {
            ExprLiteral::Token(name) if name.eq_ignore_ascii_case(b"BINARY") => Some(binary()),
            ExprLiteral::Token(name) if name.eq_ignore_ascii_case(b"NOCASE") => Some(nocase()),
            _ => None,
        }
    }

    pub(crate) fn test_comparison_collation(expr: &Expr) -> ResolvedCollation<'static> {
        let (left, right) = if expr.flags.contains(ExprFlags::COMMUTED) {
            (&expr.right, &expr.left)
        } else {
            (&expr.left, &expr.right)
        };
        left.as_deref()
            .and_then(explicit_collation)
            .or_else(|| right.as_deref().and_then(explicit_collation))
            .unwrap_or_else(binary)
    }

    impl CollationHost for Host {
        fn find_coll_seq(
            &mut self,
            encoding: Encoding,
            name: Option<&[u8]>,
            _: CollationLookupMode,
        ) -> DbResult<CollationLookup<'_>> {
            assert_eq!(encoding, Encoding::Utf8);
            if let Some(name) = self
                .unresolved_collation
                .filter(|unresolved| name.is_some_and(|name| name.eq_ignore_ascii_case(unresolved)))
            {
                return Ok(CollationLookup::Unresolved { name, encoding });
            }
            if name.is_some_and(|name| name.eq_ignore_ascii_case(b"NOCASE")) {
                return Ok(CollationLookup::Callable(nocase()));
            }
            assert!(name.is_none_or(|name| name.eq_ignore_ascii_case(b"BINARY")));
            Ok(CollationLookup::Callable(binary()))
        }
        fn locate_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            name: &[u8],
            _: SchemaLoadState,
        ) -> DbResult<CollationLookup<'_>> {
            if !(name.eq_ignore_ascii_case(b"BINARY") || name.eq_ignore_ascii_case(b"NOCASE")) {
                self.collation_requests.push(name.into());
                return Ok(CollationLookup::Absent);
            }
            self.find_coll_seq(Encoding::Utf8, Some(name), CollationLookupMode::Existing)
        }
        fn binary_compare_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            _: &Expr,
            _: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            Ok(binary())
        }
        fn expr_compare_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            Ok(test_comparison_collation(expr))
        }
        fn expr_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<Option<ResolvedCollation<'_>>> {
            if let Some(collation) = explicit_collation(expr) {
                return Ok(Some(collation));
            }
            if let ExprDetail::Table(Some(id @ (PARENT | CHILD))) = expr.detail {
                if self.table(id)?.columns.get(expr.column_or_variable as usize)
                    .and_then(|column| column.collation.as_deref()) == Some(b"NOCASE")
                {
                    return Ok(Some(nocase()));
                }
            }
            Ok(Some(binary()))
        }
        fn expr_nn_coll_seq(
            &mut self,
            parse: &mut Parse<'_>,
            expr: &Expr,
        ) -> DbResult<ResolvedCollation<'_>> {
            Ok(match self.expr_coll_seq(parse, expr)? {
                Some(collation) => collation,
                None => binary(),
            })
        }
        fn expr_coll_seq_match(&mut self, parse: &mut Parse<'_>, lhs: &Expr, rhs: &Expr) -> DbResult<bool> {
            let lhs = self.expr_nn_coll_seq(parse, lhs)?.name.to_vec();
            Ok(lhs.eq_ignore_ascii_case(self.expr_nn_coll_seq(parse, rhs)?.name))
        }
        fn expr_skip_collate<'a>(&self, expr: &'a Expr) -> &'a Expr {
            ast_affinity::expr_skip_collate(expr)
        }
        fn expr_skip_collate_and_likely<'a>(&self, expr: &'a Expr) -> &'a Expr {
            ast_affinity::expr_skip_collate_and_likely(expr)
        }
        fn binary_compare(&self, lhs: &[u8], rhs: &[u8]) -> Ordering {
            lhs.cmp(rhs)
        }
        fn is_binary(&self, _: Option<ResolvedCollation<'_>>) -> bool {
            true
        }
        unused! {
            [&mut] fn expr_add_collate_token(&mut Parse<'_>, Expr, Token<'_>, bool) -> DbResult<Expr>;
            [&mut] fn expr_add_collate_string(&mut Parse<'_>, Expr, &[u8]) -> DbResult<Expr>;
        }
    }

    #[derive(Default)]
    pub(crate) struct Services {
        next_expr: u32,
    }

    impl TriggerCodeServices for Services {
        fn with_ast_copy<T>(
            &mut self,
            copy: impl FnOnce(&mut AstCopy<'_>) -> DbResult<T>,
        ) -> DbResult<T> {
            copy(&mut AstCopy::new(
                &mut |_| panic!("unexpected stored expression"),
                &mut || {
                    self.next_expr += 1;
                    Ok(ExprId(self.next_expr))
                },
            ))
        }
    }

    impl ExprEmitServices for Services {
        fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
            self.with_ast_copy(|copy| copy.expr_dup(expr, false))
        }
        fn database_for_table(&self, _: &Context<'_, '_, '_>, _: TableId) -> DbResult<DbId> {
            Ok(DbId::MAIN)
        }
        unused! {
            [&] fn aggregate(AggInfoId) -> DbResult<&AggInfo>;
            [&mut] fn code_subselect(&mut Context<'_, '_, '_>, &Expr) -> DbResult<Register>;
            [&mut] fn code_in(&mut Context<'_, '_, '_>, &Expr, Operand, Operand, &mut crate::expr::emit::ExprCodeState) -> DbResult<()>;
        }
    }

    impl SelectPrepServices for Services {
        fn lookup_table(
            &mut self,
            ctx: &mut Context<'_, '_, '_>,
            source: &SrcItem,
        ) -> DbResult<(DbId, TableId)> {
            let schema = ctx.catalog_schema(DbId::MAIN)?.schema;
            let name = source.name.as_deref().unwrap();
            Ok((DbId::MAIN, *schema.tables.find(name).unwrap()))
        }
        fn source_table<'a>(
            &'a self,
            ctx: &'a mut Context<'_, '_, '_>,
            source: &SrcItem,
        ) -> DbResult<(&'a Table, Option<DbId>)> {
            Ok((
                ctx.catalog_table(DbId::MAIN, source.table.unwrap())?,
                Some(DbId::MAIN),
            ))
        }
        fn rowid_alias<'a>(&self, table: &'a Table) -> Option<&'a [u8]> {
            crate::expr::analysis_subqueries::rowid_alias(table)
        }
        unused! {
            [&mut] fn convert_compound(&mut Context<'_, '_, '_>, &mut Select) -> DbResult<()>;
            [&mut] fn resolve_cte(&mut Context<'_, '_, '_>, &mut SelectExpansion, &mut SrcItem) -> DbResult<bool>;
            [&mut] fn copy_view(&mut Context<'_, '_, '_>, DbId, TableId) -> DbResult<Box<Select>>;
            [&mut] fn expand_subquery(&mut Context<'_, '_, '_>, &mut SrcItem) -> DbResult<()>;
            [&mut] fn lookup_index(&mut Context<'_, '_, '_>, &mut SrcItem) -> DbResult<()>;
            [&mut] fn process_join(&mut Context<'_, '_, '_>, &mut Select) -> DbResult<()>;
            [&] fn match_nested_name(&ExprListItem, &[u8]) -> bool;
            [&mut] fn unmap_star_token(&mut Context<'_, '_, '_>, &Expr) -> DbResult<()>;
            [&mut] fn resolve_select_names(&mut Context<'_, '_, '_>, &mut Select, &mut ResolverScopes<'_>, Option<NameContextId>) -> DbResult<()>;
            [&mut] fn subquery_column_types(&mut Context<'_, '_, '_>, TableId, &Select, Affinity) -> DbResult<()>;
        }
    }

    impl ResolverServices for Services {
        fn with_window_definitions<T>(
            &mut self,
            _: SelectId,
            _: impl FnOnce(&mut Self, &[Window]) -> DbResult<T>,
        ) -> DbResult<T> {
            panic!("unexpected test window")
        }
        unused! {
            [&] fn result_columns(SelectId) -> DbResult<&ExprList>;
            [&mut] fn copy_external_alias(SelectId, usize) -> DbResult<Expr>;
            [&mut] fn link_external_window(SelectId, &Window) -> DbResult<()>;
            [&mut] fn remap_column_tokens(&mut Context<'_, '_, '_>, &Expr, &mut Expr, bool) -> DbResult<()>;
        }
    }

    impl WherePlanner for Services {
        fn where_find_term<'a>(
            &mut self,
            ctx: &mut Context<'_, '_, '_>,
            clauses: (&'a WhereClause, &[&'a WhereClause]),
            column: (CursorId, i16),
            not_ready: Bitmask,
            operators: u32,
            index: Option<&Index>,
        ) -> DbResult<Option<&'a WhereTerm>> {
            terms_stats::where_find_term(ctx, self, clauses, column, not_ready, operators, index)
        }
        fn where_might_rerun_after_write(select: Option<&Select>, writes: DbMask) -> bool {
            terms_stats::where_might_rerun_after_write(select, writes)
        }
    }

    impl WhereCodeServices for Services {
        fn duplicate_source(&mut self, source: &SrcItem) -> DbResult<SrcItem> {
            assert!(matches!(source.binding, SourceBinding::Unqualified));
            Ok(SrcItem {
                name: source.name.clone(),
                table: source.table,
                cursor: source.cursor,
                not_cte: source.not_cte,
                ..SrcItem::default()
            })
        }
        fn expr_affinity(
            &mut self,
            ctx: &mut Context<'_, '_, '_>,
            expr: &Expr,
        ) -> DbResult<Affinity> {
            if let ExprDetail::Table(Some(id)) = expr.detail {
                let table = ctx.catalog_table(DbId::MAIN, id)?;
                return ast_affinity::expr_affinity(expr, |_| Ok(table));
            }
            ast_affinity::expr_affinity(expr, |_| panic!("unexpected affinity table"))
        }
        fn primary_key_info(
            &mut self,
            ctx: &mut Context<'_, '_, '_>,
            _: TableId,
        ) -> DbResult<Arc<KeyInfo>> {
            ctx.catalog_index_key_info(DbId::MAIN, INDEX)
        }
        unused! {
            [&mut] fn where_begin(&mut Context<'_, '_, '_>, &SrcList, Option<&Expr>, WhereFlags, Option<CursorId>) -> DbResult<WhereInfo>;
            [&mut] fn where_end(&mut Context<'_, '_, '_>, &SrcList, WhereInfo) -> DbResult<()>;
            [&mut] fn find_in_loop(&mut Context<'_, '_, '_>, &Expr) -> DbResult<InLoopIndex>;
            [&mut] fn code_rhs_of_in(&mut Context<'_, '_, '_>, &Expr, CursorId) -> DbResult<()>;
            [&mut] fn expr_can_be_null(&mut Context<'_, '_, '_>, &Expr) -> DbResult<bool>;
            [&mut] fn expr_is_table_constant(&Expr, CursorId) -> DbResult<bool>;
        }
    }

    impl WhereEmitServices for Services {
        unused! {
            [&mut] fn install_transient_index(Index) -> DbResult<IndexId>;
        }
    }
    impl WindowAst for Services {
        fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
            ExprEmitServices::duplicate_expr(self, expr)
        }
        unused! {
            [&mut] fn duplicate_list(&ExprList) -> DbResult<ExprList>;
            [&mut] fn constant(&mut Expr) -> bool;
            [&mut] fn rename_expr_unmap(&mut Parse<'_>, &Expr);
            [&mut] fn compare_expr(&Expr, &Expr) -> WindowCompare;
            [&mut] fn is_integer(&Expr) -> DbResult<bool>;
        }
    }
    impl WindowRewriteHost for Services {
        unused! {
            [&mut] fn preserve_aggregates(&mut Select) -> DbResult<()>;
            [&mut] fn reserve_subquery_table(&mut Context<'_, '_, '_>) -> DbResult<TableId>;
            [&mut] fn finish_subquery_table(&mut Context<'_, '_, '_>, TableId, &mut Select) -> DbResult<()>;
            [&mut] fn function(FunctionId) -> DbResult<Arc<FuncDef>>;
        }
    }
    impl SelectOutputCatalog for Services {
        fn table<'a>(
            &'a mut self,
            ctx: &'a mut Context<'_, '_, '_>,
            table: TableId,
        ) -> DbResult<&'a Table> {
            ctx.catalog_table(DbId::MAIN, table)
        }
        unused! {
            [&mut] fn create_column(&mut Context<'_, '_, '_>, &mut SrcItem, u16) -> DbResult<Expr>;
        }
    }
    impl AggregateAst for Services {
        unused! {
            [&mut] fn duplicate_full(&Expr) -> DbResult<Expr>;
            [&mut] fn affinity(&Context<'_, '_, '_>, &Expr) -> DbResult<Affinity>;
        }
    }
    impl crate::select::rewrite::SelectRewriteAst for Services {
        fn duplicate_select(
            &mut self,
            _: &mut Context<'_, '_, '_>,
            select: &Select,
        ) -> DbResult<Select> {
            self.with_ast_copy(|copy| copy.select_dup(select, false))
        }

        fn duplicate_pushed_predicate(
            &mut self,
            _: &mut Context<'_, '_, '_>,
            predicate: &Expr,
        ) -> DbResult<Expr> {
            self.with_ast_copy(|copy| copy.expr_dup(predicate, false))
        }
    }
    impl crate::expr::analysis_subqueries::SubqueryServices for Services {
        fn select(
            &mut self,
            ctx: &mut Context<'_, '_, '_>,
            select: &mut Select,
            dest: &mut SelectDest,
        ) -> DbResult<()> {
            let mut lowerer = WhereLowerer(std::mem::take(self));
            let result = sqlite3_select(ctx, &mut lowerer, select, dest);
            *self = lowerer.0;
            result.map(|_| ())
        }
        fn affinity(&mut self, ctx: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity> {
            self.expr_affinity(ctx, expr)
        }
    }
    impl SelectEmitServices for Services {
        unused! {
            [&mut] fn new_aggregate() -> DbResult<AggInfoId>;
            [&mut] fn publish_aggregate(AggInfoId, &AggInfo) -> DbResult<()>;
        }
    }

    pub(crate) fn compile(
        host: &mut Host,
        run: impl FnOnce(&mut Context<'_, '_, '_>, &mut WhereLowerer<Services>) -> DbResult<()>,
    ) -> DbResult<Arc<Program>> {
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 1000);
        let mut ctx = CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        run(&mut ctx, &mut WhereLowerer(Services::default()))?;
        op(&mut ctx, Opcode::Halt, [ZERO; 3])?;
        let tail = ctx.into_tail();
        Ok(state
            .finish(b"", tail, false, false, false)?
            .unwrap()
            .program)
    }

    pub(crate) fn target(name: &[u8]) -> SrcList {
        SrcList(vec![SrcItem {
            name: Some(name.into()),
            ..SrcItem::default()
        }])
    }

    pub(crate) fn delete(
        host: &mut Host,
        name: &[u8],
        predicate: Option<Expr>,
    ) -> DbResult<Arc<Program>> {
        compile(host, |ctx, lowerer| {
            delete_from(
                ctx,
                lowerer,
                target(name),
                predicate,
                ExprList::default(),
                None,
                None,
            )
        })
    }

    #[test]
    fn outer_delete_writes_back_autoincrement_tracked_in_its_statement() {
        let mut host = Host::new();
        host.schema.sequence_table = Some(CHILD);
        host.child.name = b"sqlite_sequence".as_slice().into();
        host.child.columns = vec![
            column(b"name", Affinity::Blob),
            column(b"seq", Affinity::Blob),
        ];
        host.child.non_virtual_columns = 2;
        let program = compile(&mut host, |ctx, lowerer| {
            ctx.track_root_autoincrement(DbId::MAIN, PARENT)?;
            delete_from(
                ctx,
                lowerer,
                target(b"p"),
                None,
                ExprList::default(),
                None,
                None,
            )
        })
        .unwrap();
        let ops = program.instructions();
        let clear = ops
            .iter()
            .position(|op| op.opcode == Opcode::Clear)
            .unwrap();
        assert!(ops[clear + 1..]
            .iter()
            .any(|op| op.opcode == Opcode::Insert));
    }

    pub(crate) fn column(name: &[u8], affinity: Affinity) -> Column {
        Column {
            name: name.into(),
            name_hash: str_i_hash(Some(name)),
            affinity,
            standard_type: ColumnType::Custom,
            declared_type: None,
            collation: None,
            not_null: ConflictAction::None,
            size_estimate: 1,
            default_index: None,
            flags: ColumnFlags::default(),
        }
    }

    pub(crate) mod execution {
        use super::*;
        use core::sqliteint::ChangeOp;
        use storage::btmutex::{BtreeGuard, BtreeLocks};
        use storage::btree::{
            cursor::{close_cursor, open_cursor_locked},
            mutation::{self, InsertHint},
            page::IndexRecordOps,
            transaction::{begin_transaction, open, BeginOptions},
            BtCursor, Btree, BtreePayload, CursorPosition, TransactionRequest, BTREE_BLOBKEY,
            BTREE_INTKEY, BTREE_MEMORY, BTREE_SCHEMA_VERSION, BTREE_WRCSR,
        };
        use vfs::{os::OpenFlags, os_unix::part_02::UnixVfs};
        use vm::exec::exit::AbortError;
        use vm::exec::sorter_index_schema::{
            DdlActivity, DeferredForeignKeys, IndexAccess, IndexFallback, IndexRecords,
            IndexSourceRun, IntegrityAccess, SchemaObject as VmSchemaObject, SorterIndexSchemaHost,
            SqlExecOptions,
        };
        use vm::vdbe::{
            AdmittedTree, AutocommitChange, BtreeSource, ChangeSite, HaltContext, HaltOutcome,
            LockedRun, PreUpdateInput, PreUpdateRecord, Step, TransactionCursorHost,
            TransactionCursorServices, TransactionState, TriggerCounters, VirtualCursorId, VirtualTransaction,
            VirtualInRun, VmHost, VmState,
        };
        use vm::vdbeaux::part_01::PreparedCode;
        use vm::vdbeaux::part_02::{record_compare, record_unpack};
        use vm::vdbeint::{IndexSorterCursor, SorterHost};
        use vm::vdbesort::{SorterCollation, SorterConfig, VdbeSorter};

        pub(crate) trait AlterExecution {
            fn invoke(
                &mut self,
                function: &FuncDef,
                args: &[FunctionValue<'_>],
            ) -> DbResult<Option<Value>>;
            fn reload_schema(&mut self, db: DbId, flags: u16, rows: &[Vec<u8>]) -> DbResult<usize>;
        }
        type BinaryCompare = fn(&[u8], &[u8]) -> Ordering;
        type VirtualInCalls = Vec<Vec<Value>>;
        type PreupdateEvent = (ChangeOp, TableId, usize);

        #[derive(Default)]
        struct VirtualInScan {
            arguments: VirtualInCalls,
            candidates: std::vec::IntoIter<i64>,
        }

        struct Runtime<'a> {
            tree: &'a mut Btree,
            guard: &'a BtreeGuard<'a>,
            schema: &'a Schema,
            interrupt: InterruptFlag,
            counters: TriggerCounters,
            transactions: TransactionState,
            uses_statement_journal: bool,
            fk: DeferredForeignKeys,
            alter: Option<&'a mut dyn AlterExecution>,
            temp: Option<(&'a mut Btree, &'a BtreeGuard<'a>, &'a Schema)>,
            transient: Option<(&'a mut Btree, &'a BtreeGuard<'a>)>,
            virtual_row: Option<(VirtualTableId, bool)>,
            virtual_in: Option<VirtualInScan>,
            virtual_updates: Vec<Vec<Option<i64>>>,
            preupdate: Option<Vec<PreupdateEvent>>,
            binary_compare: BinaryCompare,
        }

        impl VmHost for Runtime<'_> {
            fn interrupt_flag(&self) -> &InterruptFlag {
                &self.interrupt
            }
            fn with_btree_locks(&mut self, _: DbMask, run: &mut LockedRun<'_>) -> DbResult<()> {
                run(self);
                Ok(())
            }
            fn transaction_cursor_host(&mut self) -> DbResult<&mut dyn TransactionCursorHost> {
                Ok(self)
            }
            fn sorter_index_schema_host(&mut self) -> DbResult<&mut dyn SorterIndexSchemaHost> {
                Ok(self)
            }
            fn sorter_host(&mut self) -> DbResult<&mut dyn SorterHost> {
                Ok(self)
            }
            fn btree(&mut self, source: BtreeSource) -> DbResult<(&mut Btree, &BtreeGuard<'_>)> {
                match source {
                    BtreeSource::Database(DbId::MAIN) => Ok((self.tree, self.guard)),
                    BtreeSource::Database(DbId::TEMP) => {
                        let (tree, guard, _) = self.temp.as_mut().expect("temporary schema fixture");
                        Ok((tree, guard))
                    }
                    BtreeSource::Transient(id) => {
                        let (tree, guard) = self.transient.as_mut().expect("transient test tree");
                        assert_eq!(id, tree.id());
                        Ok((tree, guard))
                    }
                    _ => panic!("unexpected B-tree source"),
                }
            }
            fn open_transient_btree(&mut self, _: u8) -> DbResult<storage::btmutex::BtreeId> {
                Ok(self.transient.as_ref().expect("transient test tree").0.id())
            }
            fn with_btree_source(&mut self, _: BtreeSource, run: &mut LockedRun<'_>) -> DbResult<()> {
                run(self);
                Ok(())
            }
            fn close_btree_cursor(
                &mut self,
                source: BtreeSource,
                cursor: BtCursor,
            ) -> DbResult<()> {
                let (tree, guard) = self.btree(source)?;
                close_cursor(tree, guard, cursor).map(drop)
            }
            fn resolve_collation(
                &mut self,
                name: &[u8],
                encoding: Encoding,
            ) -> DbResult<ResolvedCollation<'_>> {
                assert_eq!(encoding, Encoding::Utf8);
                if name.eq_ignore_ascii_case(b"NOCASE") {
                    return Ok(nocase());
                }
                assert!(name.eq_ignore_ascii_case(b"BINARY"));
                Ok(ResolvedCollation {
                    compare: &self.binary_compare,
                    ..binary()
                })
            }
            fn schema(&self, db: DbId) -> DbResult<&Schema> {
                match db {
                    DbId::MAIN => Ok(self.schema),
                    DbId::TEMP => Ok(self.temp.as_ref().expect("temporary schema fixture").2),
                    _ => panic!("unexpected schema {db:?}"),
                }
            }
            fn expire_statements(&mut self, current_only: bool, deferred: bool) -> DbResult<()> {
                assert!(current_only && deferred);
                Ok(())
            }
            fn invoke_internal_scalar(
                &mut self,
                function: &FuncDef,
                args: &[FunctionValue<'_>],
            ) -> DbResult<Option<Value>> {
                self.alter.as_mut().map_or(Ok(None), |alter| alter.invoke(function, args))
            }
            fn trigger_counters(&self) -> TriggerCounters {
                self.counters
            }
            fn publish_trigger_changes(&mut self, changes: i64) {
                self.counters.changes = changes;
            }
            fn restore_trigger_counters(&mut self, counters: TriggerCounters) {
                self.counters = counters;
            }
            fn finish_statement(&mut self, halt: HaltContext<'_>) -> HaltOutcome {
                if let Some(token) = halt.statement_journal {
                    let index = i32::try_from(token.get() - 1).unwrap();
                    if halt.error.is_some() {
                        assert_eq!(halt.action, ConflictAction::Abort);
                        if let Err(error) =
                            self.apply_savepoint(DbId::MAIN, SavepointOp::Rollback, index)
                        {
                            return HaltOutcome::ReplaceError(error);
                        }
                    }
                    if let Err(error) =
                        self.apply_savepoint(DbId::MAIN, SavepointOp::Release, index)
                    {
                        return HaltOutcome::ReplaceError(error);
                    }
                    self.transactions.statements -= 1;
                }
                self.counters.changes = halt.changes;
                HaltOutcome::Complete
            }
            fn virtual_transaction(&mut self, effect: VirtualTransaction) -> DbResult<()> {
                match effect {
                    VirtualTransaction::Begin(Some(id)) => assert_eq!(self.virtual_row.unwrap().0, id),
                    VirtualTransaction::Savepoint { .. } => {}
                    _ => panic!("unexpected virtual transaction: {effect:?}"),
                }
                Ok(())
            }
            fn open_virtual_cursor(&mut self, table: VirtualTableId) -> DbResult<VirtualCursorId> {
                assert_eq!(self.virtual_row.unwrap().0, table);
                Ok(VirtualCursorId(1))
            }
            fn virtual_filter(
                &mut self, cursor: VirtualCursorId, index: i32, _: Option<&[u8]>, args: &mut [Mem<'static>],
            ) -> DbResult<()> {
                assert_eq!(cursor, VirtualCursorId(1));
                if let Some(scan) = &mut self.virtual_in {
                    assert_eq!(index, 41);
                    let [arg] = args else { panic!("expected a scalar IN argument") };
                    assert!(!arg.is_null());
                    let key = arg.int_value();
                    scan.arguments.push(vec![std::mem::take(arg).into_value()?]);
                    arg.set_int64(key);
                    scan.candidates = vec![key].into_iter();
                }
                self.virtual_row.as_mut().unwrap().1 = false;
                Ok(())
            }
            fn virtual_filter_with_in(
                &mut self, cursor: VirtualCursorId, index: i32, _: Option<&[u8]>,
                args: &mut [Mem<'static>], read: &mut VirtualInRun<'_>,
            ) -> DbResult<()> {
                assert_eq!((cursor, index), (VirtualCursorId(1), 41));
                let [list] = args else { panic!("expected an all-at-once IN argument") };
                let mut value = self.make_cell();
                let mut values = Vec::new();
                let mut candidates = Vec::new();
                let mut first = true;
                while read(self, list, first, &mut value)? {
                    if !value.is_null() {
                        candidates.push(value.as_integer().expect("expected an integer IN value"));
                    }
                    values.push(std::mem::take(&mut value).into_value()?);
                    first = false;
                }
                let scan = self.virtual_in.as_mut().expect("expected an IN scan");
                scan.candidates = candidates.into_iter();
                scan.arguments.push(values);
                Ok(())
            }
            fn virtual_column(
                &mut self, cursor: VirtualCursorId, column: i32, no_change: bool,
                output: &mut Mem<'static>,
            ) -> DbResult<()> {
                assert_eq!((cursor, column, no_change), (VirtualCursorId(1), 0, false));
                output.set_int64(self.virtual_in.as_ref().unwrap().candidates.as_slice()[0]);
                Ok(())
            }
            fn virtual_eof(&mut self, cursor: VirtualCursorId) -> DbResult<bool> {
                assert_eq!(cursor, VirtualCursorId(1));
                if let Some(scan) = &self.virtual_in {
                    return Ok(scan.candidates.as_slice().is_empty());
                }
                Ok(self.virtual_row.unwrap().1)
            }
            fn virtual_next(&mut self, cursor: VirtualCursorId) -> DbResult<()> {
                assert_eq!(cursor, VirtualCursorId(1));
                if let Some(scan) = &mut self.virtual_in {
                    assert!(scan.candidates.next().is_some());
                    return Ok(());
                }
                self.virtual_row.as_mut().unwrap().1 = true;
                Ok(())
            }
            fn virtual_rowid(&mut self, cursor: VirtualCursorId) -> DbResult<i64> {
                assert!(!self.virtual_eof(cursor)?);
                Ok(1)
            }
            fn close_virtual_cursor_with_status(&mut self, cursor: VirtualCursorId) -> DbResult<ResultCode> {
                assert_eq!(cursor, VirtualCursorId(1));
                Ok(ResultCode::OK)
            }
            fn virtual_update(
                &mut self, table: VirtualTableId, args: &mut [Mem<'static>], conflict: ConflictAction,
            ) -> DbResult<(bool, Result<i64, AbortError>)> {
                assert_eq!(self.virtual_row.unwrap().0, table);
                assert_eq!(conflict, ConflictAction::Abort);
                self.virtual_updates.push(args.iter().map(Mem::as_integer).collect());
                Ok((false, Ok(0)))
            }
        }

        pub(crate) fn memory_sorter(
            key: Arc<KeyInfo>,
            stable_prefix: Option<std::num::NonZeroU16>,
            collation: Arc<SorterCollation>,
        ) -> DbResult<Box<dyn IndexSorterCursor>> {
            Ok(Box::new(VdbeSorter::new(
                key,
                stable_prefix,
                SorterConfig {
                    temp_in_memory: true,
                    ..SorterConfig::default()
                },
                Arc::new(UnixVfs::default()),
                Some(collation),
            )?))
        }

        impl SorterHost for Runtime<'_> {
            fn open_sorter(
                &mut self,
                key: Arc<KeyInfo>,
                stable_prefix: Option<std::num::NonZeroU16>,
            ) -> DbResult<Box<dyn IndexSorterCursor>> {
                memory_sorter(
                    key,
                    stable_prefix,
                    Arc::new(|name, encoding, left, right| {
                        assert_eq!((name, encoding), (b"BINARY".as_slice(), Encoding::Utf8));
                        Ok(left.bytes.cmp(right.bytes))
                    }),
                )
            }
        }

        impl TransactionCursorHost for Runtime<'_> {
            fn transaction_cursor_services(
                &mut self,
            ) -> DbResult<&mut dyn TransactionCursorServices> {
                Ok(self)
            }
        }
        impl TransactionCursorServices for Runtime<'_> {
            fn transaction_state(&mut self) -> &mut TransactionState {
                &mut self.transactions
            }
            fn begin_database(
                &mut self,
                db: DbId,
                mode: TransactionRequest,
            ) -> DbResult<Option<i32>> {
                let (tree, guard) = self.btree(BtreeSource::Database(db))?;
                let mut cookie = 0;
                begin_transaction(
                    tree,
                    guard,
                    mode,
                    Some(&mut cookie),
                    BeginOptions::default(),
                )?;
                Ok(Some(cookie as i32))
            }
            fn uses_statement_journal(&self) -> bool {
                self.uses_statement_journal
            }
            fn remember_statement_constraints(&mut self, _: NonZeroU32, deferred: (i64, i64)) {
                assert_eq!(deferred, (0, 0));
            }
            fn apply_savepoint(&mut self, db: DbId, op: SavepointOp, index: i32) -> DbResult<()> {
                assert_eq!(db, DbId::MAIN);
                storage::btree::transaction::savepoint(self.tree, self.guard, op, index)
            }
            fn expired(&self) -> bool {
                false
            }
            fn has_pre_update_hook(&self) -> bool {
                self.preupdate.is_some()
            }
            fn has_update_hook(&self) -> bool {
                false
            }
            fn trigger_depth(&self) -> usize {
                0
            }
            fn pre_update(
                &mut self,
                site: &ChangeSite,
                _: Option<PreUpdateRecord<'_>>,
                _: Option<PreUpdateInput<'_>>,
            ) -> DbResult<()> {
                self.preupdate
                    .as_mut()
                    .expect("preupdate hook is not enabled")
                    .push((site.operation, site.table, site.trigger_depth));
                Ok(())
            }
            fn set_last_insert_rowid(&mut self, rowid: i64) {
                self.counters.last_rowid = rowid;
            }
            fn btree_with_interrupt(
                &mut self,
                source: BtreeSource,
            ) -> DbResult<(AdmittedTree<'_>, &InterruptFlag)> {
                let admitted = match source {
                    BtreeSource::Database(DbId::MAIN) => (&*self.tree, self.guard),
                    BtreeSource::Database(DbId::TEMP) => {
                        let (tree, guard, _) = self.temp.as_ref().expect("temporary schema fixture");
                        (&**tree, *guard)
                    }
                    _ => panic!("unexpected B-tree source {source:?}"),
                };
                Ok((admitted, &self.interrupt))
            }
            fn schema_parse_active(&self) -> bool {
                assert!(self.alter.is_some(), "unexpected schema cookie write");
                false
            }
            fn schema_cookie_written(&mut self, db: DbId, cookie: i32) {
                let (tree, guard) = self.btree(BtreeSource::Database(db)).unwrap();
                assert_eq!(mutation::get_meta(tree, guard, BTREE_SCHEMA_VERSION).unwrap(), cookie as u32);
            }
            unused! {
                [&mut] fn check_deferred_foreign_keys() -> DbResult<()>;
                [&mut] fn rollback_all(ResultCode);
                [&mut] fn stage_autocommit(AutocommitChange);
                [&mut] fn trip_savepoint_cursors(DbId, ResultCode, bool) -> DbResult<()>;
                [&mut] fn expire_and_reset_schemas() -> DbResult<()>;
                [&mut] fn expire_on_schema_mismatch();
                [&mut] fn file_format_written(DbId, u8);
                [&mut] fn expire_for_temp_cookie();
                [&mut] fn btree_pair(BtreeSource, BtreeSource) -> DbResult<(AdmittedTree<'_>, AdmittedTree<'_>)>;
                [&mut] fn post_update(&ChangeSite);
            }
        }
        impl SorterIndexSchemaHost for Runtime<'_> {
            fn with_index_source(
                &mut self,
                _: BtreeSource,
                run: &mut IndexSourceRun<'_>,
            ) -> DbResult<()> {
                run(self);
                Ok(())
            }
            fn index_access(&mut self, source: BtreeSource) -> DbResult<IndexAccess<'_>> {
                let (tree, guard) = self.btree(source)?;
                Ok(IndexAccess {
                    tree,
                    guard,
                    records: &Records,
                })
            }
            fn fk_counters(&mut self) -> &mut DeferredForeignKeys {
                &mut self.fk
            }
            fn trigger_depth_limit(&self) -> usize {
                10
            }
            fn length_limit(&self) -> usize {
                HARD_LIMITS[0] as usize
            }
            fn result_encoding(&self) -> Encoding {
                Encoding::Utf8
            }
            fn statement_expired(&self) -> bool {
                false
            }
            fn other_writer(&self, db: DbId, _: u32) -> DbResult<bool> {
                self.schema(db)?;
                assert!(self.alter.is_some(), "unexpected writer check");
                Ok(false) // The ALTER fixture admits only this VM.
            }
            fn ddl_activity(&self) -> DdlActivity {
                assert!(self.alter.is_some(), "unexpected schema operation");
                DdlActivity { readers: 1, ..DdlActivity::default() }
            }
            fn parse_schema(
                &mut self, db: DbId, filter: Option<&[u8]>, flags: u16, max: Option<u32>,
            ) -> DbResult<usize> {
                assert_eq!((filter, max), (None, None), "expected a full ALTER schema reload");
                let (tree, guard) = self.btree(BtreeSource::Database(db))?;
                let rows = AlterTree { tree, guard }.rows(1, None);
                self.alter.as_mut().expect("ALTER schema fixture").reload_schema(db, flags, &rows)
            }
            unused! {
                [&mut] fn integrity_access(DbId, i32) -> DbResult<IntegrityAccess<'_>>;
                [&] fn index_fallback(IndexId) -> DbResult<IndexFallback>;
                [&mut] fn root_page_moved(DbId, u32, u32) -> DbResult<()>;
                [&mut] fn sql_exec(&[u8], SqlExecOptions) -> DbResult<()>;
                [&mut] fn reset_all_schemas_and_expire();
                [&mut] fn load_analysis(DbId) -> DbResult<()>;
                [&mut] fn unlink_schema_object(DbId, VmSchemaObject, &[u8]) -> DbResult<()>;
                [&] fn writable_schema() -> bool;
            }
        }

        fn compare_index_record(record: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
            record_compare(record, key, &mut |name, encoding, left, right| {
                assert_eq!((name, encoding), (b"BINARY".as_slice(), Encoding::Utf8));
                Ok(left.bytes.cmp(right.bytes))
            })
        }

        struct Records;
        impl IndexRecords for Records {
            fn unpack(
                &self,
                key: &KeyInfo,
                record: &[u8],
                limit: usize,
                out: &mut Vec<Value>,
            ) -> DbResult<()> {
                record_unpack(key, record, out)?;
                out.truncate(limit);
                Ok(())
            }
            fn compare(&self, record: &[u8], key: &mut UnpackedRecord<'_>) -> DbResult<Ordering> {
                compare_index_record(record, key)
            }
            unused! { [&] fn equal_field(&KeyInfo, usize, &Value, &Value) -> DbResult<bool>; }
        }

        pub(crate) fn cascade_rows(host: &mut Host, program: Arc<Program>) {
            let key = host
                .index_key_info(&mut Parse::default(), DbId::MAIN, INDEX)
                .unwrap();
            let mut locks = BtreeLocks::default();
            let mut tree = open(
                &mut locks,
                Arc::new(UnixVfs::default()),
                None,
                BTREE_MEMORY,
                OpenFlags::READ_WRITE | OpenFlags::CREATE,
            )
            .unwrap();
            let guard = tree.enter(&locks).unwrap();
            begin_transaction(
                &mut tree,
                &guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default(),
            )
            .unwrap();

            let parent = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
            let index = mutation::create_table(&tree, &guard, BTREE_BLOBKEY).unwrap();
            let child = mutation::create_table(&tree, &guard, BTREE_INTKEY).unwrap();
            assert_eq!(host.parent.root, SchemaRoot::Page(parent));
            assert_eq!(host.index.as_ref().unwrap().root, SchemaRoot::Page(index));
            assert_eq!(host.child.root, SchemaRoot::Page(child));

            let hint = InsertHint {
                flags: 0,
                seek: Ordering::Equal,
            };
            // Parent key '1', matching INTEGER 1, and an unrelated NULL child key.
            for (root, rows) in [
                (parent, &[(1, &[2, 15, b'1'][..])][..]),
                (child, &[(1, &[2, 9][..]), (2, &[2, 0][..])][..]),
            ] {
                let mut cursor =
                    open_cursor_locked(&tree, &guard, root, BTREE_WRCSR, None).unwrap();
                for &(rowid, data) in rows {
                    mutation::insert(
                        &mut tree,
                        &guard,
                        &mut cursor,
                        &BtreePayload::Table {
                            rowid,
                            data,
                            zero_tail: 0,
                        },
                        hint,
                        None,
                    )
                    .unwrap();
                }
                close_cursor(&tree, &guard, cursor).unwrap();
            }
            let encoded_key = &[3, 15, 9, b'1'];
            let mut unpacked = Vec::new();
            record_unpack(&key, encoded_key, &mut unpacked).unwrap();
            let mut cursor =
                open_cursor_locked(&tree, &guard, index, BTREE_WRCSR, Some(key)).unwrap();
            mutation::insert(
                &mut tree,
                &guard,
                &mut cursor,
                &BtreePayload::Index {
                    encoded_key,
                    unpacked_key: &unpacked,
                },
                hint,
                Some(IndexRecordOps {
                    unpack: &mut record_unpack,
                    compare: &mut compare_index_record,
                }),
            )
            .unwrap();
            close_cursor(&tree, &guard, cursor).unwrap();

            let mut runtime = Runtime {
                tree: &mut tree,
                guard: &guard,
                schema: &host.schema,
                interrupt: InterruptFlag::default(),
                counters: TriggerCounters::default(),
                transactions: TransactionState::default(),
                uses_statement_journal: false,
                fk: DeferredForeignKeys::default(),
                alter: None,
                temp: None,
                transient: None,
                virtual_row: None,
                virtual_in: None,
                virtual_updates: Vec::new(),
                preupdate: Some(Vec::new()),
                binary_compare: <[u8]>::cmp,
            };
            let mut vm = VmState::new(program, &runtime).unwrap();
            let Step::Row(row) = vm.step(&mut runtime).unwrap() else {
                panic!("expected DELETE count")
            };
            assert_eq!(row[0].int_value(), 1);
            assert!(matches!(vm.step(&mut runtime).unwrap(), Step::Done));
            assert_eq!(runtime.counters.changes, 1);
            assert_eq!(
                runtime.preupdate.as_deref().unwrap(),
                [(ChangeOp::Delete, PARENT, 0), (ChangeOp::Delete, CHILD, 1)]
            );

            let mut remaining = open_cursor_locked(&tree, &guard, child, 0, None).unwrap();
            assert_eq!(remaining.first(&tree, &guard).unwrap(), CursorPosition::Row);
            assert_eq!(remaining.integer_key(&tree, &guard).unwrap(), 2);
            assert_eq!(
                remaining.next(&tree, &guard, 0, None).unwrap(),
                CursorPosition::End
            );
            close_cursor(&tree, &guard, remaining).unwrap();
        }

        pub(super) fn check_trigger_preupdate(host: &Host, program: Arc<Program>) {
            with_runtime(&host.schema, &[BTREE_INTKEY; 3], false, |runtime| {
                let SchemaRoot::Page(root) = host.parent.root else {
                    panic!("expected the parent table's root page");
                };
                AlterTree {
                    tree: runtime.tree,
                    guard: runtime.guard,
                }
                .seed(root, None, &[vec![1]]);
                runtime.preupdate = Some(Vec::new());
                run_program(runtime, program, |_| panic!("unexpected DELETE result row"))?;
                assert_eq!(
                    runtime.preupdate.as_deref().unwrap(),
                    [(ChangeOp::Insert, CHILD, 1), (ChangeOp::Delete, PARENT, 0)]
                );
                Ok(())
            })
            .unwrap();
        }

        pub(crate) fn run_dml(
            schema: &Schema,
            roots: &[u8],
            programs: impl IntoIterator<Item = Arc<Program>>,
        ) -> DbResult<Vec<Vec<i64>>> {
            with_runtime(schema, roots, false, |runtime| {
                let mut rows = Vec::new();
                for program in programs {
                    run_program(runtime, program, |row| {
                        rows.push(row.iter().map(Mem::int_value).collect());
                        Ok(())
                    })?;
                }
                Ok(rows)
            })
        }

        pub(crate) fn query_values(schema: &Schema, code: PreparedCode) -> DbResult<Vec<Vec<Value>>> {
            run_query_programs(schema, &[BTREE_INTKEY], [code.program], <[u8]>::cmp)
        }

        pub(crate) fn run_query_programs(
            schema: &Schema,
            roots: &[u8],
            programs: impl IntoIterator<Item = Arc<Program>>,
            binary_compare: BinaryCompare,
        ) -> DbResult<Vec<Vec<Value>>> {
            with_runtime(schema, roots, true, |runtime| {
                runtime.binary_compare = binary_compare;
                let mut rows = Vec::new();
                for program in programs {
                    run_program(runtime, program, |row| {
                        rows.push(
                            row.iter_mut()
                                .map(|cell| std::mem::take(cell).into_value())
                                .collect::<DbResult<_>>()?,
                        );
                        Ok(())
                    })?;
                }
                Ok(rows)
            })
        }

        pub(crate) fn run_in_transaction(
            schema: &Schema,
            programs: impl IntoIterator<Item = (PreparedCode, ResultCode)>,
        ) -> DbResult<Vec<Vec<i64>>> {
            with_runtime(schema, &[BTREE_INTKEY], false, |runtime| {
                runtime.transactions.autocommit = false;
                let mut rows = Vec::new();
                for (code, expected) in programs {
                    runtime.uses_statement_journal = code.uses_statement_journal;
                    let result = run_program(runtime, code.program, |row| {
                        rows.push(row.iter().map(Mem::int_value).collect());
                        Ok(())
                    });
                    assert_eq!(
                        result.as_ref().map_or_else(|error| error.code, |()| ResultCode::OK),
                        expected,
                        "{result:?}"
                    );
                    assert_eq!(runtime.transactions.statements, 0);
                }
                Ok(rows)
            })
        }

        pub(crate) fn run_virtual_in(
            schema: &Schema,
            instance: VirtualTableId,
            program: Arc<Program>,
        ) -> DbResult<(Vec<i64>, VirtualInCalls)> {
            with_runtime(schema, &[], true, |runtime| {
                runtime.virtual_row = Some((instance, false));
                runtime.virtual_in = Some(VirtualInScan::default());
                let mut rows = Vec::new();
                run_program(runtime, program, |row| {
                    let [value] = row else { panic!("expected one virtual-table result column") };
                    rows.push(value.as_integer().expect("expected integer result"));
                    Ok(())
                })?;
                Ok((rows, runtime.virtual_in.take().unwrap().arguments))
            })
        }

        pub(crate) fn run_virtual_update(
            schema: &Schema,
            instance: VirtualTableId,
            seed: Arc<Program>,
            update: Arc<Program>,
        ) -> DbResult<Vec<Vec<Option<i64>>>> {
            with_runtime(schema, &[BTREE_INTKEY], true, |runtime| {
                run_program(runtime, seed, |_| panic!("unexpected row from setup"))?;
                runtime.virtual_row = Some((instance, false));
                run_program(runtime, update, |_| panic!("unexpected row from UPDATE"))?;
                Ok(std::mem::take(&mut runtime.virtual_updates))
            })
        }

        pub(crate) fn run_virtual_delete(
            schema: &Schema,
            instance: VirtualTableId,
            program: Arc<Program>,
        ) -> DbResult<Vec<Vec<Option<i64>>>> {
            with_runtime(schema, &[], true, |runtime| {
                runtime.virtual_row = Some((instance, false));
                runtime.virtual_in = Some(VirtualInScan::default());
                run_program(runtime, program, |_| panic!("unexpected row from DELETE"))?;
                Ok(std::mem::take(&mut runtime.virtual_updates))
            })
        }

        fn run_program(
            runtime: &mut Runtime<'_>,
            program: Arc<Program>,
            mut row: impl FnMut(&mut [Mem<'static>]) -> DbResult<()>,
        ) -> DbResult<()> {
            let mut vm = VmState::new(program, runtime)?;
            loop {
                match vm.step(runtime)? {
                    Step::Row(cells) => row(cells)?,
                    Step::Done => return Ok(()),
                    Step::Busy(error) | Step::Reprepare(error) => return Err(error),
                }
            }
        }

        fn with_runtime<T>(
            schema: &Schema,
            roots: &[u8],
            needs_transient: bool,
            run: impl FnOnce(&mut Runtime<'_>) -> DbResult<T>,
        ) -> DbResult<T> {
            let mut locks = BtreeLocks::default();
            let mut tree = open(
                &mut locks,
                Arc::new(UnixVfs::default()),
                None,
                BTREE_MEMORY,
                OpenFlags::READ_WRITE | OpenFlags::CREATE,
            )?;
            let mut transient = if needs_transient {
                Some(open(
                    &mut locks,
                    Arc::new(UnixVfs::default()),
                    None,
                    BTREE_MEMORY,
                    OpenFlags::READ_WRITE | OpenFlags::CREATE,
                )?)
            } else {
                None
            };
            let mut transient = if let Some(tree) = &mut transient {
                let guard = tree.enter(&locks)?;
                begin_transaction(tree, &guard, TransactionRequest::Write, None, BeginOptions::default())?;
                Some((tree, guard))
            } else {
                None
            };
            let guard = tree.enter(&locks)?;
            begin_transaction(
                &mut tree,
                &guard,
                TransactionRequest::Write,
                None,
                BeginOptions::default(),
            )?;
            for (position, &flags) in roots.iter().enumerate() {
                assert_eq!(
                    mutation::create_table(&tree, &guard, flags)?,
                    position as u32 + 2
                );
            }
            let mut runtime = Runtime {
                tree: &mut tree,
                guard: &guard,
                schema,
                interrupt: InterruptFlag::default(),
                counters: TriggerCounters::default(),
                transactions: TransactionState::default(),
                uses_statement_journal: false,
                fk: DeferredForeignKeys::default(),
                alter: None,
                temp: None,
                transient: transient.as_mut().map(|(tree, guard)| (&mut **tree, &*guard)),
                virtual_row: None,
                virtual_in: None,
                virtual_updates: Vec::new(),
                preupdate: None,
                binary_compare: <[u8]>::cmp,
            };
            run(&mut runtime)
        }

        struct AlterTree<'a> {
            tree: &'a mut Btree,
            guard: &'a BtreeGuard<'a>,
        }

        impl AlterTree<'_> {
            fn seed(&mut self, root: u32, key: Option<Arc<KeyInfo>>, rows: &[Vec<u8>]) {
                let mut cursor =
                    open_cursor_locked(self.tree, self.guard, root, BTREE_WRCSR, key.clone()).unwrap();
                let hint = InsertHint { flags: 0, seek: Ordering::Equal };
                for (i, data) in rows.iter().enumerate() {
                    if let Some(key) = &key {
                        let mut unpacked = Vec::new();
                        record_unpack(key, data, &mut unpacked).unwrap();
                        let payload = BtreePayload::Index { encoded_key: data, unpacked_key: &unpacked };
                        let ops = IndexRecordOps {
                            unpack: &mut record_unpack,
                            compare: &mut compare_index_record,
                        };
                        mutation::insert(self.tree, self.guard, &mut cursor, &payload, hint, Some(ops)).unwrap();
                    } else {
                        let payload = BtreePayload::Table { rowid: (i + 1) as i64, data, zero_tail: 0 };
                        mutation::insert(self.tree, self.guard, &mut cursor, &payload, hint, None).unwrap();
                    }
                }
                close_cursor(self.tree, self.guard, cursor).unwrap();
            }

            fn rows(&mut self, root: u32, key: Option<Arc<KeyInfo>>) -> Vec<Vec<u8>> {
                let mut cursor = open_cursor_locked(self.tree, self.guard, root, 0, key).unwrap();
                let mut rows = Vec::new();
                let mut pos = cursor.first(self.tree, self.guard).unwrap();
                while pos == CursorPosition::Row {
                    let mut data = vec![0; cursor.payload_size(self.tree, self.guard).unwrap() as usize];
                    cursor.read_payload(self.tree, self.guard, 0, &mut data).unwrap();
                    rows.push(data);
                    pos = cursor.next(self.tree, self.guard, 0, None).unwrap();
                }
                close_cursor(self.tree, self.guard, cursor).unwrap();
                rows
            }
        }

        pub(crate) fn with_alter_records(
            host: &Host,
            program: Arc<Program>,
            key: Option<Arc<KeyInfo>>,
            schema_rows: &[Vec<u8>],
            table_rows: &[Vec<u8>],
            alter: &mut impl AlterExecution,
            verify: impl FnOnce(DbResult<()>, Vec<Vec<u8>>, Vec<Vec<u8>>),
        ) {
            let mut locks = BtreeLocks::default();
            let mut tree = open(
                &mut locks,
                Arc::new(UnixVfs::default()),
                None,
                BTREE_MEMORY,
                OpenFlags::READ_WRITE | OpenFlags::CREATE,
            )
            .unwrap();
            let mut temp = host.temp_schema.as_ref().map(|schema| {
                let temp = open(
                    &mut locks,
                    Arc::new(UnixVfs::default()),
                    None,
                    BTREE_MEMORY,
                    OpenFlags::READ_WRITE | OpenFlags::CREATE,
                ).unwrap();
                (temp, schema)
            });
            let mut transient = open(
                &mut locks,
                Arc::new(UnixVfs::default()),
                None,
                BTREE_MEMORY,
                OpenFlags::READ_WRITE | OpenFlags::CREATE,
            ).unwrap();
            let transient_guard = transient.enter(&locks).unwrap();
            begin_transaction(
                &mut transient, &transient_guard, TransactionRequest::Write, None, BeginOptions::default(),
            ).unwrap();
            let mut temp = temp.as_mut().map(|(temp, schema)| {
                let guard = temp.enter(&locks).unwrap();
                begin_transaction(temp, &guard, TransactionRequest::Write, None, BeginOptions::default()).unwrap();
                (temp, guard, *schema)
            });
            let guard = tree.enter(&locks).unwrap();
            begin_transaction(&mut tree, &guard, TransactionRequest::Write, None, BeginOptions::default()).unwrap();
            let root = mutation::create_table(
                &tree, &guard, if key.is_some() { BTREE_BLOBKEY } else { BTREE_INTKEY },
            ).unwrap();
            assert_eq!(host.parent.root, SchemaRoot::Page(root));
            let mut fixture = AlterTree { tree: &mut tree, guard: &guard };
            fixture.seed(1, None, schema_rows);
            fixture.seed(root, key.clone(), table_rows);

            let result = {
                let mut runtime = Runtime {
                    tree: &mut tree,
                    guard: &guard,
                    schema: &host.schema,
                    interrupt: InterruptFlag::default(),
                    counters: TriggerCounters::default(),
                    transactions: TransactionState::default(),
                    uses_statement_journal: false,
                    fk: DeferredForeignKeys::default(),
                    alter: Some(alter),
                    temp: temp.as_mut().map(|(tree, guard, schema)| (&mut **tree, &*guard, *schema)),
                    transient: Some((&mut transient, &transient_guard)),
                    virtual_row: None,
                    virtual_in: None,
                    virtual_updates: Vec::new(),
                    preupdate: None,
                    binary_compare: <[u8]>::cmp,
                };
                let mut vm = VmState::new(program, &runtime).unwrap();
                vm.step(&mut runtime).map(|step| assert!(matches!(step, Step::Done)))
            };
            let mut fixture = AlterTree { tree: &mut tree, guard: &guard };
            verify(result, fixture.rows(1, None), fixture.rows(root, key));
        }
    }

    #[test]
    fn delete_propagates_the_authorizers_exact_prepare_error() {
        let denied = DbError::new(ResultCode::AUTH, "not authorized");
        let invalid = DbError::new(ResultCode::ERROR, "authorizer malfunction");
        for (decision, expected) in [
            (Ok(AuthorizerDecision::Deny), denied),
            (Err(invalid.clone()), invalid),
        ] {
            let mut host = Host::new();
            host.delete_auth = Some(decision);
            assert_eq!(delete(&mut host, b"p", None).err().unwrap(), expected);
        }
    }

    #[test]
    fn preupdate_hook_and_authorizer_ignore_disable_truncate() {
        let mut host = Host::new();
        let program = delete(&mut host, b"p", None).unwrap();
        let contains =
            |program: &Program, opcode| program.instructions().iter().any(|op| op.opcode == opcode);
        assert!(contains(&program, Opcode::Clear));
        assert!(!contains(&program, Opcode::Delete));
        host.preupdate = true;
        let program = delete(&mut host, b"p", None).unwrap();
        assert!(!contains(&program, Opcode::Clear));
        assert!(contains(&program, Opcode::Delete));
        host.preupdate = false;
        host.delete_auth = Some(Ok(AuthorizerDecision::Ignore));
        let program = delete(&mut host, b"p", None).unwrap();
        assert!(!contains(&program, Opcode::Clear));
        assert!(contains(&program, Opcode::Delete));
    }

    #[test]
    fn two_pass_without_rowid_delete_uses_the_packed_composite_key() {
        let mut host = Host::new();
        host.parent.flags.insert(TableFlags::WITHOUT_ROWID);
        host.parent.columns = vec![
            column(b"a", Affinity::Integer),
            column(b"b", Affinity::Text),
        ];
        host.parent.non_virtual_columns = 2;
        host.parent.indexes = vec![INDEX];
        let mut index = crate::fkey::tests::unique_index();
        index.kind = IndexKind::PrimaryKey;
        index.root = host.parent.root;
        index.columns.truncate(2);
        host.index = Some(index);
        // A BEFORE trigger prevents the multi-row one-pass optimization.
        install_before(&mut host, Vec::new());

        let program = delete(&mut host, b"p", None).unwrap();
        let ops = program.instructions();
        let open = ops
            .iter()
            .find(|i| i.opcode == Opcode::OpenEphemeral)
            .unwrap();
        let pack = ops.iter().find(|i| i.opcode == Opcode::MakeRecord).unwrap();
        let insert = ops.iter().find(|i| i.opcode == Opcode::IdxInsert).unwrap();
        let read_at = ops
            .iter()
            .position(|i| i.opcode == Opcode::RowData)
            .unwrap();
        let read = &ops[read_at];
        let seek = &ops[read_at + 1];
        assert_eq!(open.p2, Int(2));
        assert_eq!(pack.p2, Int(2));
        assert_eq!((insert.p1, insert.p2), (open.p1, pack.p3));
        assert_eq!(read.p1, open.p1);
        assert_eq!(seek.opcode, Opcode::NotFound);
        assert_eq!(seek.p3, read.p2);
        assert!(matches!(seek.p4, P4::Int32(0)));
        assert!(ops
            .iter()
            .any(|i| i.opcode == Opcode::Delete && i.p1 == seek.p1));
    }

    fn install_before(host: &mut Host, steps: Vec<TriggerStep>) {
        host.flags.insert(ConnectionFlags::ENABLE_TRIGGER);
        host.parent.triggers.push(BEFORE);
        host.before = Some(Trigger {
            name: b"before_delete".as_slice().into(),
            table: b"p".as_slice().into(),
            op: TriggerOp::Delete,
            timing: TriggerTiming::BEFORE,
            returning: false,
            next_select_id: 0,
            when: None,
            columns: None,
            schema: SCHEMA,
            table_schema: SCHEMA,
            steps,
        });
    }

    #[test]
    fn before_delete_that_removes_the_row_reseeks_and_skips_the_outer_delete() {
        use syntax::parse::{TK_DOT, TK_EQ, TK_ID};

        let id = |bytes| ast_affinity::expr(ExprOp::Token(TK_ID), Some(bytes)).unwrap();
        let mut old_rowid = Expr::new(ExprOp::Token(TK_DOT), ExprOrigin::Offset(0));
        ast_affinity::expr_attach_subtrees(&mut old_rowid, Some(id(b"old")), Some(id(b"rowid")));
        let mut predicate = Expr::new(ExprOp::Token(TK_EQ), ExprOrigin::Offset(0));
        ast_affinity::expr_attach_subtrees(&mut predicate, Some(id(b"rowid")), Some(old_rowid));
        let mut host = Host::new();
        install_before(
            &mut host,
            vec![TriggerStep {
                kind: TriggerStepKind::Delete {
                    predicate: Some(predicate),
                },
                target: Some(b"p".as_slice().into()),
                source: target(b"p"),
                conflict: ConflictAction::Default,
                span: Box::default(),
            }],
        );

        let program = delete(&mut host, b"p", None).unwrap();
        let ops = program.instructions();
        let call = ops
            .iter()
            .position(|i| i.opcode == Opcode::Program)
            .unwrap();
        let P4::SubProgram(id) = ops[call].p4 else {
            panic!("missing BEFORE subprogram")
        };
        let body = program.subprogram(id).unwrap().program.instructions();
        assert!(body
            .iter()
            .any(|i| i.opcode == Opcode::Param && i.p1 == ZERO));
        assert!(body
            .iter()
            .any(|i| i.opcode == Opcode::Delete && matches!(i.p4, P4::Table(PARENT))));
        let reseek = &ops[call + 1];
        let outer = &ops[call + 2];
        assert_eq!(reseek.opcode, Opcode::NotExists);
        assert_eq!((outer.opcode, outer.p1), (Opcode::Delete, reseek.p1));
        assert_eq!(reseek.p2.as_address().unwrap(), Pc((call + 3) as u32));
    }

    #[test]
    fn trigger_dispatch_discards_select_rows_and_resets_changes_after_an_insert() {
        let mut host = Host::new();
        host.child.columns = vec![column(b"value", Affinity::Integer)];
        host.child.non_virtual_columns = 1;
        let query = |n| {
            let mut result = ExprList::default();
            ast_affinity::expr_list_append(&mut result, ast_affinity::expr_int32(n).unwrap())
                .unwrap();
            Select {
                result,
                flags: SelectFlags::HAS_TYPE_INFO,
                ..Select::default()
            }
        };
        let mut values = query(2);
        values.flags.insert(SelectFlags::VALUES);
        install_before(
            &mut host,
            vec![
                crate::trigger::trigger_select_step(query(1), b"SELECT 1").unwrap(),
                TriggerStep {
                    kind: TriggerStepKind::Insert {
                        values,
                        columns: None,
                        upsert: Vec::new(),
                    },
                    target: Some(b"child".as_slice().into()),
                    source: target(b"child"),
                    conflict: ConflictAction::Default,
                    span: b"INSERT INTO child VALUES(2)".as_slice().into(),
                },
            ],
        );
        let program = delete(&mut host, b"p", None).unwrap();
        let body = program
            .subprogram(SubProgramId(0))
            .unwrap()
            .program
            .instructions();
        assert!(body.iter().all(|op| op.opcode != Opcode::ResultRow));
        let write = body
            .iter()
            .position(|op| op.opcode == Opcode::Insert)
            .unwrap();
        let resets: Vec<_> = body
            .iter()
            .enumerate()
            .filter(|(_, op)| op.opcode == Opcode::ResetCount)
            .map(|(index, _)| index)
            .collect();
        assert_eq!(resets, [write + 1]);
        execution::check_trigger_preupdate(&host, program);
    }

    #[test]
    fn change_count_checks_constraints_before_yielding_the_named_result() {
        let mut parse = Parse::default();
        let mut vdbe = VdbeBuilder::new(&mut parse, 16).unwrap();
        vdbe.parser().registers = 2;
        let first = vdbe.code().next_pc();
        code_change_count(&mut vdbe, Register(2), b"rows deleted").unwrap();

        assert_eq!(
            vdbe.code().instruction_mut(first).unwrap().opcode,
            Opcode::FkCheck
        );
        let result = vdbe.code().instruction_mut(Pc(first.0 + 1)).unwrap();
        assert_eq!(result.opcode, Opcode::ResultRow);
        assert_eq!(result.p1.as_register().unwrap(), Register(2));
        assert_eq!(result.p2.as_i32().unwrap(), 1);
        assert_eq!(
            vdbe.result_columns().name(0, ColumnNameSlot::Name),
            Some(&b"rows deleted"[..])
        );
        assert_eq!(vdbe.result_columns().name(1, ColumnNameSlot::Name), None);
    }

    #[test]
    fn system_tables_are_writable_only_in_nested_parse_or_without_defensive_mode() {
        assert!(system_table_read_only(ConnectionFlags::default(), false));
        assert!(!system_table_read_only(
            ConnectionFlags::WRITE_SCHEMA,
            false
        ));
        let defensive = ConnectionFlags::WRITE_SCHEMA.union(ConnectionFlags::DEFENSIVE);
        assert!(system_table_read_only(defensive, false));
        assert!(!system_table_read_only(defensive, true));
    }
}
