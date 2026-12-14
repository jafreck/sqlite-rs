//! Trigger schema objects, row subprogram dispatch, and inline RETURNING.

use std::{num::NonZeroU32, sync::Arc};

use core::global::{is_space, SQLITE3_CONFIG};
use core::printf::{sqlite3_mprintf, FormattedString, PrintfArg, PrintfContext};
use core::sqliteint::{
    schema_table, Affinity, AuthorizerDecision, Column, ConflictAction, ConnectionFlags,
    CreateTriggerSpec, DbError, DbFlags, DbId, DbResult, Expr, ExprArguments, ExprFlags, ExprList,
    ExprNameKind, ExprOp, FromTermSpec, IdList, ImposterMode, LocateFlags, NameContext, NameContextUse,
    NameFlags, OnOrUsing, Parse, Register, RenameTarget, ResolverScopes, ResultCode, Returning,
    Schema, SchemaId, SchemaLoadState, Select, SelectDestKind, SelectFlags, SelectSpec,
    SourceBinding, SrcItem, SrcList, TableFlags, TableId, Token, Trigger, TriggerId, TriggerOp,
    TriggerPrg, TriggerStep, TriggerStepKind, TriggerStepMetadata, TriggerTiming, Upsert,
    WalkControl, Walker,
};
use core::util::dequote;
use storage::btree::BTREE_SCHEMA_VERSION;
use syntax::parse::{part_01::ParseError, TK_ASTERISK, TK_DOT, TK_ID};
use vm::{Instruction, Opcode, Operand, P4};
use Operand::{Cursor, Database, Int, Register as Reg};

use crate::auth::{auth_check, record_error};
use crate::build::{
    catalog::{find_db, locate_table_item, nested_parse, require_table_item},
    token_error,
};
use crate::build::sources_txn::{
    begin_write_operation, code_verify_named_schema, code_verify_schema, src_list_append_from_term,
    src_list_append_list,
};
use crate::delete::{delete_from, DmlServices};
use crate::dispatch::CompileActions;
use crate::expr::ast_affinity::{expr, expr_list_append, id_list_dup, AstCopy};
use crate::expr::emit::ExprEmitter;
use crate::host::SchemaObject;
use crate::insert::sqlite3_insert;
use crate::resolve::{Resolver, ResolverServices};
use crate::select::emit::sqlite3_select;
use crate::select::output::{
    generate_column_names, select_dest_init, select_new, SelectOutputCatalog,
};
use crate::select::resolve_aggregate::select_prep;
use crate::spine::CompileContext;
use crate::update::sqlite3_update;
use crate::upsert::{reject_explicit_nulls, upsert_dup};
use crate::walker::{select_walk_noop, walk_expr_list, walk_select};
use crate::wherecode::{WhereCodeServices, WhereLowerer};

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const TRIGGER_STEPS_LIMIT: usize = 13;
const CREATE_TEMP_TRIGGER: i32 = 5;
const CREATE_TRIGGER: i32 = 7;
const DELETE: i32 = 9;
const DROP_TEMP_TRIGGER: i32 = 14;
const DROP_TRIGGER: i32 = 16;
const INSERT: i32 = 18;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TriggerTable {
    pub db: DbId,
    pub id: TableId,
}

/// The reduction backend fixes trigger references and compiles nested writes
/// to sqlite_schema.
pub(crate) trait TriggerDdlServices: CompileActions {
    fn fix_trigger_sources(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        db: DbId,
        name: Token<'_>,
        sources: &mut SrcList,
    ) -> DbResult<()>;
    fn fix_trigger_body(
        &mut self,
        context: &mut Context<'_, '_, '_>,
        db: DbId,
        trigger: &mut Trigger,
    ) -> DbResult<()>;
}

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn format_sql(format: &[u8], args: &[PrintfArg<'_>]) -> DbResult<FormattedString> {
    sqlite3_mprintf(format, args, &mut PrintfContext::default())
}

fn text(value: &[u8]) -> PrintfArg<'_> {
    PrintfArg::Text(Some(value))
}

fn formatted_error(format: &[u8], args: &[PrintfArg<'_>]) -> DbError {
    match format_sql(format, args).and_then(|message| copy_bytes(message.as_ref())) {
        Ok(message) => DbError::from_bytes(ResultCode::ERROR, message.into_vec()),
        Err(error) => error,
    }
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Box<[u8]>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(bytes.len())?;
    buffer.extend_from_slice(bytes);
    Ok(buffer.into_boxed_slice())
}

fn database_at(index: usize) -> DbResult<DbId> {
    u8::try_from(index)
        .ok()
        .and_then(DbId::new)
        .ok_or_else(|| internal("too many database slots"))
}

fn database_for_schema(context: &Context<'_, '_, '_>, schema: SchemaId) -> DbResult<DbId> {
    context
        .connection()
        .databases
        .iter()
        .position(|db| db.schema == schema)
        .ok_or_else(|| DbError::new(ResultCode::SCHEMA, "trigger schema is no longer attached"))
        .and_then(database_at)
}

fn database_name(context: &Context<'_, '_, '_>, db: DbId) -> DbResult<Box<[u8]>> {
    copy_bytes(
        &context
            .connection()
            .databases
            .get(db.index())
            .ok_or_else(|| internal("missing trigger database slot"))?
            .schema_name,
    )
}

fn search_order(count: usize) -> impl Iterator<Item = DbResult<DbId>> {
    (0..count).map(move |i| database_at(if count >= 2 && i < 2 { i ^ 1 } else { i }))
}

fn db_is_named(context: &Context<'_, '_, '_>, db: DbId, name: &[u8]) -> bool {
    context
        .connection()
        .databases
        .get(db.index())
        .is_some_and(|db| db.schema_name.eq_ignore_ascii_case(name))
        || db == DbId::MAIN && name.eq_ignore_ascii_case(b"main")
}

fn source_item(source: &SrcList) -> DbResult<&SrcItem> {
    source
        .0
        .first()
        .ok_or_else(|| internal("missing trigger target"))
}

fn source_name(source: &SrcItem) -> DbResult<&[u8]> {
    source
        .name
        .as_deref()
        .ok_or_else(|| internal("unnamed trigger target"))
}

fn source_display(source: &SrcItem) -> DbResult<FormattedString> {
    let name = source_name(source)?;
    match &source.binding {
        SourceBinding::Database(db) => format_sql(b"%s.%s", &[text(db), text(name)]),
        _ => format_sql(b"%s", &[text(name)]),
    }
}

fn sqlite_prefix(name: &[u8]) -> bool {
    name.get(..7)
        .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"sqlite_"))
}

fn check_trigger_name(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    name: &[u8],
    table: &[u8],
) -> DbResult<()> {
    let connection = context.connection();
    let writable = connection.flags.contains(ConnectionFlags::WRITE_SCHEMA)
        && !connection.flags.contains(ConnectionFlags::DEFENSIVE);
    let extra_checks = SQLITE3_CONFIG
        .read()
        .map_err(|_| internal("poisoned SQLite configuration"))?
        .extra_schema_checks;
    if writable || connection.schema_load.imposter_table != ImposterMode::Off || !extra_checks {
        return Ok(());
    }
    if connection.schema_load.busy != SchemaLoadState::Idle {
        let row = context.schema_load_row()?;
        if !row
            .object_type
            .is_some_and(|value| value.eq_ignore_ascii_case(b"trigger"))
            || !row
                .name
                .is_some_and(|value| value.eq_ignore_ascii_case(name))
            || !row
                .table_name
                .is_some_and(|value| value.eq_ignore_ascii_case(table))
        {
            return Err(error(""));
        }
    } else if (!context.is_nested() && sqlite_prefix(name))
        || (context.read_only_shadow_tables()? && context.shadow_table_name(db, name)?)
    {
        return Err(formatted_error(
            b"object name reserved for internal use: %s",
            &[text(name)],
        ));
    }
    Ok(())
}

fn mark_orphan(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    let load = context.connection().schema_load;
    if load.busy != SchemaLoadState::Idle && load.db == Some(DbId::TEMP) {
        context.mark_orphaned_temp_trigger()?;
    }
    Ok(())
}

fn orphan_error(context: &mut Context<'_, '_, '_>, error: DbError) -> Result<(), ParseError> {
    mark_orphan(context)?;
    Err(error.into())
}

/// `instead_of` records the parsed timing before it is normalized to BEFORE.
pub(crate) fn begin_trigger(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl TriggerDdlServices,
    spec: CreateTriggerSpec<'_>,
    instead_of: bool,
    rename_table: Option<(RenameTarget, RenameTarget)>,
) -> Result<(), ParseError> {
    let CreateTriggerSpec {
        name,
        database,
        timing,
        operation,
        columns,
        mut table,
        when,
        temp,
        if_not_exists,
    } = spec;
    let loading = context.connection().schema_load.busy != SchemaLoadState::Idle;
    let renaming = context.tail().mode.in_rename_object();
    let mut db = if temp {
        if database.is_some() {
            return Err(error("temporary trigger may not have qualified name").into());
        }
        DbId::TEMP
    } else if let Some(qualifier) = database {
        if loading {
            return Err(error("corrupt database").into());
        }
        let Some(db) = find_db(context.connection().databases, Some(qualifier))? else {
            return token_error(
                context,
                qualifier,
                formatted_error(b"unknown database %s", &[text(qualifier.bytes)]),
            );
        };
        db
    } else {
        context.connection().schema_load.db.unwrap_or(DbId::MAIN)
    };

    // Older versions accepted a qualified ON target in stored trigger SQL.
    if loading && db != DbId::TEMP {
        let item = table
            .0
            .first_mut()
            .ok_or_else(|| internal("missing trigger target"))?;
        item.binding = SourceBinding::Unqualified;
        item.had_schema = false;
    }
    if !renaming {
        let target = locate_table_item(context, LocateFlags::NO_ERROR, source_item(&table)?)?;
        if !loading && database.is_none() && target.is_some_and(|(db, _)| db == DbId::TEMP) {
            db = DbId::TEMP;
        }
    }
    services.fix_trigger_sources(context, db, name, &mut table)?;
    let (target_db, target_id) = require_table_item(context, source_item(&table)?, mark_orphan)?;
    let target = TriggerTable { db: target_db, id: target_id };
    let (virtual_table, view, shadow, table_schema, actual_table_name) = {
        let table = context.catalog_table(target.db, target.id)?;
        (
            table.is_virtual(),
            table.is_view(),
            table.flags.contains(TableFlags::SHADOW),
            table.schema,
            copy_bytes(&table.name)?,
        )
    };
    if virtual_table {
        return orphan_error(context, error("cannot create triggers on virtual tables"));
    }
    if shadow && context.read_only_shadow_tables()? {
        return orphan_error(context, error("cannot create triggers on shadow tables"));
    }
    let mut trigger_name = copy_bytes(name.bytes)?.into_vec();
    dequote(&mut trigger_name)?;
    check_trigger_name(context, db, &trigger_name, &actual_table_name)?;
    let schema = {
        let catalog = context.catalog_schema(db)?;
        if !renaming && catalog.schema.triggers.find(&trigger_name).is_some() {
            if !if_not_exists {
                return token_error(
                    context,
                    name,
                    formatted_error(b"trigger %s already exists", &[text(name.bytes)]),
                );
            }
            if loading {
                return Err(error("").into());
            }
            return Ok(code_verify_schema(context, db)?);
        }
        catalog.id
    };
    if sqlite_prefix(&actual_table_name) {
        return Err(error("cannot create trigger on system table").into());
    }
    if view != instead_of {
        let display = source_display(source_item(&table)?)?;
        let err = if view {
            let when = if timing == TriggerTiming::BEFORE {
                b"BEFORE".as_slice()
            } else {
                b"AFTER"
            };
            formatted_error(
                b"cannot create %s trigger on view: %s",
                &[text(when), text(display.as_ref())],
            )
        } else {
            formatted_error(
                b"cannot create INSTEAD OF trigger on table: %s",
                &[text(display.as_ref())],
            )
        };
        return orphan_error(context, err);
    }
    if !renaming {
        let db_name = database_name(context, target.db)?;
        let (action, trigger_db) = if temp || target.db == DbId::TEMP {
            (
                CREATE_TEMP_TRIGGER,
                database_name(context, if temp { DbId::TEMP } else { target.db })?,
            )
        } else {
            (CREATE_TRIGGER, copy_bytes(&db_name)?)
        };
        if auth_check(
            context,
            action,
            Some(&trigger_name),
            Some(&actual_table_name),
            Some(&trigger_db),
        )? != AuthorizerDecision::Allow
            || auth_check(
                context,
                INSERT,
                Some(schema_table(target.db)),
                None,
                Some(&db_name),
            )? != AuthorizerDecision::Allow
        {
            return Ok(());
        }
    }
    let target_name = copy_bytes(source_name(source_item(&table)?)?)?;
    if context.tail().new_trigger.is_some() {
        return Err(internal("a CREATE TRIGGER is already pending").into());
    }
    if let Some((source, target)) = rename_table.filter(|_| renaming) {
        context.tail().rename_tokens.remap(source, target);
    }
    context.tail().new_trigger = Some(Trigger {
        name: trigger_name.into_boxed_slice(),
        table: target_name,
        op: operation,
        timing: if instead_of {
            TriggerTiming::BEFORE
        } else {
            timing
        },
        returning: false,
        next_select_id: 0,
        when,
        columns,
        schema,
        table_schema,
        steps: Vec::new(),
    });
    Ok(())
}

fn emit(
    context: &mut Context<'_, '_, '_>,
    opcode: Opcode,
    [p1, p2, p3]: [Operand; 3],
    p4: P4,
    p5: u16,
) -> DbResult<()> {
    context.with_vdbe(|vdbe| {
        vdbe.code().emit(Instruction {
            opcode,
            p1,
            p2,
            p3,
            p4,
            p5,
        })?;
        Ok(())
    })
}

fn change_cookie(context: &mut Context<'_, '_, '_>, db: DbId) -> DbResult<()> {
    let cookie = context.catalog_schema(db)?.schema.cookie.wrapping_add(1);
    emit(
        context,
        Opcode::SetCookie,
        [Database(db), Int(BTREE_SCHEMA_VERSION as i32), Int(cookie)],
        P4::None,
        0,
    )
}

fn emit_reparse(context: &mut Context<'_, '_, '_>, db: DbId, name: &[u8]) -> DbResult<()> {
    let filter = format_sql(b"type='trigger' AND name='%q'", &[text(name)])?;
    let count = context.connection().databases.len();
    let mut attached = Vec::new();
    attached.try_reserve_exact(count)?;
    for i in 0..count {
        let db = database_at(i)?;
        attached.push((db, context.catalog_schema(db)?.shared_cache));
    }
    context.with_vdbe(|vdbe| {
        vdbe.add_parse_schema(db, Some(Arc::from(filter.as_ref())), 0, attached)?;
        Ok(())
    })
}

pub(crate) fn finish_trigger(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl TriggerDdlServices,
    steps: Vec<TriggerStep>,
    sql: Token<'_>,
) -> DbResult<()> {
    let Some(mut trigger) = context.tail().new_trigger.take() else {
        return Ok(());
    };
    let (errors, selects) = context.with_parse(|parse| Ok((parse.errors, parse.next_select_id)))?;
    if errors != 0 {
        return Ok(());
    }
    trigger.next_select_id = selects;
    trigger.steps = steps;
    let limit = context.connection().limits[TRIGGER_STEPS_LIMIT];
    if i64::try_from(trigger.steps.len()).unwrap_or(i64::MAX) > i64::from(limit) {
        return Err(formatted_error(
            b"trigger \"%w\" contains too many steps",
            &[text(&trigger.name)],
        ));
    }
    let db = database_for_schema(context, trigger.schema)?;
    services.fix_trigger_body(context, db, &mut trigger)?;
    if context.tail().mode.in_rename_object() {
        context.tail().new_trigger = Some(trigger);
        return Ok(());
    }
    if context.connection().schema_load.busy != SchemaLoadState::Idle {
        return context.install_schema_object(db, SchemaObject::Trigger(trigger));
    }
    if context.read_only_shadow_tables()? {
        for step in &trigger.steps {
            if let Some(target) = step.source.0.first() {
                let target = source_name(target)?;
                let mut is_shadow = false;
                if db == DbId::TEMP {
                    for slot in 0..context.connection().databases.len() {
                        if context.shadow_table_name(database_at(slot)?, target)? {
                            is_shadow = true;
                            break;
                        }
                    }
                } else {
                    is_shadow = context.shadow_table_name(db, target)?;
                }
                if is_shadow {
                    return Err(formatted_error(
                        b"trigger \"%s\" may not write to shadow table \"%s\"",
                        &[text(&trigger.name), text(target)],
                    ));
                }
            }
        }
    }
    let db_name = database_name(context, db)?;
    begin_write_operation(context, false, db)?;
    nested_parse(
        context,
        services,
        b"INSERT INTO %Q.sqlite_master VALUES('trigger',%Q,%Q,0,'CREATE TRIGGER %q')",
        &[
            text(&db_name),
            text(&trigger.name),
            text(&trigger.table),
            text(sql.bytes),
        ],
    )
    .map_err(|error| error.error)?;
    change_cookie(context, db)?;
    emit_reparse(context, db, &trigger.name)
}

fn trigger_span_dup(span: &[u8]) -> DbResult<Box<[u8]>> {
    let start = span
        .iter()
        .position(|&byte| !is_space(byte))
        .unwrap_or(span.len());
    let end = span
        .iter()
        .rposition(|&byte| !is_space(byte))
        .map_or(start, |end| end + 1);
    let mut span = copy_bytes(&span[start..end])?;
    for byte in span.iter_mut().take_while(|byte| **byte != 0) {
        if is_space(*byte) {
            *byte = b' ';
        }
    }
    Ok(span)
}

pub(crate) fn trigger_select_step(select: Select, span: &[u8]) -> DbResult<TriggerStep> {
    Ok(TriggerStep {
        kind: TriggerStepKind::Select(select),
        target: None,
        source: SrcList::default(),
        conflict: ConflictAction::Default,
        span: trigger_span_dup(span)?,
    })
}

fn trigger_step_allocate(
    context: &mut Context<'_, '_, '_>,
    source: SrcList,
    kind: TriggerStepKind,
    metadata: TriggerStepMetadata<'_>,
) -> DbResult<TriggerStep> {
    let item = source_item(&source)?;
    let temp = context
        .connection()
        .databases
        .get(DbId::TEMP.index())
        .map(|db| db.schema);
    if matches!(item.binding, SourceBinding::Database(_))
        && context
            .tail()
            .new_trigger
            .as_ref()
            .is_some_and(|trigger| Some(trigger.schema) != temp)
    {
        return Err(error("qualified table names are not allowed on INSERT, UPDATE, and DELETE statements within triggers"));
    }
    Ok(TriggerStep {
        kind,
        target: Some(copy_bytes(source_name(item)?)?),
        source,
        conflict: metadata.conflict,
        span: trigger_span_dup(metadata.span)?,
    })
}

pub(crate) fn trigger_insert_step(
    context: &mut Context<'_, '_, '_>,
    source: SrcList,
    columns: Option<IdList>,
    values: Select,
    upsert: Vec<Upsert>,
    metadata: TriggerStepMetadata<'_>,
) -> DbResult<TriggerStep> {
    let step = trigger_step_allocate(
        context,
        source,
        TriggerStepKind::Insert {
            values,
            columns,
            upsert,
        },
        metadata,
    )?;
    if let TriggerStepKind::Insert { upsert, .. } = &step.kind {
        reject_explicit_nulls(upsert)?;
    }
    Ok(step)
}

pub(crate) fn trigger_update_step(
    context: &mut Context<'_, '_, '_>,
    source: SrcList,
    from: SrcList,
    set: ExprList,
    predicate: Option<Expr>,
    metadata: TriggerStepMetadata<'_>,
) -> DbResult<TriggerStep> {
    let mut step = trigger_step_allocate(
        context,
        source,
        TriggerStepKind::Update { set, predicate },
        metadata,
    )?;
    context.with_parse(|parse| append_update_from(parse, &mut step.source, from))?;
    Ok(step)
}

fn append_update_from(parse: &mut Parse<'_>, source: &mut SrcList, from: SrcList) -> DbResult<()> {
    if from.0.is_empty() {
        return Ok(());
    }
    let from = if parse.tail.mode.in_rename_object() {
        from
    } else {
        let select = select_new(
            parse,
            SelectSpec {
                result: None,
                sources: from,
                predicate: None,
                group_by: ExprList::default(),
                having: None,
                order_by: ExprList::default(),
                flags: SelectFlags::NESTED_FROM,
                limit: None,
            },
        )?;
        src_list_append_from_term(
            parse,
            None,
            FromTermSpec {
                name: None,
                database: None,
                alias: None,
                select: Some(select),
                constraint: OnOrUsing::None,
            },
            None,
        )?
    };
    src_list_append_list(parse, source, from)
}

pub(crate) fn trigger_delete_step(
    context: &mut Context<'_, '_, '_>,
    source: SrcList,
    predicate: Option<Expr>,
    span: &[u8],
) -> DbResult<TriggerStep> {
    trigger_step_allocate(
        context,
        source,
        TriggerStepKind::Delete { predicate },
        TriggerStepMetadata {
            conflict: ConflictAction::Default,
            span,
        },
    )
}

fn table_of_trigger(
    context: &mut Context<'_, '_, '_>,
    schema: SchemaId,
    name: &[u8],
) -> DbResult<Option<TriggerTable>> {
    let db = database_for_schema(context, schema)?;
    Ok(context
        .catalog_schema(db)?
        .schema
        .tables
        .find(name)
        .copied()
        .map(|id| TriggerTable { db, id }))
}

pub(crate) fn drop_trigger(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl CompileActions,
    name: SrcList,
    if_exists: bool,
) -> DbResult<()> {
    context.read_schema()?;
    let item = source_item(&name)?;
    let qualifier = match &item.binding {
        SourceBinding::Database(name) => Some(name.as_ref()),
        SourceBinding::Unqualified => None,
        _ => return Err(internal("unexpected DROP TRIGGER source binding")),
    };
    let name = source_name(item)?;
    for db in search_order(context.connection().databases.len()) {
        let db = db?;
        if qualifier.is_none_or(|name| db_is_named(context, db, name)) {
            let id = context
                .catalog_schema(db)?
                .schema
                .triggers
                .find(name)
                .copied();
            if let Some(id) = id {
                return drop_trigger_ptr(context, services, db, id);
            }
        }
    }
    context.with_parse(|parse| {
        parse.check_schema = true;
        Ok(())
    })?;
    if if_exists {
        code_verify_named_schema(context, qualifier)
    } else {
        let display = source_display(item)?;
        Err(formatted_error(
            b"no such trigger: %s",
            &[text(display.as_ref())],
        ))
    }
}

pub(crate) fn drop_trigger_ptr(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl CompileActions,
    db: DbId,
    id: TriggerId,
) -> DbResult<()> {
    let (name, table, schema) = {
        let trigger = context.catalog_trigger(db, id)?;
        (
            copy_bytes(&trigger.name)?,
            copy_bytes(&trigger.table)?,
            trigger.table_schema,
        )
    };
    let db_name = database_name(context, db)?;
    if let Some(table) = table_of_trigger(context, schema, &table)? {
        let table_name = copy_bytes(&context.catalog_table(table.db, table.id)?.name)?;
        let action = if db == DbId::TEMP {
            DROP_TEMP_TRIGGER
        } else {
            DROP_TRIGGER
        };
        if auth_check(
            context,
            action,
            Some(&name),
            Some(&table_name),
            Some(&db_name),
        )? != AuthorizerDecision::Allow
            || auth_check(
                context,
                DELETE,
                Some(schema_table(db)),
                None,
                Some(&db_name),
            )? != AuthorizerDecision::Allow
        {
            return Ok(());
        }
    }
    context.with_vdbe(|_| Ok(()))?;
    nested_parse(
        context,
        services,
        b"DELETE FROM %Q.sqlite_master WHERE name=%Q AND type='trigger'",
        &[text(&db_name), text(&name)],
    )
    .map_err(|error| error.error)?;
    change_cookie(context, db)?;
    emit(
        context,
        Opcode::DropTrigger,
        [Database(db), Int(0), Int(0)],
        P4::Bytes(Arc::from(name)),
        0,
    )
}

/// Remove the hash and table links before the caller drops the returned slot
/// from its trigger arena. Only same-schema triggers have a table-list link.
pub fn unlink_and_delete_trigger(
    schema: &mut Schema,
    name: Box<[u8]>,
    flags: &mut DbFlags,
    unlink_table: impl FnOnce(TriggerId),
) -> DbResult<Option<TriggerId>> {
    let removed = schema
        .triggers
        .insert(name, None)
        .map_err(|(error, _)| error)?;
    if let Some(id) = removed {
        unlink_table(id);
        flags.insert(DbFlags::SCHEMA_CHANGE);
    }
    Ok(removed)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RowTrigger {
    /// The local statement owns the expressions and result buffer.
    Returning,
    /// Nested trigger statements see the parent's timing and column mask but
    /// must never lower or append to its RETURNING result.
    InheritedReturning(TriggerOp, TriggerTiming),
    Stored(DbId, TriggerId),
}

pub(crate) struct ReturningScope {
    name: Box<[u8]>,
    schema: SchemaId,
    op: TriggerOp,
    timing: TriggerTiming,
}

fn check_column_overlap(columns: Option<&IdList>, changes: Option<&ExprList>) -> bool {
    let (Some(columns), Some(changes)) = (columns, changes) else {
        return true;
    };
    changes
        .0
        .iter()
        .filter_map(|item| item.name.as_deref())
        .any(|change| {
            columns
                .0
                .iter()
                .any(|column| column.name.eq_ignore_ascii_case(change))
        })
}

fn is_toplevel(context: &mut Context<'_, '_, '_>) -> DbResult<bool> {
    Ok(!context.is_nested() && context.with_parse(|parse| Ok(parse.trigger_op.is_none()))?)
}

fn temp_triggers_exist(context: &mut Context<'_, '_, '_>) -> DbResult<bool> {
    Ok(context
        .connection()
        .databases
        .get(DbId::TEMP.index())
        .is_some()
        && context
            .catalog_schema(DbId::TEMP)?
            .schema
            .triggers
            .first()
            .is_some())
}

pub(crate) fn trigger_list(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
    inherited: Option<&ReturningScope>,
) -> DbResult<Vec<RowTrigger>> {
    let top_level = is_toplevel(context)?;
    let (schema, name, local) = {
        let table = context.catalog_table(target.db, target.id)?;
        let mut local = Vec::new();
        local.try_reserve_exact(table.triggers.len())?;
        local.extend_from_slice(&table.triggers);
        (table.schema, copy_bytes(&table.name)?, local)
    };
    let returning = context.with_parse(|parse| {
        let Some(returning) = &mut parse.returning else {
            return Ok(false);
        };
        let trigger = &mut returning.trigger;
        if trigger.timing == TriggerTiming::default() && top_level {
            trigger.table = copy_bytes(&name)?;
            trigger.table_schema = schema;
        }
        Ok(trigger.table_schema == schema
            && trigger.table.eq_ignore_ascii_case(&name)
            && (top_level || trigger.timing != TriggerTiming::default()))
    })?;
    let mut list = Vec::new();
    let returning = if returning {
        Some(RowTrigger::Returning)
    } else {
        inherited
            .filter(|scope| scope.schema == schema && scope.name.eq_ignore_ascii_case(&name))
            .map(|scope| RowTrigger::InheritedReturning(scope.op, scope.timing))
    };
    if let Some(returning) = returning {
        list.try_reserve(1)?;
        list.push(returning);
    }
    if target.db != DbId::TEMP && temp_triggers_exist(context)? {
        let mut candidates = Vec::new();
        let temp = &context.catalog_schema(DbId::TEMP)?.schema.triggers;
        candidates.try_reserve_exact(temp.count())?;
        candidates.extend(temp.iter().map(|elem| elem.data));
        list.try_reserve(candidates.len())?;
        for id in candidates.into_iter().rev() {
            let trigger = context.catalog_trigger(DbId::TEMP, id)?;
            if !trigger.returning
                && trigger.table_schema == schema
                && trigger.table.eq_ignore_ascii_case(&name)
            {
                list.push(RowTrigger::Stored(DbId::TEMP, id));
            }
        }
    }
    list.try_reserve(local.len())?;
    list.extend(
        local
            .into_iter()
            .map(|id| RowTrigger::Stored(target.db, id)),
    );
    Ok(list)
}

fn triggers_really_exist(
    context: &mut Context<'_, '_, '_>,
    table: TriggerTable,
    op: TriggerOp,
    changes: Option<&ExprList>,
    inherited: Option<&ReturningScope>,
) -> DbResult<(Vec<RowTrigger>, TriggerTiming)> {
    let mut list = trigger_list(context, table, inherited)?;
    if !context
        .connection()
        .flags
        .contains(ConnectionFlags::ENABLE_TRIGGER)
    {
        list.retain(|entry| !matches!(entry, RowTrigger::Stored(db, _) if *db != DbId::TEMP));
    }
    let top_level = is_toplevel(context)?;
    let virtual_table = context.catalog_table(table.db, table.id)?.is_virtual();
    let mut mask = TriggerTiming::default();
    for &entry in &list {
        match entry {
            RowTrigger::InheritedReturning(operation, timing) => {
                if operation == op {
                    mask.insert(timing);
                }
            }
            RowTrigger::Stored(db, id) => {
                let trigger = context.catalog_trigger(db, id)?;
                if trigger.op == op && check_column_overlap(trigger.columns.as_ref(), changes) {
                    mask.insert(trigger.timing);
                }
            }
            RowTrigger::Returning => context.with_parse(|parse| {
                let returning = parse
                    .returning
                    .as_mut()
                    .ok_or_else(|| internal("missing RETURNING clause"))?;
                let trigger = &mut returning.trigger;
                if trigger.timing == TriggerTiming::default() {
                    if virtual_table && op != TriggerOp::Insert {
                        return Err(error(match op {
                            TriggerOp::Delete => {
                                "DELETE RETURNING is not available on virtual tables"
                            }
                            _ => "UPDATE RETURNING is not available on virtual tables",
                        }));
                    }
                    trigger.op = op;
                    trigger.timing = if virtual_table {
                        TriggerTiming::BEFORE
                    } else {
                        TriggerTiming::AFTER
                    };
                    mask.insert(trigger.timing);
                } else if trigger.op == op
                    || (top_level && trigger.op == TriggerOp::Insert && op == TriggerOp::Update)
                {
                    mask.insert(trigger.timing);
                }
                Ok(())
            })?,
        }
    }
    if mask == TriggerTiming::default() {
        list.clear();
    }
    Ok((list, mask))
}

pub(crate) fn triggers_exist(
    context: &mut Context<'_, '_, '_>,
    table: TriggerTable,
    op: TriggerOp,
    changes: Option<&ExprList>,
    inherited: Option<&ReturningScope>,
) -> DbResult<(Vec<RowTrigger>, TriggerTiming)> {
    let (disabled, returning) =
        context.with_parse(|parse| Ok((parse.disable_triggers, parse.returning.is_some())))?;
    if disabled
        || (!returning
            && inherited.is_none()
            && context
                .catalog_table(table.db, table.id)?
                .triggers
                .is_empty()
            && !temp_triggers_exist(context)?)
    {
        return Ok((Vec::new(), TriggerTiming::default()));
    }
    triggers_really_exist(context, table, op, changes, inherited)
}

fn is_asterisk_term(expr: &Expr) -> DbResult<bool> {
    if expr.op == ExprOp::Token(TK_DOT)
        && expr
            .right
            .as_deref()
            .is_some_and(|rhs| rhs.op == ExprOp::Token(TK_ASTERISK))
    {
        return Err(error("RETURNING may not use \"TABLE.*\" wildcards"));
    }
    Ok(expr.op == ExprOp::Token(TK_ASTERISK))
}

fn expand_returning(
    list: &ExprList,
    columns: &[Column],
    copy: &mut AstCopy<'_>,
) -> DbResult<ExprList> {
    let mut result = ExprList::default();
    for item in &list.0 {
        if is_asterisk_term(&item.expr)? {
            for col in columns.iter().filter(|col| !col.is_hidden()) {
                expr_list_append(&mut result, expr(ExprOp::Token(TK_ID), Some(&col.name))?)?;
                let new = result
                    .0
                    .last_mut()
                    .ok_or_else(|| internal("missing expanded column"))?;
                new.name = Some(copy_bytes(&col.name)?);
                new.name_kind = ExprNameKind::Name;
            }
        } else {
            expr_list_append(&mut result, copy.expr_dup(&item.expr, false)?)?;
            let new = result
                .0
                .last_mut()
                .ok_or_else(|| internal("missing RETURNING expression"))?;
            new.name = item.name.as_deref().map(copy_bytes).transpose()?;
            new.name_kind = item.name_kind;
        }
    }
    Ok(result)
}

fn returning_subquery_var_select(_: &mut Walker<'_, '_, TableId>, expr: &mut Expr) -> WalkControl {
    if matches!(&expr.arguments, ExprArguments::Select(select) if select.flags.contains(SelectFlags::CORRELATED))
    {
        expr.flags.insert(ExprFlags::VAR_SELECT);
    }
    WalkControl::Continue
}

fn returning_subquery_correlated_direct(
    walker: &mut Walker<'_, '_, TableId>,
    select: &mut Select,
) -> WalkControl {
    if select
        .source
        .0
        .iter()
        .any(|item| item.table == Some(walker.context))
    {
        select.flags.insert(SelectFlags::CORRELATED);
        walker.code = 1;
    }
    WalkControl::Continue
}

fn returning_subquery_correlated(
    walker: &mut Walker<'_, '_, TableId>,
    select: &mut Select,
) -> WalkControl {
    let mut inner = Walker {
        parse: walker.parse,
        expr_callback: None,
        select_callback: Some(returning_subquery_correlated_direct),
        select_exit: None,
        depth: walker.depth,
        code: 0,
        flags: walker.flags,
        context: walker.context,
    };
    walk_select(&mut inner, Some(select));
    if inner.code != 0 {
        select.flags.insert(SelectFlags::CORRELATED);
        walker.code = 1;
    }
    WalkControl::Continue
}

fn process_returning_subqueries(list: &mut ExprList, table: TableId) {
    let mut parse = Parse::default();
    let mut walker = Walker {
        parse: &mut parse,
        expr_callback: None,
        select_callback: Some(returning_subquery_correlated),
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
        context: table,
    };
    walk_expr_list(&mut walker, list);
    if walker.code != 0 {
        walker.expr_callback = Some(returning_subquery_var_select);
        walker.select_callback = Some(select_walk_noop);
        walk_expr_list(&mut walker, list);
    }
}

/// Shared statement-local AST and binding state; trigger frames must restore
/// the surrounding DML target even if resolution or peer lowering fails.
pub(crate) trait TriggerCodeServices:
    ResolverServices + SelectOutputCatalog + WhereCodeServices
{
    fn with_ast_copy<T>(
        &mut self,
        copy: impl FnOnce(&mut AstCopy<'_>) -> DbResult<T>,
    ) -> DbResult<T>;
}

fn returning_body(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl TriggerCodeServices,
    returning: &mut Returning,
    table: TriggerTable,
    row: Register,
) -> DbResult<()> {
    let descriptor = context.catalog_table_owned(table.db, table.id)?;
    let mut select = Select {
        result: services.with_ast_copy(|copy| copy.expr_list_dup(&returning.expressions, false))?,
        source: SrcList(vec![SrcItem {
            table: Some(table.id),
            name: Some(descriptor.name),
            ..SrcItem::default()
        }]),
        ..Select::default()
    };
    let metadata = select_prep(
        context,
        services,
        &mut select,
        &mut ResolverScopes::default(),
        None,
    );
    match &metadata {
        Ok(()) => generate_column_names(context, services, &select)?,
        Err(error) if error.code == ResultCode::ERROR => {}
        Err(_) => return metadata,
    }
    // Expansion can supersede a SQL diagnostic from the metadata SELECT.
    let expanded = services.with_ast_copy(|copy| {
        expand_returning(&returning.expressions, &descriptor.columns, copy)
    });
    if let Err(error) = &expanded {
        record_error(context, error.clone())?;
    }
    let mut result = expanded?;
    metadata?;
    let cursor = match returning.cursor {
        Some(cursor) => cursor,
        None => {
            let cursor = context.alloc_cursors(NonZeroU32::MIN)?;
            returning.cursor = Some(cursor);
            cursor
        }
    };
    let mut scopes = ResolverScopes::default();
    let mut scope = NameContext::new(None, None);
    scope.context_use = NameContextUse::BaseRegister(row);
    scope.flags.insert(NameFlags::U_BASE_REG);
    let scope = scopes.push(scope)?;
    let saved = context.with_parse(|parse| {
        let saved = (parse.trigger_op, parse.coding_returning);
        parse.trigger_op = Some(returning.trigger.op);
        parse.coding_returning = true;
        Ok(saved)
    })?;
    let emitted = context.with_trigger_table(table.id, |context| {
        Resolver::new(services, &mut scopes).resolve_expr_list_names(
            context,
            scope,
            &mut result,
        )?;
        process_returning_subqueries(&mut result, table.id);
        let count = u32::try_from(result.0.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many RETURNING columns"))?;
        let registers = count
            .checked_add(2)
            .and_then(NonZeroU32::new)
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many RETURNING registers"))?;
        let first = context.alloc_registers(registers)?;
        returning.first_register = Some(first);
        for (i, item) in result.0.iter().enumerate() {
            let register = Register(first.0 + i as u32);
            let mut emitter = ExprEmitter::new(context, services);
            emitter.set_trigger_context(true);
            emitter.expr_code_factorable(&item.expr, register)?;
            if services.expr_affinity(context, &item.expr)? == Affinity::Real {
                emit(
                    context,
                    Opcode::RealAffinity,
                    [Reg(register), Int(0), Int(0)],
                    P4::None,
                    0,
                )?;
            }
        }
        let record = Reg(Register(first.0 + count));
        let rowid = Reg(Register(first.0 + count + 1));
        emit(
            context,
            Opcode::MakeRecord,
            [Reg(first), Int(count as i32), record],
            P4::None,
            0,
        )?;
        emit(
            context,
            Opcode::NewRowid,
            [Cursor(cursor), rowid, Int(0)],
            P4::None,
            0,
        )?;
        emit(
            context,
            Opcode::Insert,
            [Cursor(cursor), record, rowid],
            P4::None,
            0,
        )
    });
    context.with_parse(|parse| {
        (parse.trigger_op, parse.coding_returning) = saved;
        Ok(())
    })?;
    emitted
}

fn code_returning_trigger(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl TriggerCodeServices,
    table: TriggerTable,
    row: Register,
) -> DbResult<()> {
    let Some(mut returning) = context.with_parse(|parse| Ok(parse.returning.take()))? else {
        return Err(internal("missing RETURNING clause"));
    };
    let result = returning_body(context, services, &mut returning, table, row);
    context.with_parse(|parse| {
        parse.returning = Some(returning);
        Ok(())
    })?;
    result
}

fn copy_step(step: &TriggerStep, copy: &mut AstCopy<'_>) -> DbResult<TriggerStep> {
    let kind = match &step.kind {
        TriggerStepKind::Select(select) => TriggerStepKind::Select(copy.select_dup(select, false)?),
        TriggerStepKind::Insert {
            values,
            columns,
            upsert,
        } => TriggerStepKind::Insert {
            values: copy.select_dup(values, false)?,
            columns: columns.as_ref().map(id_list_dup).transpose()?,
            upsert: upsert_dup(upsert, copy)?,
        },
        TriggerStepKind::Update { set, predicate } => TriggerStepKind::Update {
            set: copy.expr_list_dup(set, false)?,
            predicate: predicate
                .as_ref()
                .map(|expr| copy.expr_dup(expr, false))
                .transpose()?,
        },
        TriggerStepKind::Delete { predicate } => TriggerStepKind::Delete {
            predicate: predicate
                .as_ref()
                .map(|expr| copy.expr_dup(expr, false))
                .transpose()?,
        },
        TriggerStepKind::Returning(_) => {
            return Err(internal("RETURNING is not a trigger subprogram step"))
        }
    };
    Ok(TriggerStep {
        kind,
        source: copy.src_list_dup(&step.source, false)?,
        target: step.target.as_deref().map(copy_bytes).transpose()?,
        conflict: step.conflict,
        span: copy_bytes(&step.span)?,
    })
}

fn code_trigger_program<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    steps: Vec<TriggerStep>,
    conflict: ConflictAction,
    returning: Option<&ReturningScope>,
) -> DbResult<()> {
    for mut step in steps {
        step.conflict = step.effective_conflict(conflict);
        context.with_parse(|parse| {
            parse.trigger_conflict = step.conflict;
            Ok(())
        })?;
        if !step.span.is_empty() {
            let trace = format_sql(b"-- %s", &[text(&step.span)])?;
            emit(
                context,
                Opcode::Trace,
                [Int(i32::MAX), Int(1), Int(0)],
                P4::Bytes(Arc::from(trace.as_ref())),
                0,
            )?;
        }
        match step.kind {
            TriggerStepKind::Select(mut select) => {
                let mut dest = select_dest_init(SelectDestKind::Discard, 0);
                sqlite3_select(context, lowerer, &mut select, &mut dest)?;
                continue;
            }
            TriggerStepKind::Insert {
                values,
                columns,
                upsert,
            } => {
                sqlite3_insert(
                    context,
                    lowerer,
                    (step.source, columns),
                    Some(values),
                    step.conflict,
                    upsert,
                    returning,
                )?;
            }
            TriggerStepKind::Update { set, predicate } => {
                sqlite3_update(
                    context,
                    lowerer,
                    crate::update::UpdateInput {
                        source: step.source,
                        changes: set,
                        predicate,
                        order: ExprList::default(),
                        limit: None,
                    },
                    step.conflict,
                    None,
                    returning,
                )?;
            }
            TriggerStepKind::Delete { predicate } => {
                delete_from(
                    context,
                    lowerer,
                    step.source,
                    predicate,
                    ExprList::default(),
                    None,
                    returning,
                )?;
            }
            TriggerStepKind::Returning(_) => {
                return Err(internal("RETURNING is not a trigger subprogram step"))
            }
        }
        emit(context, Opcode::ResetCount, [Int(0); 3], P4::None, 0)?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(crate) enum TriggerDefinition<'a> {
    Catalog(DbId, TriggerId),
    ForeignKey(TriggerId, &'a Trigger),
}

impl<'a> TriggerDefinition<'a> {
    fn get(self, context: &'a mut Context<'_, '_, '_>) -> DbResult<&'a Trigger> {
        match self {
            Self::Catalog(db, id) => context.catalog_trigger(db, id),
            Self::ForeignKey(_, trigger) => Ok(trigger),
        }
    }
}

fn code_row_trigger_body<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    definition: TriggerDefinition<'_>,
    table: TriggerTable,
    conflict: ConflictAction,
    returning: Option<&ReturningScope>,
) -> DbResult<()> {
    let (name, selects, mut when, steps) = {
        let trigger = definition.get(context)?;
        let (when, steps) = lowerer.0.with_ast_copy(|copy| {
            let when = trigger
                .when
                .as_ref()
                .map(|when| copy.expr_dup(when, false))
                .transpose()?;
            let mut steps = Vec::new();
            steps.try_reserve_exact(trigger.steps.len())?;
            for step in &trigger.steps {
                steps.push(copy_step(step, copy)?);
            }
            Ok((when, steps))
        })?;
        (
            copy_bytes(&trigger.name)?,
            trigger.next_select_id,
            when,
            steps,
        )
    };
    if matches!(definition, TriggerDefinition::Catalog(..)) {
        let trace = format_sql(b"-- TRIGGER %s", &[text(&name)])?;
        context.with_vdbe(|vdbe| {
            vdbe.code()
                .change_p4(None, P4::Bytes(Arc::from(trace.as_ref())))
        })?;
        context.tail().auth_context = Some(Arc::from(name));
    }
    context.with_parse(|parse| {
        parse.next_select_id = selects;
        Ok(())
    })?;
    context.with_trigger_table(table.id, |context| {
        let end = if let Some(when) = &mut when {
            let mut scopes = ResolverScopes::default();
            let scope = scopes.push(NameContext::new(None, None))?;
            Resolver::new(&mut lowerer.0, &mut scopes).resolve_expr_names(context, scope, when)?;
            let end = context.with_vdbe(|vdbe| vdbe.new_label())?;
            let mut emitter = ExprEmitter::new(context, &mut lowerer.0);
            emitter.set_trigger_context(true);
            emitter.expr_if_false(when, Operand::Label(end), true)?;
            Some(end)
        } else {
            None
        };
        code_trigger_program(context, lowerer, steps, conflict, returning)?;
        if let Some(end) = end {
            context.resolve_label(end)?;
        }
        Ok(())
    })
}

fn get_row_trigger<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    definition: TriggerDefinition<'_>,
    table: TriggerTable,
    conflict: ConflictAction,
    inherited: Option<&ReturningScope>,
) -> DbResult<Option<TriggerPrg>> {
    let id = match definition {
        TriggerDefinition::Catalog(_, id) | TriggerDefinition::ForeignKey(id, _) => id,
    };
    let op = definition.get(context)?.op;
    let returning = context.with_parse(|parse| {
        parse
            .returning
            .as_ref()
            .filter(|ret| ret.trigger.timing != TriggerTiming::default())
            .map(|ret| {
                Ok(ReturningScope {
                    name: copy_bytes(&ret.trigger.table)?,
                    schema: ret.trigger.table_schema,
                    op: ret.trigger.op,
                    timing: ret.trigger.timing,
                })
            })
            .transpose()
    })?;
    // The spine owns recursive cache insertion, first-error transfer, and Halt.
    let lower = |child: &mut Context<'_, '_, '_>| {
        code_row_trigger_body(
            child,
            lowerer,
            definition,
            table,
            conflict,
            returning.as_ref().or(inherited),
        )
    };
    match definition {
        TriggerDefinition::ForeignKey(..) => {
            context.with_fk_trigger_subprogram(id, op, conflict, lower)
        }
        TriggerDefinition::Catalog(..) => context
            .with_trigger_subprogram(id, op, conflict, lower)
            .map(Some),
    }
}

#[derive(Clone, Copy)]
pub(crate) struct RowTriggerCall {
    /// OLD.rowid, OLD columns, NEW.rowid, NEW columns. For INSERT the OLD
    /// range is deliberately not readable.
    pub row: Register,
    pub conflict: ConflictAction,
    pub ignore: Operand,
}

pub(crate) fn code_row_trigger_direct<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    trigger: TriggerDefinition<'_>,
    table: TriggerTable,
    call: RowTriggerCall,
    inherited: Option<&ReturningScope>,
) -> DbResult<()> {
    let Some(prg) = get_row_trigger(context, lowerer, trigger, table, call.conflict, inherited)?
    else {
        return Ok(());
    };
    let r = context.alloc_registers(NonZeroU32::MIN)?;
    let disallow_recursion = matches!(trigger, TriggerDefinition::Catalog(..))
        && !context
            .connection()
            .flags
            .contains(ConnectionFlags::RECURSIVE_TRIGGERS);
    emit(
        context,
        Opcode::Program,
        [Reg(call.row), call.ignore, Reg(r)],
        P4::SubProgram(prg.program),
        u16::from(disallow_recursion),
    )
}

#[derive(Clone, Copy)]
pub(crate) struct RowTriggers<'a> {
    pub(crate) triggers: &'a [RowTrigger],
    pub(crate) table: TriggerTable,
    pub(crate) changes: Option<&'a ExprList>,
}

pub(crate) fn code_row_trigger<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    RowTriggers {
        triggers,
        table,
        changes,
    }: RowTriggers<'_>,
    op: TriggerOp,
    timing: TriggerTiming,
    call: RowTriggerCall,
    inherited: Option<&ReturningScope>,
) -> DbResult<()> {
    for &entry in triggers {
        match entry {
            RowTrigger::Stored(db, id) => {
                let trigger = context.catalog_trigger(db, id)?;
                if trigger.op == op
                    && trigger.timing == timing
                    && check_column_overlap(trigger.columns.as_ref(), changes)
                {
                    code_row_trigger_direct(
                        context,
                        lowerer,
                        TriggerDefinition::Catalog(db, id),
                        table,
                        call,
                        inherited,
                    )?;
                }
            }
            RowTrigger::Returning if is_toplevel(context)? => {
                if context.with_parse(|parse| {
                    Ok(parse.returning.as_ref().is_some_and(|r| {
                        r.trigger.timing == timing
                            && (r.trigger.op == op
                                || r.trigger.op == TriggerOp::Insert && op == TriggerOp::Update)
                    }))
                })? {
                    code_returning_trigger(context, &mut lowerer.0, table, call.row)?;
                }
            }
            RowTrigger::Returning | RowTrigger::InheritedReturning(..) => {}
        }
    }
    Ok(())
}

pub(crate) fn trigger_colmask<S: DmlServices>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    RowTriggers {
        triggers,
        table,
        changes,
    }: RowTriggers<'_>,
    timing: TriggerTiming,
    conflict: ConflictAction,
    new: bool,
    inherited: Option<&ReturningScope>,
) -> DbResult<u32> {
    if context.catalog_table(table.db, table.id)?.is_view() {
        return Ok(u32::MAX);
    }
    let op = if changes.is_some() {
        TriggerOp::Update
    } else {
        TriggerOp::Delete
    };
    let mut mask = 0;
    for &entry in triggers {
        match entry {
            RowTrigger::Stored(db, id) => {
                let trigger = context.catalog_trigger(db, id)?;
                if trigger.op == op
                    && timing.intersects(trigger.timing)
                    && check_column_overlap(trigger.columns.as_ref(), changes)
                {
                    let prg = get_row_trigger(
                        context,
                        lowerer,
                        TriggerDefinition::Catalog(db, id),
                        table,
                        conflict,
                        inherited,
                    )?
                    .ok_or_else(|| internal("missing stored trigger program"))?;
                    mask |= prg.column_masks[usize::from(new)];
                }
            }
            RowTrigger::InheritedReturning(operation, required) => {
                if operation == op && timing.intersects(required) {
                    mask = u32::MAX;
                }
            }
            RowTrigger::Returning => {
                if context.with_parse(|parse| {
                    Ok(parse
                        .returning
                        .as_ref()
                        .is_some_and(|r| r.trigger.op == op && timing.intersects(r.trigger.timing)))
                })? {
                    mask = u32::MAX;
                }
            }
        }
    }
    Ok(mask)
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{ColumnFlags, ColumnType, ExprOrigin, IdListItem, JoinType, ParseMode};
    use syntax::parse::{TK_EXISTS, TK_IN, TK_SELECT};

    fn append(list: &mut ExprList, expr: Expr, name: Option<&[u8]>) {
        expr_list_append(list, expr).unwrap();
        list.0.last_mut().unwrap().name = name.map(Box::from);
    }

    fn expression(op: u8) -> Expr {
        Expr::new(ExprOp::Token(op), ExprOrigin::Offset(0))
    }

    fn column(name: &[u8], flags: ColumnFlags) -> Column {
        Column {
            name: Box::from(name),
            declared_type: None,
            standard_type: ColumnType::Custom,
            collation: None,
            affinity: Affinity::Blob,
            not_null: ConflictAction::None,
            size_estimate: 0,
            name_hash: 0,
            default_index: None,
            flags,
        }
    }

    #[test]
    fn update_of_matches_written_names_not_expression_contents() {
        let columns = IdList(vec![IdListItem {
            name: Box::from(&b"VAL\xff"[..]),
        }]);
        let mut changes = ExprList::default();
        append(
            &mut changes,
            expr(ExprOp::Token(TK_ID), Some(b"VAL\xff")).unwrap(),
            Some(b"other"),
        );
        assert!(!check_column_overlap(Some(&columns), Some(&changes)));
        append(&mut changes, expression(TK_ID), Some(b"val\xff"));
        assert!(check_column_overlap(Some(&columns), Some(&changes)));
        assert!(check_column_overlap(None, Some(&changes)));
        assert!(check_column_overlap(Some(&columns), None));
        assert!(!check_column_overlap(
            Some(&IdList::default()),
            Some(&changes)
        ));
    }

    #[test]
    fn returning_expands_visible_columns_in_order_and_rejects_qualified_star() {
        let columns = [
            column(b"x\xff", ColumnFlags::default()),
            column(b"hidden", ColumnFlags::HIDDEN),
            column(b"generated", ColumnFlags::VIRTUAL),
        ];
        let mut list = ExprList::default();
        append(&mut list, expression(TK_ASTERISK), None);
        append(&mut list, expression(TK_ID), Some(b"alias"));
        let mut retain = |_| panic!("unexpected CTE");
        let mut window = || panic!("unexpected window");
        let mut copy = AstCopy::new(&mut retain, &mut window);
        let result = expand_returning(&list, &columns, &mut copy).unwrap();
        let names: Vec<_> = result
            .0
            .iter()
            .map(|item| item.name.as_deref().unwrap())
            .collect();
        assert_eq!(names, [b"x\xff".as_slice(), b"generated", b"alias"]);
        let mut qualified = expression(TK_DOT);
        qualified.left = Some(Box::new(expression(TK_ID)));
        qualified.right = Some(Box::new(expression(TK_ASTERISK)));
        append(&mut list, qualified, None);
        let error = expand_returning(&list, &columns, &mut copy).unwrap_err();
        assert_eq!(error.code, ResultCode::ERROR);
        assert_eq!(
            error.message_bytes(),
            b"RETURNING may not use \"TABLE.*\" wildcards"
        );
    }

    #[test]
    fn returning_subquery_correlation_propagates_through_nested_selects() {
        fn query(op: u8, select: Select) -> Expr {
            let mut expr = expression(op);
            expr.arguments = ExprArguments::Select(Box::new(select));
            expr
        }
        fn from(table: TableId) -> Select {
            Select {
                source: SrcList(vec![SrcItem {
                    table: Some(table),
                    ..SrcItem::default()
                }]),
                ..Select::default()
            }
        }
        let changed = TableId(1);
        let unrelated = TableId(2);
        let mut bridge = from(unrelated);
        bridge.predicate = Some(query(TK_EXISTS, from(changed)));
        let mut list = ExprList::default();
        append(&mut list, query(TK_SELECT, bridge), None);
        append(&mut list, query(TK_IN, from(unrelated)), None);
        process_returning_subqueries(&mut list, changed);
        let outer = &list.0[0].expr;
        assert!(outer.flags.contains(ExprFlags::VAR_SELECT));
        let ExprArguments::Select(outer) = &outer.arguments else {
            panic!("expected SELECT")
        };
        assert!(outer.flags.contains(SelectFlags::CORRELATED));
        assert!(outer
            .predicate
            .as_ref()
            .unwrap()
            .flags
            .contains(ExprFlags::VAR_SELECT));
        assert!(!list.0[1].expr.flags.contains(ExprFlags::VAR_SELECT));
    }

    #[test]
    fn trigger_trace_span_preserves_non_utf8_bytes_and_spacing_width() {
        let step =
            trigger_select_step(Select::default(), b"\x0b SELECT\r\n\t'\xff'\x0b\x0c").unwrap();
        assert_eq!(&*step.span, b"SELECT   '\xff'");
        assert!(matches!(step.kind, TriggerStepKind::Select(_)));
    }

    #[test]
    fn update_from_wraps_the_join_in_an_implicit_select_except_during_rename() {
        let inputs = || {
            SrcList(vec![
                SrcItem {
                    name: Some(Box::from(&b"a"[..])),
                    join: JoinType::LEFT_OF_RIGHT_JOIN,
                    ..SrcItem::default()
                },
                SrcItem {
                    name: Some(Box::from(&b"b"[..])),
                    ..SrcItem::default()
                },
            ])
        };
        let mut parse = Parse::default();
        let mut normal = SrcList(vec![SrcItem::default()]);
        append_update_from(&mut parse, &mut normal, inputs()).unwrap();
        let SourceBinding::Subquery(query) = &normal.0[1].binding else {
            panic!("expected nested FROM")
        };
        assert!(query.select.flags.contains(SelectFlags::NESTED_FROM));
        assert_eq!(query.select.result.0[0].expr.op, ExprOp::Token(TK_ASTERISK));
        assert_eq!(query.select.source.0.len(), 2);

        parse.tail.mode = ParseMode::Rename;
        let mut renamed = SrcList(vec![SrcItem::default()]);
        append_update_from(&mut parse, &mut renamed, inputs()).unwrap();
        assert_eq!(renamed.0.len(), 3);
        assert!(renamed.0[0].join.contains(JoinType::LEFT_OF_RIGHT_JOIN));
        assert_eq!(renamed.0[1].name.as_deref(), Some(b"a".as_slice()));
    }

    #[test]
    fn unlinking_changes_the_schema_only_when_a_trigger_exists() {
        let trigger = TriggerId(4);
        let mut schema = Schema::default();
        schema
            .triggers
            .insert(Box::from(&b"trig"[..]), Some(trigger))
            .unwrap();
        let mut flags = DbFlags::default();
        let mut linked = vec![TriggerId(2), trigger, TriggerId(3)];
        assert_eq!(
            unlink_and_delete_trigger(&mut schema, Box::from(&b"TRIG"[..]), &mut flags, |id| {
                linked.retain(|entry| *entry != id);
            })
            .unwrap(),
            Some(trigger)
        );
        assert!(flags.contains(DbFlags::SCHEMA_CHANGE));
        assert_eq!(linked, [TriggerId(2), TriggerId(3)]);
        flags = DbFlags::default();
        assert_eq!(
            unlink_and_delete_trigger(
                &mut schema,
                Box::from(&b"trig"[..]),
                &mut flags,
                |_| panic!("already unlinked")
            )
            .unwrap(),
            None
        );
        assert!(!flags.contains(DbFlags::SCHEMA_CHANGE));
    }
}
