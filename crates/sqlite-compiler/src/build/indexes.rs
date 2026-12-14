//! DROP, index and foreign-key DDL, and identifier/source list construction.

use std::{num::NonZeroU32, sync::Arc};

use core::global::SQLITE3_CONFIG;
use core::printf::{sqlite3_mprintf, FormattedString, PrintfArg, PrintfContext};
use core::sqliteint::{
    schema_table, Affinity, AuthorizerDecision, CollationLookup, ColumnFlags, ConflictAction,
    ConnectionFlags, CreateIndexSpec, DbError, DbFlags, DbId, DbResult, ExprList, ExprListId,
    ExprListItem, ExprLiteral, ExprOp, FKey, ForeignKeyColumn, ForeignKeyId, IdList, IdListId,
    IdListItem, ImposterMode, Index, IndexId, IndexKind, IndexedColumn, KeyCollation, LogEst,
    NameFlags, Parse, PrepareFlags, Register, RenameTarget, ResolverScopes, ResultCode, SchemaId,
    SchemaLoadState, SchemaRoot, SortFlags, SourceBinding, SrcItem, SrcList, Table, TableFlags,
    TableId, TableKind, Token, BMS, LEGACY_SCHEMA_TABLE, LEGACY_TEMP_SCHEMA_TABLE, OPFLAG_BULKCSR,
    OPFLAG_P2ISREG, OPFLAG_USESEEKRESULT, PREFERRED_SCHEMA_TABLE, PREFERRED_TEMP_SCHEMA_TABLE,
};
use core::util::{dequote, log_est, str_i_cmp};
use storage::btree::{BTREE_BLOBKEY, BTREE_SCHEMA_VERSION};
use syntax::parse::part_01::ParseError;
use syntax::parse::{TK_COLLATE, TK_ID};
use vm::Operand::{Address, Cursor, Database, Int, Label as Jump, Register as Reg};
use vm::{Opcode, P4};

use super::catalog::{find_table_in_schema, force_not_read_only};
use super::sources_txn::{
    code_verify_named_schema, key_info_of_index, may_abort, multi_write, unique_constraint, IndexKey,
};
use super::tables::{clear_stat_tables, destroy_root_page, destroy_table, string_to_id};
use crate::auth::auth_check;
use crate::delete::{
    copy_bytes, database_name, emit, error_parts, generate_index_key, internal, label, op,
    open_index, open_rowid_table, resolve_part_idx_label, root_page, table_lock, DmlServices,
    IndexKeyInput,
};
use crate::dispatch::CompileActions;
use crate::expr::ast_affinity::{expr, expr_list_append, expr_list_check_length, expr_skip_collate};
use crate::expr::emit::ExprEmitServices;
use crate::expr::matching_aggregates::{get_temp_reg, release_temp_reg};
use crate::host::SchemaObject;
use crate::resolve::{Resolver, ResolverServices};
use crate::spine::CompileContext;
use crate::trigger::{drop_trigger_ptr, trigger_list, RowTrigger, TriggerTable};
use crate::wherecode::WhereLowerer;
use crate::whereint::PlanningTable;

type Context<'a, 'b, 'c> = CompileContext<'a, 'b, 'c>;
const ZERO: vm::Operand = Int(0);
const COLUMN_LIMIT: usize = 2;
const MIN_ROW_ESTIMATE: LogEst = 99;
const CREATE_INDEX: i32 = 1;
const CREATE_TEMP_INDEX: i32 = 3;
const DELETE: i32 = 9;
const DROP_INDEX: i32 = 10;
const DROP_TABLE: i32 = 11;
const DROP_TEMP_INDEX: i32 = 12;
const DROP_TEMP_TABLE: i32 = 13;
const DROP_TEMP_VIEW: i32 = 15;
const DROP_VIEW: i32 = 17;
const INSERT: i32 = 18;
const REINDEX: i32 = 27;
const DROP_VTABLE: i32 = 30;

fn sql_error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn record_error(parse: &mut Parse<'_>, error: DbError) -> DbError {
    parse.errors = parse.errors.saturating_add(1);
    parse.tail.with = None;
    parse.error = Some(error.clone());
    error
}

fn name_from_token(token: Token<'_>) -> DbResult<Box<[u8]>> {
    let mut name = copy_bytes(token.bytes)?.into_vec();
    dequote(&mut name)?;
    Ok(name.into_boxed_slice())
}

pub(crate) fn array_allocate<T>(array: &mut Vec<T>, value: T) -> DbResult<usize> {
    let slot = array.len();
    if slot == 0 || slot.is_power_of_two() {
        array.try_reserve_exact(slot.max(1))?;
    } else {
        array.try_reserve(1)?;
    }
    array.push(value);
    Ok(slot)
}

pub(crate) fn id_list_append<'sql>(
    parse: &mut Parse<'sql>,
    list: Option<IdList>,
    token: Token<'sql>,
    identity: Option<IdListId>,
) -> DbResult<IdList> {
    let result = (|| {
        let mut list = list.unwrap_or_default();
        let name = name_from_token(token)?;
        list.0.try_reserve_exact(1)?;
        if parse.tail.mode.in_rename_object() {
            let id = identity.ok_or_else(|| internal("rename identifier list has no identity"))?;
            let item = u16::try_from(list.0.len())
                .map_err(|_| internal("rename identifier list index out of range"))?;
            crate::alter::sqlite3_rename_token_map(
                parse,
                RenameTarget::Identifier { list: id, item },
                token,
            )?;
        }
        list.0.push(IdListItem { name });
        Ok(list)
    })();
    result.map_err(|error| record_error(parse, error))
}

pub(crate) fn id_list_index(list: &IdList, name: &[u8]) -> Option<usize> {
    list.0
        .iter()
        .position(|item| str_i_cmp(&item.name, name) == 0)
}

pub(crate) fn src_list_enlarge(
    parse: &mut Parse<'_>,
    list: &mut SrcList,
    count: usize,
    at: usize,
) -> DbResult<()> {
    let result = (|| {
        let old = list.0.len();
        if at > old || count == 0 {
            return Err(internal("invalid FROM list insertion"));
        }
        super::sources_txn::reserve_sources(list, count)?;
        let needed = old + count;
        list.0.resize_with(needed, SrcItem::default);
        list.0[at..].rotate_right(count);
        Ok(())
    })();
    result.map_err(|error| record_error(parse, error))
}

/// With two tokens, the first is the database and the second is the table.
pub(crate) fn src_list_append(
    parse: &mut Parse<'_>,
    list: Option<SrcList>,
    first: Option<Token<'_>>,
    second: Option<Token<'_>>,
) -> DbResult<SrcList> {
    let second = second.filter(|token| !token.bytes.is_empty());
    let names = (|| {
        if let Some(second) = second {
            let first = first.ok_or_else(|| internal("qualified FROM term has no database"))?;
            Ok((
                Some(name_from_token(second)?),
                SourceBinding::Database(name_from_token(first)?),
            ))
        } else {
            Ok((
                first.map(name_from_token).transpose()?,
                SourceBinding::Unqualified,
            ))
        }
    })();
    let (name, binding) = names.map_err(|error| record_error(parse, error))?;
    let mut list = list.unwrap_or_default();
    let at = list.0.len();
    src_list_enlarge(parse, &mut list, 1, at)?;
    list.0[at].name = name;
    list.0[at].binding = binding;
    Ok(list)
}

pub(crate) struct ForeignKeyRename {
    pub key: ForeignKeyId,
    pub child_columns: Option<ExprListId>,
    pub parent_columns: Option<ExprListId>,
}

pub(crate) struct ForeignKeySpec<'sql> {
    pub child_columns: Option<ExprList>,
    pub parent: Token<'sql>,
    pub parent_columns: Option<ExprList>,
    pub on_delete: ConflictAction,
    pub on_update: ConflictAction,
    pub rename: Option<ForeignKeyRename>,
}

pub(crate) fn create_foreign_key<'sql>(
    context: &mut Context<'_, 'sql, '_>,
    draft: Option<TableId>,
    spec: ForeignKeySpec<'sql>,
) -> Result<(), ParseError> {
    let Some(draft) = draft.filter(|_| !context.tail().mode.in_declare_vtab()) else {
        return Ok(());
    };
    let ForeignKeySpec {
        child_columns,
        parent,
        parent_columns,
        on_delete,
        on_update,
        rename,
    } = spec;
    let table = context.transient_table(draft)?;
    let count = if let Some(child) = &child_columns {
        if parent_columns
            .as_ref()
            .is_some_and(|list| list.0.len() != child.0.len())
        {
            return Err(sql_error(
                "number of columns in foreign key does not match the number of columns in the referenced table",
            )
            .into());
        }
        child.0.len()
    } else {
        let Some(last) = table.columns.last() else {
            return Ok(());
        };
        if parent_columns
            .as_ref()
            .is_some_and(|list| list.0.len() != 1)
        {
            let error = error_parts(
                ResultCode::ERROR,
                &[
                    b"foreign key on ",
                    &last.name,
                    b" should reference only one column of table ",
                    parent.bytes,
                ],
            );
            context.with_diagnostics(|_, diagnostics| {
                diagnostics.record_error_byte_offset(Some(parent.offset));
                Ok(())
            })?;
            return Err(ParseError {
                error,
                span: parent
                    .offset
                    .checked_add(parent.bytes.len())
                    .map(|end| parent.offset..end),
            });
        }
        1
    };
    let mut columns = Vec::new();
    columns.try_reserve_exact(count).map_err(DbError::from)?;
    for i in 0..count {
        let child_index = if let Some(child) = &child_columns {
            let name = child.0[i]
                .name
                .as_deref()
                .ok_or_else(|| internal("missing foreign key column name"))?;
            table
                .columns
                .iter()
                .position(|column| str_i_cmp(&column.name, name) == 0)
                .ok_or_else(|| {
                    error_parts(
                        ResultCode::ERROR,
                        &[b"unknown column \"", name, b"\" in foreign key definition"],
                    )
                })?
        } else {
            table.columns.len() - 1
        };
        columns.push(ForeignKeyColumn {
            child_index: u16::try_from(child_index)
                .map_err(|_| internal("foreign key column out of range"))?,
            parent_name: parent_columns
                .as_ref()
                .map(|list| {
                    copy_bytes(
                        list.0[i]
                            .name
                            .as_deref()
                            .ok_or_else(|| internal("missing foreign key parent column name"))?,
                    )
                })
                .transpose()?,
        });
    }
    let key = FKey {
        child: draft,
        parent_name: name_from_token(parent)?,
        columns,
        deferred: false,
        on_delete,
        on_update,
        action_triggers: [None; 2],
    };
    let TableKind::Ordinary { foreign_keys, .. } = &mut context.transient_table_mut(draft)?.kind
    else {
        return Err(internal("foreign key on a non-ordinary table draft").into());
    };
    foreign_keys.try_reserve(1).map_err(DbError::from)?;
    if context.tail().mode.in_rename_object() {
        let rename = rename.ok_or_else(|| internal("rename foreign key has no identity"))?;
        let tokens = &mut context.tail().rename_tokens;
        tokens.map(RenameTarget::ForeignKeyParent(rename.key), parent)?;
        // One typed rename namespace per key: child slots first, then parent slots.
        for (list, spec, first) in [
            (rename.child_columns, child_columns.as_ref(), 0),
            (rename.parent_columns, parent_columns.as_ref(), count),
        ] {
            if let Some(spec) = spec {
                let list =
                    list.ok_or_else(|| internal("rename foreign key list has no identity"))?;
                for i in 0..spec.0.len() {
                    let item = u16::try_from(i)
                        .map_err(|_| internal("rename foreign key column out of range"))?;
                    let column = u16::try_from(first + i)
                        .map_err(|_| internal("rename foreign key column out of range"))?;
                    tokens.remap(
                        RenameTarget::ExpressionListName { list, item },
                        RenameTarget::ForeignKeyColumn {
                            key: rename.key,
                            column,
                        },
                    );
                }
            }
        }
        context.capture_rename_foreign_key(rename.key)?;
    }
    let TableKind::Ordinary { foreign_keys, .. } = &mut context.transient_table_mut(draft)?.kind
    else {
        return Err(internal("foreign key on a non-ordinary table draft").into());
    };
    foreign_keys.insert(0, key);
    Ok(())
}

pub(crate) fn defer_foreign_key(
    context: &mut Context<'_, '_, '_>,
    draft: Option<TableId>,
    deferred: bool,
) -> DbResult<()> {
    if let Some(draft) = draft {
        if let TableKind::Ordinary { foreign_keys, .. } =
            &mut context.transient_table_mut(draft)?.kind
        {
            if let Some(key) = foreign_keys.first_mut() {
                key.deferred = deferred;
            }
        }
    }
    Ok(())
}

fn db_at(index: usize) -> DbResult<DbId> {
    u8::try_from(index)
        .ok()
        .and_then(DbId::new)
        .ok_or_else(|| internal("too many database slots"))
}

fn search_order(count: usize) -> impl DoubleEndedIterator<Item = DbResult<DbId>> {
    (0..count).map(move |i| db_at(if count > 1 && i < 2 { i ^ 1 } else { i }))
}

fn db_is_named(context: &Context<'_, '_, '_>, db: DbId, name: &[u8]) -> bool {
    let databases = context.connection().databases;
    str_i_cmp(&databases[db.index()].schema_name, name) == 0
        || db == DbId::MAIN && str_i_cmp(name, b"main") == 0
}

fn db_for_schema(context: &Context<'_, '_, '_>, schema: SchemaId) -> DbResult<DbId> {
    db_at(
        context
            .connection()
            .databases
            .iter()
            .position(|db| db.schema == schema)
            .ok_or_else(|| DbError::new(ResultCode::SCHEMA, "schema is no longer attached"))?,
    )
}

fn source_name(source: &SrcList) -> DbResult<(&[u8], Option<&[u8]>)> {
    let [item] = source.0.as_slice() else {
        return Err(internal("expected a single DDL source"));
    };
    let name = item
        .name
        .as_deref()
        .ok_or_else(|| internal("unnamed DDL source"))?;
    match &item.binding {
        SourceBinding::Database(db) => Ok((name, Some(db))),
        SourceBinding::Unqualified => Ok((name, None)),
        _ => Err(internal("unexpected DDL source binding")),
    }
}

fn find_table(
    context: &mut Context<'_, '_, '_>,
    name: &[u8],
    qualifier: Option<&[u8]>,
    fixed: Option<DbId>,
) -> DbResult<Option<TriggerTable>> {
    let databases = context.connection().databases;
    let count = databases.len();
    let qualified = fixed.or(if let Some(name) = qualifier {
        databases
            .iter()
            .position(|db| str_i_cmp(name, &db.schema_name) == 0)
            .map(db_at)
            .transpose()?
            .or_else(|| (str_i_cmp(name, b"main") == 0 && count != 0).then_some(DbId::MAIN))
    } else {
        None
    });
    if qualifier.is_some() && qualified.is_none() {
        return Ok(None);
    }
    for db in search_order(count) {
        let db = db?;
        if qualified.is_some_and(|fixed| fixed != db) {
            continue;
        }
        let tables = &context.catalog_schema(db)?.schema.tables;
        let mut id = tables.find(name);
        if id.is_none() && qualified.is_some() {
            if db == DbId::TEMP
                && [
                    PREFERRED_SCHEMA_TABLE,
                    PREFERRED_TEMP_SCHEMA_TABLE,
                    LEGACY_SCHEMA_TABLE,
                ]
                .iter()
                .any(|alias| str_i_cmp(name, alias) == 0)
            {
                id = tables.find(LEGACY_TEMP_SCHEMA_TABLE);
            } else if str_i_cmp(name, PREFERRED_SCHEMA_TABLE) == 0 {
                id = tables.find(LEGACY_SCHEMA_TABLE);
            }
        }
        if let Some(&id) = id {
            return Ok(Some(TriggerTable { db, id }));
        }
    }
    if qualified.is_none() {
        for (db, preferred) in [
            (DbId::MAIN, PREFERRED_SCHEMA_TABLE),
            (DbId::TEMP, PREFERRED_TEMP_SCHEMA_TABLE),
        ] {
            if db.index() < count && str_i_cmp(name, preferred) == 0 {
                if let Some(&id) = context
                    .catalog_schema(db)?
                    .schema
                    .tables
                    .find(schema_table(db))
                {
                    return Ok(Some(TriggerTable { db, id }));
                }
            }
        }
    }
    Ok(None)
}

fn find_index(
    context: &mut Context<'_, '_, '_>,
    name: &[u8],
    qualifier: Option<&[u8]>,
) -> DbResult<Option<(DbId, IndexId)>> {
    for db in search_order(context.connection().databases.len()) {
        let db = db?;
        if qualifier.is_none_or(|name| db_is_named(context, db, name)) {
            if let Some(&id) = context.catalog_schema(db)?.schema.indexes.find(name) {
                return Ok(Some((db, id)));
            }
        }
    }
    Ok(None)
}

fn missing_object(kind: &[u8], name: &[u8], qualifier: Option<&[u8]>) -> DbError {
    error_parts(
        ResultCode::ERROR,
        &[
            b"no such ",
            kind,
            b": ",
            qualifier.unwrap_or_default(),
            if qualifier.is_some() { b"." } else { b"" },
            name,
        ],
    )
}

enum TableLookup {
    Found(TriggerTable),
    Missing,
    VtabDisabled,
}

fn locate_table(
    context: &mut Context<'_, '_, '_>,
    name: &[u8],
    qualifier: Option<&[u8]>,
    fixed: Option<DbId>,
) -> DbResult<TableLookup> {
    if !context
        .connection()
        .db_flags
        .contains(DbFlags::SCHEMA_KNOWN_OK)
    {
        context.read_schema()?;
    }
    let found = find_table(context, name, qualifier, fixed)?;
    let no_vtab = context.with_parse(|parse| {
        Ok(PrepareFlags(u32::from(parse.prep_flags)).contains(PrepareFlags::NO_VTAB))
    })?;
    if let Some(table) = found {
        if no_vtab && context.catalog_table(table.db, table.id)?.is_virtual() {
            return Ok(TableLookup::VtabDisabled);
        }
        return Ok(TableLookup::Found(table));
    } else if !no_vtab && context.connection().schema_load.busy == SchemaLoadState::Idle {
        if let Some((db, id)) = context.locate_eponymous_table(name)? {
            return Ok(TableLookup::Found(TriggerTable { db, id }));
        }
    }
    Ok(TableLookup::Missing)
}

fn check_schema(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    context.with_parse(|parse| {
        parse.check_schema = true;
        Ok(())
    })
}

fn text(value: &[u8]) -> PrintfArg<'_> {
    PrintfArg::Text(Some(value))
}

fn format_sql(format: &[u8], args: &[PrintfArg<'_>]) -> DbResult<FormattedString> {
    sqlite3_mprintf(format, args, &mut PrintfContext::default())
}

fn nested(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    format: &[u8],
    args: &[PrintfArg<'_>],
) -> DbResult<()> {
    let sql = format_sql(format, args)?;
    context
        .compile_nested(sql.as_ref(), actions)
        .map_err(|error| error.error)
}

fn authorize(
    context: &mut Context<'_, '_, '_>,
    action: i32,
    name: &[u8],
    other: Option<&[u8]>,
    db_name: &[u8],
) -> DbResult<bool> {
    let decision = auth_check(context, action, Some(name), other, Some(db_name))?;
    context.validate_planning_catalog()?;
    match decision {
        AuthorizerDecision::Allow => Ok(true),
        AuthorizerDecision::Ignore => Ok(false),
        AuthorizerDecision::Deny => context.with_parse(|parse| {
            Err(parse
                .error
                .clone()
                .unwrap_or_else(|| DbError::new(ResultCode::AUTH, "not authorized")))
        }),
    }
}

pub(crate) fn read_only_shadow_tables(context: &Context<'_, '_, '_>) -> DbResult<bool> {
    Ok(context
        .connection()
        .flags
        .contains(ConnectionFlags::DEFENSIVE)
        && context.read_only_shadow_tables()?)
}

fn sqlite_suffix(name: &[u8]) -> Option<&[u8]> {
    name.get(..7)
        .filter(|prefix| prefix.eq_ignore_ascii_case(b"sqlite_"))
        .map(|_| &name[7..])
}

fn table_may_not_be_dropped(
    context: &Context<'_, '_, '_>,
    table: &PlanningTable,
) -> DbResult<bool> {
    if let Some(suffix) = sqlite_suffix(&table.name) {
        return Ok(![b"stat".as_slice(), b"parameters"].iter().any(|prefix| {
            suffix
                .get(..prefix.len())
                .is_some_and(|head| head.eq_ignore_ascii_case(prefix))
        }));
    }
    Ok(
        (table.flags.contains(TableFlags::SHADOW) && read_only_shadow_tables(context)?)
            || table.flags.contains(TableFlags::EPONYMOUS),
    )
}

fn change_cookie(context: &mut Context<'_, '_, '_>, db: DbId) -> DbResult<()> {
    let cookie = context.catalog_schema(db)?.schema.cookie.wrapping_add(1);
    op(
        context,
        Opcode::SetCookie,
        [Database(db), Int(BTREE_SCHEMA_VERSION as i32), Int(cookie)],
    )?;
    Ok(())
}

pub(crate) fn code_drop_table(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    target: TriggerTable,
    view: bool,
) -> DbResult<()> {
    let db = target.db;
    let table = context.catalog_table_owned(db, target.id)?;
    let db_name = database_name(context, db)?;
    context.begin_write_operation(db, true)?;
    if table.is_virtual {
        op(context, Opcode::VBegin, [ZERO; 3])?;
    }
    for trigger in trigger_list(context, target, None)? {
        if let RowTrigger::Stored(db, id) = trigger {
            drop_trigger_ptr(context, actions, db, id)?;
        }
    }
    if table.flags.contains(TableFlags::AUTOINCREMENT) {
        nested(
            context,
            actions,
            b"DELETE FROM %Q.sqlite_sequence WHERE name=%Q",
            &[text(&db_name), text(&table.name)],
        )?;
    }
    nested(
        context,
        actions,
        b"DELETE FROM %Q.sqlite_master WHERE tbl_name=%Q and type!='trigger'",
        &[text(&db_name), text(&table.name)],
    )?;
    if !view && !table.is_virtual {
        destroy_table(context, actions, db, &table)?;
    }
    let name = P4::Bytes(Arc::from(table.name));
    if table.is_virtual {
        emit(
            context,
            Opcode::VDestroy,
            [Database(db), ZERO, ZERO],
            name.clone(),
            0,
        )?;
        may_abort(context)?;
    }
    emit(
        context,
        Opcode::DropTable,
        [Database(db), ZERO, ZERO],
        name,
        0,
    )?;
    change_cookie(context, db)
}

pub(crate) fn drop_table<S: DmlServices + CompileActions>(
    context: &mut Context<'_, '_, '_>,
    lowerer: &mut WhereLowerer<S>,
    source: SrcList,
    view: bool,
    if_exists: bool,
) -> DbResult<()> {
    context.read_schema()?;
    let (name, qualifier) = source_name(&source)?;
    let target = match locate_table(context, name, qualifier, None)? {
        TableLookup::Found(target) => target,
        outcome => {
            if matches!(outcome, TableLookup::Missing) {
                check_schema(context)?;
            }
            if if_exists {
                code_verify_named_schema(context, qualifier)?;
                return force_not_read_only(context);
            }
            return Err(missing_object(
                if view { b"view" } else { b"table" },
                name,
                qualifier,
            ));
        }
    };
    let db = target.db;
    let table = context.catalog_table_owned(db, target.id)?;
    let mut module = None;
    if table.is_virtual {
        context.connect_vtab(db, target.id)?;
        let TableKind::Virtual { arguments } = &context.catalog_table(db, target.id)?.kind else {
            return Err(internal("virtual table kind changed during connection"));
        };
        module = Some(copy_bytes(
            arguments
                .first()
                .ok_or_else(|| internal("missing virtual table module"))?,
        )?);
    }
    let db_name = database_name(context, db)?;
    let action = if view {
        if db == DbId::TEMP {
            DROP_TEMP_VIEW
        } else {
            DROP_VIEW
        }
    } else if table.is_virtual {
        DROP_VTABLE
    } else if db == DbId::TEMP {
        DROP_TEMP_TABLE
    } else {
        DROP_TABLE
    };
    if !authorize(context, DELETE, schema_table(db), None, &db_name)?
        || !authorize(
            context,
            action,
            &table.name,
            module.as_deref().filter(|_| !view),
            &db_name,
        )?
        || !authorize(context, DELETE, &table.name, None, &db_name)?
    {
        return Ok(());
    }
    if table_may_not_be_dropped(context, &table)? {
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"table ", &table.name, b" may not be dropped"],
        ));
    }
    if view != table.is_view {
        return Err(error_parts(
            ResultCode::ERROR,
            &[
                if view {
                    b"use DROP TABLE to delete table "
                } else {
                    b"use DROP VIEW to delete view "
                },
                &table.name,
            ],
        ));
    }
    context.begin_write_operation(db, true)?;
    if !view {
        clear_stat_tables(context, &mut lowerer.0, db, false, &table.name)?;
        crate::fkey::fk_drop_table(context, lowerer, &source, target)?;
    }
    code_drop_table(context, &mut lowerer.0, target, view)
}

pub(crate) fn drop_index(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    source: SrcList,
    if_exists: bool,
) -> DbResult<()> {
    context.read_schema()?;
    let (name, qualifier) = source_name(&source)?;
    let Some((db, id)) = find_index(context, name, qualifier)? else {
        check_schema(context)?;
        if if_exists {
            code_verify_named_schema(context, qualifier)?;
            return force_not_read_only(context);
        }
        return Err(missing_object(b"index", name, qualifier));
    };
    let index = context.catalog_index(db, id)?;
    if index.kind != IndexKind::Application {
        return Err(sql_error(
            "index associated with UNIQUE or PRIMARY KEY constraint cannot be dropped",
        ));
    }
    let (index_name, root, table) = (copy_bytes(&index.name)?, index.root, index.table);
    let table_name = copy_bytes(&context.catalog_table(db, table)?.name)?;
    let db_name = database_name(context, db)?;
    let action = if db == DbId::TEMP {
        DROP_TEMP_INDEX
    } else {
        DROP_INDEX
    };
    if !authorize(context, DELETE, schema_table(db), None, &db_name)?
        || !authorize(context, action, &index_name, Some(&table_name), &db_name)?
    {
        return Ok(());
    }
    context.begin_write_operation(db, true)?;
    nested(
        context,
        actions,
        b"DELETE FROM %Q.sqlite_master WHERE name=%Q AND type='index'",
        &[text(&db_name), text(&index_name)],
    )?;
    clear_stat_tables(context, actions, db, true, &index_name)?;
    let SchemaRoot::Page(page) = root else {
        return Err(sql_error("corrupt schema"));
    };
    destroy_root_page(context, actions, db, page)?;
    change_cookie(context, db)?;
    emit(
        context,
        Opcode::DropIndex,
        [Database(db), ZERO, ZERO],
        P4::Bytes(Arc::from(index_name)),
        0,
    )?;
    Ok(())
}

pub(crate) fn allocate_index_object(columns: usize) -> DbResult<Index> {
    fn slots<T>(count: usize, make: impl FnMut() -> T) -> DbResult<Vec<T>> {
        let mut values = Vec::new();
        values.try_reserve_exact(count)?;
        values.resize_with(count, make);
        Ok(values)
    }
    if columns == 0 || columns > i16::MAX as usize {
        return Err(internal("invalid index allocation width"));
    }
    // Names and collations own their bytes instead of borrowing a trailing allocation.
    Ok(Index {
        name: Box::default(),
        columns: slots(columns, || IndexedColumn::Column(0))?,
        row_estimates: slots(columns + 1, || 0)?,
        table: TableId(0),
        affinities: slots(columns, Affinity::default)?,
        schema: SchemaId(0),
        sort_orders: slots(columns, SortFlags::default)?,
        collations: slots(columns, || KeyCollation::IntrinsicBinary)?,
        predicate: None,
        expressions: ExprList::default(),
        root: SchemaRoot::Unassigned,
        row_size_estimate: 0,
        key_columns: (columns - 1) as u16,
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
        not_indexed_columns: 0,
    })
}

pub(crate) fn default_row_est(index: &mut Index, table: &mut LogEst) -> DbResult<()> {
    const PREFIX: [LogEst; 5] = [33, 32, 30, 28, 26];
    if index.has_stat1 {
        return Err(internal("default estimates cannot overwrite stat1"));
    }
    let n = usize::from(index.key_columns);
    let estimates = index
        .row_estimates
        .get_mut(..=n)
        .ok_or_else(|| internal("missing index row estimates"))?;
    *table = (*table).max(MIN_ROW_ESTIMATE);
    estimates[0] = *table - i16::from(index.predicate.is_some()) * 10;
    let copy = PREFIX.len().min(n);
    estimates[1..][..copy].copy_from_slice(&PREFIX[..copy]);
    estimates[1 + copy..].fill(23);
    if index.on_error != ConflictAction::None {
        estimates[n] = 0;
    }
    Ok(())
}

pub(crate) fn has_explicit_nulls(columns: &ExprList) -> DbResult<()> {
    if let Some(column) = columns.0.iter().find(|term| term.explicit_nulls_order) {
        return Err(sql_error(
            if column.sort_flags.contains(SortFlags::DESC)
                == column.sort_flags.contains(SortFlags::BIG_NULL)
            {
                "unsupported use of NULLS FIRST"
            } else {
                "unsupported use of NULLS LAST"
            },
        ));
    }
    Ok(())
}

pub(crate) fn fail_if_concurrent_writer(
    context: &mut Context<'_, '_, '_>,
    target: TriggerTable,
) -> DbResult<()> {
    let root = context.catalog_table(target.db, target.id)?.root;
    op(
        context,
        Opcode::NoWriter,
        [root_page(root)?, Database(target.db), ZERO],
    )?;
    Ok(())
}

pub(crate) fn refill_index(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    db: DbId,
    id: IndexId,
) -> Result<(), RefillError> {
    let index = context.catalog_index_owned(db, id)?;
    refill(
        context,
        services,
        db,
        &index,
        IndexKey::Installed(db, id),
        None,
    )
}

#[derive(Debug)]
pub(crate) enum RefillError {
    Recorded(DbError),
    Fatal(DbError),
}

impl RefillError {
    fn into_error(self) -> DbError {
        match self {
            Self::Recorded(error) | Self::Fatal(error) => error,
        }
    }

    fn key_error(context: &mut Context<'_, '_, '_>, error: DbError) -> Self {
        if !matches!(
            error.code,
            ResultCode::ERROR_MISSING_COLLSEQ | ResultCode::ERROR_RETRY
        ) {
            return Self::Fatal(error);
        }
        // The next REINDEX authorization still runs and may replace this diagnostic.
        match context
            .validate_planning_catalog()
            .and_then(|()| crate::auth::record_error(context, error.clone()))
        {
            Ok(()) => Self::Recorded(error),
            Err(error) => Self::Fatal(error),
        }
    }
}

impl From<DbError> for RefillError {
    fn from(error: DbError) -> Self {
        Self::Fatal(error)
    }
}

fn primary_key(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    table: &PlanningTable,
) -> DbResult<IndexId> {
    for &id in &table.indexes {
        if context.catalog_index(db, id)?.is_primary_key() {
            return Ok(id);
        }
    }
    Err(DbError::new(
        ResultCode::CORRUPT,
        "WITHOUT ROWID table has no primary index",
    ))
}

fn refill(
    context: &mut Context<'_, '_, '_>,
    services: &mut impl ExprEmitServices,
    db: DbId,
    index: &Index,
    key: IndexKey<'_>,
    new_root: Option<Register>,
) -> Result<(), RefillError> {
    let table_cursor = context.alloc_cursors(NonZeroU32::MIN)?;
    let index_cursor = context.alloc_cursors(NonZeroU32::MIN)?;
    let db_name = database_name(context, db)?;
    let decision = auth_check(context, REINDEX, Some(&index.name), None, Some(&db_name))?;
    context.validate_planning_catalog()?;
    // Even after a previous refill failed, authorize this index before
    // checking the parse. No further bytecode is needed for a failed parse.
    if let Some(error) = context.with_parse(|parse| Ok(parse.error.clone()))? {
        return Err(RefillError::Recorded(error));
    }
    if decision != AuthorizerDecision::Allow {
        return Ok(());
    }
    let table = context.catalog_table_owned(db, index.table)?;
    table_lock(context, db, &table, true)?;
    let root = match new_root {
        Some(reg) => Reg(reg),
        None => root_page(index.root)?,
    };
    let key = key_info_of_index(context, key)
        .map_err(|error| RefillError::key_error(context, error))?;
    let sorter = context.alloc_cursors(NonZeroU32::MIN)?;
    let terms = i32::from(index.key_columns);
    emit(
        context,
        Opcode::SorterOpen,
        [Cursor(sorter), ZERO, Int(terms)],
        P4::KeyInfo(Arc::clone(&key)),
        0,
    )?;
    if table.has_rowid() {
        open_rowid_table(context, db, &table, table_cursor, Opcode::OpenRead)?;
    } else {
        let primary = primary_key(context, db, &table)?;
        open_index(context, db, primary, table_cursor, Opcode::OpenRead, 0)
            .map_err(|error| RefillError::key_error(context, error))?;
    }

    let sorted = label(context)?;
    let next_row = label(context)?;
    op(
        context,
        Opcode::Rewind,
        [Cursor(table_cursor), Jump(sorted), ZERO],
    )?;
    context.resolve_label(next_row)?;
    let record = context.with_parse(get_temp_reg)?;
    multi_write(context)?;
    let result = (|| {
        let row = generate_index_key(
            context,
            services,
            IndexKeyInput {
                index,
                data: table_cursor,
                output: Some(record),
                prefix_only: false,
                skip_partial: true,
                prior: None,
            },
        )?;
        op(
            context,
            Opcode::SorterInsert,
            [Cursor(sorter), Reg(record), ZERO],
        )?;
        resolve_part_idx_label(context, row.skip)?;
        op(
            context,
            Opcode::Next,
            [Cursor(table_cursor), Jump(next_row), ZERO],
        )?;
        context.resolve_label(sorted)?;
        if new_root.is_none() {
            op(context, Opcode::Clear, [root, Database(db), ZERO])?;
        }
        let flags = OPFLAG_BULKCSR
            | if new_root.is_some() {
                OPFLAG_P2ISREG
            } else {
                0
            };
        emit(
            context,
            Opcode::OpenWrite,
            [Cursor(index_cursor), root, Database(db)],
            P4::KeyInfo(key),
            u16::from(flags),
        )?;
        let done = label(context)?;
        let next_record = label(context)?;
        op(
            context,
            Opcode::SorterSort,
            [Cursor(sorter), Jump(done), ZERO],
        )?;
        if index.is_unique() {
            let insert = label(context)?;
            let go = op(context, Opcode::Goto, [ZERO, Jump(insert), ZERO])?;
            context.resolve_label(next_record)?;
            emit(
                context,
                Opcode::SorterCompare,
                [Cursor(sorter), Address(go), Reg(record)],
                P4::Int32(terms),
                0,
            )?;
            unique_constraint(context, ConflictAction::Abort, index, &table.name, &table.columns)?;
            context.resolve_label(insert)?;
        } else {
            may_abort(context)?;
            context.resolve_label(next_record)?;
        }
        op(
            context,
            Opcode::SorterData,
            [Cursor(sorter), Reg(record), Cursor(index_cursor)],
        )?;
        if !index.ascending_key_bug {
            op(context, Opcode::SeekEnd, [Cursor(index_cursor), ZERO, ZERO])?;
        }
        emit(
            context,
            Opcode::IdxInsert,
            [Cursor(index_cursor), Reg(record), ZERO],
            P4::None,
            u16::from(OPFLAG_USESEEKRESULT),
        )?;
        op(
            context,
            Opcode::SorterNext,
            [Cursor(sorter), Jump(next_record), ZERO],
        )?;
        context.resolve_label(done)?;
        for cursor in [table_cursor, index_cursor, sorter] {
            op(context, Opcode::Close, [Cursor(cursor), ZERO, ZERO])?;
        }
        Ok(())
    })();
    context.with_parse(|parse| {
        release_temp_reg(parse, record);
        Ok(())
    })?;
    result.map_err(RefillError::Fatal)
}

/// Indexes owned by a single CREATE TABLE draft. At schema-load completion the
/// caller publishes them in this order with `install_schema_table_with_indexes`.
pub(crate) struct TableIndexes {
    pub table: TableId,
    pub indexes: Vec<Index>,
    pub rename_duplicates: Vec<Index>,
}

impl TableIndexes {
    pub(crate) fn new(table: TableId) -> Self {
        Self {
            table,
            indexes: Vec::new(),
            rename_duplicates: Vec::new(),
        }
    }
}

fn check_index_name(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    name: &[u8],
    table: &[u8],
) -> DbResult<()> {
    let view = context.connection();
    let extra_checks = SQLITE3_CONFIG
        .read()
        .map_err(|_| internal("poisoned SQLite configuration"))?
        .extra_schema_checks;
    let writable = view.flags.contains(ConnectionFlags::WRITE_SCHEMA)
        && !view.flags.contains(ConnectionFlags::DEFENSIVE);
    if !extra_checks || writable || view.schema_load.imposter_table != ImposterMode::Off {
        return Ok(());
    }
    if view.schema_load.busy != SchemaLoadState::Idle {
        let row = context.schema_load_row()?;
        if row
            .object_type
            .is_none_or(|actual| str_i_cmp(actual, b"index") != 0)
            || row.name.is_none_or(|actual| str_i_cmp(actual, name) != 0)
            || row
                .table_name
                .is_none_or(|actual| str_i_cmp(actual, table) != 0)
        {
            return Err(sql_error(""));
        }
    } else if (!context.is_nested() && sqlite_suffix(name).is_some())
        || (read_only_shadow_tables(context)? && context.shadow_table_name(db, name)?)
    {
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"object name reserved for internal use: ", name],
        ));
    }
    Ok(())
}

fn named_index_target(
    context: &mut Context<'_, '_, '_>,
    source: &SrcList,
    first: Token<'_>,
    second: Option<Token<'_>>,
) -> Result<TriggerTable, ParseError> {
    let (table, qualifier) = source_name(source)?;
    let view = context.connection();
    let loading = view.schema_load.busy != SchemaLoadState::Idle;
    let vacuum = view.db_flags.contains(DbFlags::VACUUM);
    let mut db = view.schema_load.db.unwrap_or(DbId::MAIN);
    if second.is_some() {
        if loading {
            return Err(sql_error("corrupt database").into());
        }
        let name = name_from_token(first)?;
        let found = (0..view.databases.len())
            .rev()
            .map(db_at)
            .find(|candidate| {
                candidate
                    .as_ref()
                    .is_ok_and(|&db| db_is_named(context, db, &name))
            })
            .transpose()?;
        let Some(found) = found else {
            return super::token_error(
                context,
                first,
                error_parts(ResultCode::ERROR, &[b"unknown database ", first.bytes]),
            );
        };
        db = found;
    } else if !loading
        && !vacuum
        && !context.tail().mode.in_rename_object()
        && find_table(context, table, qualifier, None)?
            .is_some_and(|target| target.db == DbId::TEMP)
    {
        db = DbId::TEMP;
    }
    let fixed = (db != DbId::TEMP).then_some(db);
    let db_name = database_name(context, db)?;
    if db != DbId::TEMP && qualifier.is_some_and(|name| !db_is_named(context, db, name)) {
        return Err(error_parts(
            ResultCode::ERROR,
            &[
                b"index ",
                second.unwrap_or(first).bytes,
                b" cannot reference objects in database ",
                qualifier.unwrap_or_default(),
            ],
        )
        .into());
    }
    let search = if fixed.is_some() {
        Some(db_name.as_ref())
    } else {
        qualifier
    };
    let target = match locate_table(context, table, search, fixed)? {
        TableLookup::Found(target) => target,
        TableLookup::Missing => {
            check_schema(context)?;
            return Err(missing_object(b"table", table, search).into());
        }
        TableLookup::VtabDisabled => return Err(missing_object(b"table", table, search).into()),
    };
    if db == DbId::TEMP && target.db != db {
        return Err(error_parts(
            ResultCode::ERROR,
            &[
                b"cannot create a TEMP index on non-TEMP table \"",
                &context.catalog_table(target.db, target.id)?.name,
                b"\"",
            ],
        )
        .into());
    }
    Ok(target)
}

fn collation_name(collation: &KeyCollation) -> &[u8] {
    match collation {
        KeyCollation::IntrinsicBinary => b"BINARY",
        KeyCollation::Named(name) => name,
    }
}

fn index_term_match(a: &Index, i: usize, b: &Index, j: usize) -> bool {
    a.columns[i] == b.columns[j]
        && str_i_cmp(
            collation_name(&a.collations[i]),
            collation_name(&b.collations[j]),
        ) == 0
}

fn link_automatic(
    draft: &mut TableIndexes,
    index: Index,
    renaming: bool,
) -> DbResult<Option<Index>> {
    let width = usize::from(index.key_columns);
    if let Some(position) = draft.indexes.iter().position(|prior| {
        prior.key_columns == index.key_columns
            && (0..width).all(|i| index_term_match(prior, i, &index, i))
    }) {
        let prior = &mut draft.indexes[position];
        if prior.on_error != index.on_error
            && prior.on_error != ConflictAction::Default
            && index.on_error != ConflictAction::Default
        {
            return Err(sql_error("conflicting ON CONFLICT clauses specified"));
        }
        if prior.on_error == ConflictAction::Default {
            prior.on_error = index.on_error;
        }
        if index.is_primary_key() {
            prior.kind = index.kind;
        }
        if prior.on_error == ConflictAction::Replace {
            let after = draft.indexes[position + 1..]
                .iter()
                .take_while(|i| i.on_error != ConflictAction::Replace)
                .count();
            draft.indexes[position..=position + after].rotate_left(1);
        }
        if renaming {
            draft.rename_duplicates.try_reserve(1)?;
            draft.rename_duplicates.insert(0, index);
        }
        Ok(None)
    } else {
        draft.indexes.try_reserve(1)?;
        Ok(Some(index))
    }
}

fn fill_index_term(
    index: &mut Index,
    table: &Table,
    i: usize,
    term: &ExprListItem,
    format: u8,
    automatic: bool,
) -> DbResult<()> {
    let bare = expr_skip_collate(&term.expr);
    let column = if bare.op == ExprOp::Column {
        let number = if bare.column_or_variable < 0 {
            table.integer_primary_key_column
        } else {
            Some(bare.column_or_variable as u16)
        };
        if bare.column_or_variable >= 0 {
            let col = table
                .columns
                .get(bare.column_or_variable as usize)
                .ok_or_else(|| internal("index column out of range"))?;
            index.unique_not_null &= col.not_null != ConflictAction::None;
            if col.flags.contains(ColumnFlags::VIRTUAL) {
                index.has_virtual_column = true;
                index.has_expression = true;
            }
        }
        number.map_or(IndexedColumn::Rowid, IndexedColumn::Column)
    } else {
        if automatic {
            return Err(sql_error(
                "expressions prohibited in PRIMARY KEY and UNIQUE constraints",
            ));
        }
        index.unique_not_null = false;
        index.has_expression = true;
        IndexedColumn::Expression
    };
    let col = match column {
        IndexedColumn::Column(n) => Some(
            table
                .columns
                .get(usize::from(n))
                .ok_or_else(|| internal("index column out of range"))?,
        ),
        _ => None,
    };
    let name = if term.expr.op == ExprOp::Token(TK_COLLATE) {
        let ExprLiteral::Token(name) = &term.expr.literal else {
            return Err(internal("missing index collation name"));
        };
        Some(name.as_ref())
    } else {
        col.and_then(|column| column.collation.as_deref())
    };
    index.columns[i] = column;
    index.collations[i] = match name {
        Some(name) => KeyCollation::Named(copy_bytes(name)?),
        None => KeyCollation::IntrinsicBinary,
    };
    index.sort_orders[i] = if format >= 4 {
        term.sort_flags
    } else {
        SortFlags::default()
    };
    Ok(())
}

fn finish_index(
    index: &mut Index,
    table: &Table,
    columns: ExprList,
    primary: Option<&Index>,
    automatic: bool,
    renaming: bool,
) -> DbResult<()> {
    let width = columns.0.len();
    let mut total = width;
    if let Some(primary) = primary {
        let keys = usize::from(primary.key_columns);
        if keys > primary.columns.len()
            || keys > primary.collations.len()
            || keys > primary.sort_orders.len()
        {
            return Err(DbError::new(
                ResultCode::CORRUPT,
                "incomplete WITHOUT ROWID primary key",
            ));
        }
        for i in 0..keys {
            if (0..width).any(|j| index_term_match(index, j, primary, i)) {
                continue;
            }
            let IndexedColumn::Column(n) = primary.columns[i] else {
                return Err(internal("WITHOUT ROWID primary key has an unnamed column"));
            };
            index.columns[total] = IndexedColumn::Column(n);
            index.collations[total] = match &primary.collations[i] {
                KeyCollation::IntrinsicBinary => KeyCollation::IntrinsicBinary,
                KeyCollation::Named(name) => KeyCollation::Named(copy_bytes(name)?),
            };
            index.sort_orders[total] = primary.sort_orders[i];
            total += 1;
        }
    } else {
        index.columns[total] = IndexedColumn::Rowid;
        total += 1;
    }
    index.columns.truncate(total);
    index.collations.truncate(total);
    index.sort_orders.truncate(total);
    index.row_estimates.truncate(total + 1);

    if renaming || index.columns.contains(&IndexedColumn::Expression) {
        index.expressions = columns;
    }
    index.affinities.clear();
    crate::insert::sqlite3_index_affinity_str(table, index)?;
    index.not_indexed_columns = !0;
    let mut size = 0;
    for &column in &index.columns {
        if let IndexedColumn::Column(n) = column {
            let column = &table.columns[usize::from(n)];
            if u32::from(n) < BMS - 1 && !column.flags.contains(ColumnFlags::VIRTUAL) {
                index.not_indexed_columns &= !(1 << n);
            }
            size += u64::from(column.size_estimate);
        } else {
            size += 1;
        }
    }
    if !automatic {
        index.row_size_estimate = log_est(size * 4);
        index.covering = total >= table.columns.len()
            && (0..table.columns.len()).all(|i| {
                table.integer_primary_key_column == Some(i as u16)
                    || index.columns.contains(&IndexedColumn::Column(i as u16))
            });
    }
    Ok(())
}

fn stored_index_sql(
    context: &mut Context<'_, '_, '_>,
    name: Token<'_>,
    unique: bool,
) -> DbResult<FormattedString> {
    let tail = context.tail();
    let last = tail
        .last_token
        .ok_or_else(|| internal("CREATE INDEX has no final token"))?;
    let end = last
        .offset
        .checked_add(last.bytes.len())
        .ok_or_else(|| internal("invalid CREATE INDEX token span"))?;
    let mut span = tail
        .sql_tail
        .get(name.offset..end)
        .ok_or_else(|| internal("CREATE INDEX token span is outside SQL input"))?;
    if let Some(without) = span.strip_suffix(b";") {
        span = without;
    }
    format_sql(
        if unique {
            b"CREATE UNIQUE INDEX %s"
        } else {
            b"CREATE INDEX %s"
        },
        &[text(span)],
    )
}

fn create_index_root(
    context: &mut Context<'_, '_, '_>,
    services: &mut (impl CompileActions + ExprEmitServices),
    db: DbId,
    table: &TableName,
    index: &mut Index,
    sql: Option<&[u8]>,
    automatic: bool,
) -> DbResult<()> {
    let db_name = database_name(context, db)?;
    let root = context.alloc_registers(NonZeroU32::MIN)?;
    context.begin_write_operation(db, true)?;
    // An automatic index's table does not have a catalog root yet.
    if !automatic {
        fail_if_concurrent_writer(
            context,
            TriggerTable {
                db,
                id: index.table,
            },
        )?;
    }
    // WITHOUT ROWID conversion may patch this instruction to skip an implied index.
    let skip = op(context, Opcode::Noop, [ZERO; 3])?;
    index.root = SchemaRoot::CreateInstruction(skip);
    op(
        context,
        Opcode::CreateBtree,
        [Database(db), Reg(root), Int(i32::from(BTREE_BLOBKEY))],
    )?;
    nested(
        context,
        services,
        b"INSERT INTO %Q.sqlite_master VALUES('index',%Q,%Q,#%u,%Q);",
        &[
            text(&db_name),
            text(&index.name),
            text(&table.name),
            PrintfArg::Unsigned(u64::from(root.0)),
            PrintfArg::Text(sql),
        ],
    )?;
    if !automatic {
        refill(
            context,
            services,
            db,
            index,
            IndexKey::Draft(index),
            Some(root),
        )
        .map_err(RefillError::into_error)?;
        change_cookie(context, db)?;
        let filter = format_sql(b"name='%q' AND type='index'", &[text(&index.name)])?;
        let count = context.connection().databases.len();
        let mut attached = Vec::new();
        attached.try_reserve_exact(count)?;
        for i in 0..count {
            let db = db_at(i)?;
            attached.push((db, context.catalog_schema(db)?.shared_cache));
        }
        context.with_vdbe(|vdbe| {
            vdbe.add_parse_schema(db, Some(Arc::from(filter.as_ref())), 0, attached)?;
            Ok(())
        })?;
        op(context, Opcode::Expire, [ZERO, Int(1), ZERO])?;
    }
    context.with_vdbe(|vdbe| vdbe.code().jump_here(skip))
}

struct TableName {
    name: Box<[u8]>,
    flags: TableFlags,
    ordinary: bool,
    view: bool,
}

fn index_table<'a>(
    context: &'a mut Context<'_, '_, '_>,
    target: TriggerTable,
    automatic: bool,
) -> DbResult<&'a Table> {
    if automatic {
        context.transient_table(target.id)
    } else {
        context.catalog_table(target.db, target.id)
    }
}

pub(crate) fn create_index<'sql>(
    context: &mut Context<'_, 'sql, '_>,
    services: &mut (impl CompileActions + ResolverServices + ExprEmitServices),
    spec: CreateIndexSpec<'sql>,
    draft: Option<&mut TableIndexes>,
) -> Result<(), ParseError> {
    let CreateIndexSpec {
        first,
        second,
        source,
        mut columns,
        conflict,
        start,
        mut predicate,
        sort,
        if_not_exists,
        kind,
    } = spec;
    context.with_parse(|parse| match &parse.error {
        Some(error) => Err(error.clone()),
        None if parse.errors != 0 => Err(sql_error("SQL compilation failed")),
        None => Ok(()),
    })?;
    let mode = context.tail().mode;
    if mode.in_declare_vtab() && kind != IndexKind::PrimaryKey {
        return Ok(());
    }
    context.read_schema()?;
    has_explicit_nulls(&columns)?;
    let loading = context.connection().schema_load.busy != SchemaLoadState::Idle;
    let renaming = mode.in_rename_object();
    let (target, name_token, draft) = if let Some(source) = source {
        let first = first.ok_or_else(|| internal("CREATE INDEX has no name"))?;
        let second = second.filter(|token| !token.bytes.is_empty());
        (
            named_index_target(context, &source, first, second)?,
            Some(second.unwrap_or(first)),
            None,
        )
    } else {
        let Some(draft) = draft else {
            return Ok(());
        };
        let db = db_for_schema(context, context.transient_table(draft.table)?.schema)?;
        (
            TriggerTable {
                db,
                id: draft.table,
            },
            None,
            Some(draft),
        )
    };
    let db = target.db;
    let automatic = draft.is_some();
    let table = {
        let table = index_table(context, target, automatic)?;
        TableName {
            name: copy_bytes(&table.name)?,
            flags: table.flags,
            ordinary: table.is_ordinary(),
            view: table.is_view(),
        }
    };
    if !loading
        && ((!automatic && sqlite_suffix(&table.name).is_some())
            || (table.flags.contains(TableFlags::SHADOW) && read_only_shadow_tables(context)?))
    {
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"table ", &table.name, b" may not be indexed"],
        )
        .into());
    }
    if !table.ordinary {
        return Err(sql_error(if table.view {
            "views may not be indexed"
        } else {
            "virtual tables may not be indexed"
        })
        .into());
    }

    let name = if let Some(token) = name_token {
        let name = name_from_token(token)?;
        check_index_name(context, db, &name, &table.name)?;
        if !renaming {
            if !loading && find_table_in_schema(context, db, &name)?.is_some() {
                return Err(error_parts(
                    ResultCode::ERROR,
                    &[b"there is already a table named ", &name],
                )
                .into());
            }
            if context
                .catalog_schema(db)?
                .schema
                .indexes
                .find(&name)
                .is_some()
            {
                if !if_not_exists {
                    return Err(error_parts(
                        ResultCode::ERROR,
                        &[b"index ", &name, b" already exists"],
                    )
                    .into());
                }
                if loading {
                    return Err(sql_error("").into());
                }
                context.code_verify_schema(db)?;
                return force_not_read_only(context).map_err(ParseError::from);
            }
        }
        name
    } else {
        let ordinal = draft.as_ref().map_or(1, |draft| draft.indexes.len() + 1);
        let prefix = if mode.is_special() {
            b"sqlite_butoindex".as_slice()
        } else {
            b"sqlite_autoindex"
        };
        let name = format_sql(
            b"%s_%s_%u",
            &[
                text(prefix),
                text(&table.name),
                PrintfArg::Unsigned(ordinal as u64),
            ],
        )?;
        copy_bytes(name.as_ref())?
    };
    let db_name = database_name(context, db)?;
    if !renaming
        && (!authorize(context, INSERT, schema_table(db), None, &db_name)?
            || !authorize(
                context,
                if db == DbId::TEMP {
                    CREATE_TEMP_INDEX
                } else {
                    CREATE_INDEX
                },
                &name,
                Some(&table.name),
                &db_name,
            )?)
    {
        return Ok(());
    }

    let limit = context.connection().limits[COLUMN_LIMIT];
    if columns.0.is_empty() && automatic {
        let column = context
            .transient_table_mut(target.id)?
            .columns
            .last_mut()
            .ok_or_else(|| internal("automatic index has no column"))?;
        column.flags.insert(ColumnFlags::UNIQUE);
        expr_list_append(
            &mut columns,
            expr(ExprOp::Token(TK_ID), Some(&column.name))?,
        )?;
        columns.0[0].sort_flags = sort;
    } else {
        context.with_diagnostics(|parse, diagnostics| {
            expr_list_check_length(parse, &columns, limit, "index", diagnostics)
        })?;
    }
    let width = columns.0.len();
    if width == 0 {
        return Err(internal("index has no key columns").into());
    }
    let primary = if !automatic && table.flags.contains(TableFlags::WITHOUT_ROWID) {
        let table = context.catalog_table_owned(db, target.id)?;
        let primary = primary_key(context, db, &table)?;
        Some(context.catalog_index_owned(db, primary)?)
    } else {
        None
    };
    let capacity = width
        .checked_add(primary.as_ref().map_or(1, |i| usize::from(i.key_columns)))
        .ok_or_else(|| internal("invalid index allocation width"))?;
    let mut index = allocate_index_object(capacity)?;
    let catalog = context.catalog_schema(db)?;
    let format = catalog.schema.file_format;
    index.schema = catalog.id;
    index.on_error = conflict;
    index.unique_not_null = index.is_unique();
    index.kind = kind;
    index.table = target.id;
    index.name = name;
    index.key_columns = width as u16;

    let mut scopes = ResolverScopes::default();
    let mut resolver = Resolver::new(services, &mut scopes);
    if let Some(predicate) = predicate.as_mut() {
        resolver.resolve_self_reference(
            context,
            Some(target.id),
            NameFlags::PART_IDX,
            Some(predicate),
            None,
        )?;
    }
    index.predicate = predicate;
    for (i, term) in columns.0.iter_mut().enumerate() {
        if term.expr.op == ExprOp::Token(TK_COLLATE) && term.expr.left.is_none() {
            return Err(internal("missing COLLATE operand").into());
        }
        string_to_id(&mut term.expr);
        resolver.resolve_self_reference(
            context,
            Some(target.id),
            NameFlags::IDX_EXPR,
            Some(&mut term.expr),
            None,
        )?;
        fill_index_term(
            &mut index,
            index_table(context, target, automatic)?,
            i,
            term,
            format,
            automatic,
        )?;
        if !loading {
            let name = collation_name(&index.collations[i]);
            let result = context.with_collations(|parse, host| {
                host.locate_coll_seq(parse, name, SchemaLoadState::Idle)
                    .map(|result| matches!(result, CollationLookup::Callable(_)))
            });
            if result.is_ok()
                || matches!(&result, Err(error) if error.code == ResultCode::ERROR_MISSING_COLLSEQ)
            {
                context.validate_planning_catalog()?;
            }
            if !result? {
                return Err(error_parts(
                    ResultCode::ERROR_MISSING_COLLSEQ,
                    &[b"no such collation sequence: ", name],
                )
                .into());
            }
        }
    }
    finish_index(
        &mut index,
        index_table(context, target, automatic)?,
        columns,
        primary.as_ref(),
        automatic,
        renaming,
    )?;
    let mut rows = index_table(context, target, automatic)?.row_estimate;
    let raise_rows = rows < MIN_ROW_ESTIMATE;
    default_row_est(&mut index, &mut rows)?;
    if automatic {
        context.transient_table_mut(target.id)?.row_estimate = rows;
    } else if raise_rows {
        context.raise_table_row_estimate(db, target.id, rows)?;
    }

    if let Some(draft) = draft {
        let Some(mut index) = link_automatic(draft, index, renaming)? else {
            return Ok(());
        };
        if !loading
            && !renaming
            && !table.flags.contains(TableFlags::WITHOUT_ROWID)
            && !mode.in_declare_vtab()
        {
            create_index_root(context, services, db, &table, &mut index, None, true)?;
        }
        let at = if index.on_error == ConflictAction::Replace {
            draft
                .indexes
                .iter()
                .take_while(|prior| prior.on_error != ConflictAction::Replace)
                .count()
        } else {
            0
        };
        draft.indexes.insert(at, index);
    } else if renaming {
        if context.tail().new_index.is_some() {
            return Err(internal("rename parse already has an index").into());
        }
        context.tail().new_index = Some(index);
    } else if loading {
        index.root = SchemaRoot::Page(context.connection().schema_load.new_root_page);
        let table = context.catalog_table_owned(db, target.id)?;
        for id in table.indexes {
            if context.catalog_index(db, id)?.root == index.root {
                return Err(DbError::new(ResultCode::CORRUPT, "invalid rootpage").into());
            }
        }
        context.install_schema_object(db, SchemaObject::Index(index))?;
    } else {
        let token = name_token
            .filter(|_| start.is_some())
            .ok_or_else(|| internal("named index has no CREATE INDEX SQL span"))?;
        let sql = stored_index_sql(context, token, index.is_unique())?;
        create_index_root(
            context,
            services,
            db,
            &table,
            &mut index,
            Some(sql.as_ref()),
            false,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{Column, ColumnType, ParseMode};
    use syntax::parse::part_01::{Minor, Reduction, Rule, StackEntry};

    use crate::delete::tests::{compile, Host, CHILD, INDEX};
    use crate::expr::ast_affinity::expr_int32;

    fn token(bytes: &[u8]) -> Token<'_> {
        Token { bytes, offset: 0 }
    }

    fn column(name: &[u8]) -> Column {
        Column {
            name: name.into(),
            declared_type: None,
            standard_type: ColumnType::Custom,
            collation: None,
            affinity: Affinity::Text,
            not_null: ConflictAction::None,
            size_estimate: 3,
            name_hash: core::util::str_i_hash(Some(name)),
            default_index: None,
            flags: ColumnFlags::default(),
        }
    }

    fn named_columns(names: &[&[u8]]) -> ExprList {
        let mut columns = ExprList::default();
        for &name in names {
            expr_list_append(
                &mut columns,
                expr(ExprOp::Token(TK_ID), Some(name)).unwrap(),
            )
            .unwrap();
            columns.0.last_mut().unwrap().name = Some(name.into());
        }
        columns
    }

    #[test]
    fn lists_preserve_names_and_reject_overflow_before_moving_items() {
        let mut parse = Parse::default();
        parse.tail.mode = ParseMode::Rename;
        let id = IdListId(5);
        let quoted = token(b"\"A\"\"b\"");
        let ids = id_list_append(&mut parse, None, quoted, Some(id)).unwrap();
        let ids = id_list_append(&mut parse, Some(ids), token(b"[a\"B]"), Some(id)).unwrap();
        assert_eq!(id_list_index(&ids, b"a\"B"), Some(0));
        assert_eq!(id_list_index(&ids, b"a"), None);
        assert_eq!(
            parse
                .tail
                .rename_tokens
                .lookup(RenameTarget::Identifier { list: id, item: 0 }),
            Some(quoted)
        );
        drop(ids);

        let mut src = src_list_append(
            &mut parse,
            None,
            Some(token(b"[aux db]")),
            Some(token(b"`T``x`")),
        )
        .unwrap();
        src.0[0].cursor = Some(core::sqliteint::CursorId(4));
        let mut src = src_list_append(&mut parse, Some(src), None, None).unwrap();
        assert!(src.0[1].name.is_none());
        src_list_enlarge(&mut parse, &mut src, 2, 0).unwrap();
        assert!(src.0[..2]
            .iter()
            .all(|item| item.cursor.is_none() && item.name.is_none()));
        assert_eq!(src.0[2].name.as_deref(), Some(b"T`x".as_slice()));
        assert!(
            matches!(&src.0[2].binding, SourceBinding::Database(db) if db.as_ref() == b"aux db")
        );
        assert_eq!(src.0[2].cursor, Some(core::sqliteint::CursorId(4)));
        src.0.shrink_to_fit();
        let before = src.0.len();
        let error =
            src_list_enlarge(
                &mut parse,
                &mut src,
                super::super::sources_txn::MAX_FROM_TERMS - before,
                1,
            )
            .unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"too many FROM clause terms, max: 200"
        );
        assert_eq!(parse.error, Some(error));
        assert_eq!(src.0.len(), before);
        assert_eq!(src.0[2].name.as_deref(), Some(b"T`x".as_slice()));

        let mut array = vec![17, 24, 31];
        let slot = array_allocate(&mut array, 0).unwrap();
        assert_eq!(slot, 3);
        assert_eq!(array, [17, 24, 31, 0]);
    }

    #[test]
    fn foreign_keys_link_only_after_validation_and_defer_the_latest_key() {
        let mut host = Host::new();
        compile(&mut host, |context, _| {
            let mut table = Host::new().child;
            table.columns.extend([column(b"first"), column(b"last")]);
            let draft = context.store_transient_table(table)?;
            let spec = |child_columns, parent_columns| ForeignKeySpec {
                child_columns,
                parent: token(b"[No Such Parent]"),
                parent_columns,
                on_delete: ConflictAction::Cascade,
                on_update: ConflictAction::Restrict,
                rename: None,
            };
            create_foreign_key(context, Some(draft), spec(None, None)).map_err(|err| err.error)?;
            defer_foreign_key(context, Some(draft), true)?;
            let bad = create_foreign_key(
                context,
                Some(draft),
                spec(None, Some(named_columns(&[b"a", b"b"]))),
            )
            .unwrap_err();
            assert_eq!(
                bad.error.message_bytes(),
                b"foreign key on last should reference only one column of table [No Such Parent]"
            );
            let bad =
                create_foreign_key(context, Some(draft), spec(Some(named_columns(&[b"bad"])), None))
                    .unwrap_err();
            assert_eq!(
                bad.error.message_bytes(),
                b"unknown column \"bad\" in foreign key definition"
            );
            create_foreign_key(
                context,
                Some(draft),
                spec(
                    Some(named_columns(&[b"FIRST", b"last"])),
                    Some(named_columns(&[b"x", b"y"])),
                ),
            )
            .map_err(|err| err.error)?;
            let TableKind::Ordinary { foreign_keys, .. } =
                &context.transient_table(draft)?.kind
            else {
                panic!("expected an ordinary table draft");
            };
            assert_eq!(foreign_keys.len(), 2);
            assert_eq!(foreign_keys[0].parent_name.as_ref(), b"No Such Parent");
            assert_eq!(foreign_keys[0].on_delete, ConflictAction::Cascade);
            assert_eq!(foreign_keys[0].on_update, ConflictAction::Restrict);
            assert_eq!(foreign_keys[0].columns[0].child_index, 0);
            assert_eq!(
                foreign_keys[0].columns[1].parent_name.as_deref(),
                Some(b"y".as_slice())
            );
            assert!(!foreign_keys[0].deferred);
            assert!(foreign_keys[1].deferred);
            assert_eq!(foreign_keys[1].columns[0].child_index, 1);
            assert!(foreign_keys[1].columns[0].parent_name.is_none());
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn default_estimates_and_constraint_merges_follow_key_width_and_conflict_order() {
        let mut rows = 42;
        let mut index = allocate_index_object(8).unwrap();
        index.predicate = Some(expr_int32(0).unwrap());
        index.on_error = ConflictAction::Abort;
        default_row_est(&mut index, &mut rows).unwrap();
        assert_eq!(rows, 99);
        assert_eq!(&index.row_estimates[..8], &[89, 33, 32, 30, 28, 26, 23, 0]);

        let mut draft = TableIndexes::new(TableId(7));
        for col in 0..2 {
            let mut prior = allocate_index_object(2).unwrap();
            prior.columns[0] = IndexedColumn::Column(col);
            prior.on_error = ConflictAction::Default;
            draft.indexes.push(prior);
        }
        let primary = || {
            let mut index = allocate_index_object(2).unwrap();
            index.kind = IndexKind::PrimaryKey;
            index.sort_orders[0] = SortFlags::DESC;
            index
        };
        let mut replacement = primary();
        replacement.on_error = ConflictAction::Replace;
        assert!(link_automatic(&mut draft, replacement, false)
            .unwrap()
            .is_none());
        assert_eq!(draft.indexes[1].kind, IndexKind::PrimaryKey);
        assert_eq!(draft.indexes[1].on_error, ConflictAction::Replace);
        let mut conflicting = primary();
        conflicting.on_error = ConflictAction::Ignore;
        assert_eq!(
            link_automatic(&mut draft, conflicting, false)
                .unwrap_err()
                .message_bytes(),
            b"conflicting ON CONFLICT clauses specified",
        );
        let mut different = primary();
        different.collations[0] = KeyCollation::Named(b"NOCASE".as_slice().into());
        assert!(link_automatic(&mut draft, different, false)
            .unwrap()
            .is_some());
    }

    #[test]
    fn without_rowid_suffix_matches_collations_not_sort_order() {
        let mut table = Host::new().child;
        table.flags.insert(TableFlags::WITHOUT_ROWID);
        table.columns.extend([column(b"a"), column(b"b")]);
        let mut primary = allocate_index_object(2).unwrap();
        primary.columns = vec![IndexedColumn::Column(0), IndexedColumn::Column(1)];
        primary.key_columns = 2;
        primary.collations[1] = KeyCollation::Named(b"NOCASE".as_slice().into());
        primary.sort_orders[1] = SortFlags::DESC;
        let mut terms = ExprList::default();
        for col in 0..2 {
            let mut key = expr(ExprOp::Column, None).unwrap();
            key.column_or_variable = col;
            expr_list_append(&mut terms, key).unwrap();
            terms.0.last_mut().unwrap().sort_flags = SortFlags::DESC;
        }
        let mut index = allocate_index_object(4).unwrap();
        index.key_columns = 2;
        for (i, term) in terms.0.iter().enumerate() {
            fill_index_term(&mut index, &table, i, term, 3, false).unwrap();
        }
        finish_index(&mut index, &table, terms, Some(&primary), false, false).unwrap();
        assert_eq!(
            index.columns,
            [
                IndexedColumn::Column(0),
                IndexedColumn::Column(1),
                IndexedColumn::Column(1)
            ]
        );
        assert_eq!(
            index.sort_orders,
            [SortFlags::default(), SortFlags::default(), SortFlags::DESC]
        );
        assert_eq!(index.not_indexed_columns, !3);
        assert!(index.covering);
    }

    #[test]
    fn create_index_keeps_the_loaded_primary_key_after_lowering_the_column_limit() {
        use core::sqliteint::KeyInfo;

        use crate::delete::tests::ALTER_SCHEMA;
        use crate::{prepare_first, CompileOptions, CompileStatement};

        let mut host = Host::new();
        host.child.flags.insert(TableFlags::WITHOUT_ROWID);
        host.child.row_estimate = log_est(1000);
        host.child.columns = (0..10)
            .map(|i| column(format!("k{i}").as_bytes()))
            .chain(std::iter::once(column(b"payload")))
            .collect();
        host.child.non_virtual_columns = 11;
        host.child.indexes.push(INDEX);
        let mut primary = allocate_index_object(11).unwrap();
        primary.kind = IndexKind::PrimaryKey;
        primary.table = CHILD;
        primary.root = host.child.root;
        primary.columns = (0..11).map(IndexedColumn::Column).collect();
        host.index = Some(primary);

        let mut schema = Host::new().parent;
        schema.name = LEGACY_SCHEMA_TABLE.into();
        schema.root = SchemaRoot::Page(1);
        schema.columns = [b"type".as_slice(), b"name", b"tbl_name", b"rootpage", b"sql"]
            .into_iter()
            .map(column)
            .collect();
        schema.non_virtual_columns = 5;
        host.schema
            .tables
            .insert(schema.name.clone(), Some(ALTER_SCHEMA))
            .unwrap();
        host.schema_table = Some(schema);
        host.limits[COLUMN_LIMIT] = 5;

        let output = prepare_first(
            b"CREATE INDEX i ON child(payload);",
            &mut host,
            CompileOptions::default(),
        );
        let CompileStatement::Program(code) = output.result.unwrap() else {
            panic!("expected CREATE INDEX bytecode");
        };
        assert!(code.program.instructions().iter().any(|op| {
            op.opcode == Opcode::SorterOpen
                && op.p3 == Int(1)
                && matches!(&op.p4, P4::KeyInfo(key)
                    if matches!(key.as_ref(), KeyInfo::Index { fields, .. }
                        if fields.len() == 11))
        }));
    }

    #[test]
    fn create_index_reports_an_unavailable_first_collation_before_a_later_missing_column() {
        use crate::{prepare_first, CompileOptions};

        let mut host = Host::new();
        host.child.columns.push(column(b"a"));
        host.child.non_virtual_columns = 1;
        let error = prepare_first(
            b"CREATE INDEX i ON child(a COLLATE unavailable, missing_column);",
            &mut host,
            CompileOptions::default(),
        )
        .result
        .err()
        .unwrap();
        assert_eq!(error.error.code, ResultCode::ERROR_MISSING_COLLSEQ);
        assert_eq!(
            error.error.message_bytes(),
            b"no such collation sequence: unavailable"
        );
        assert_eq!(
            host.collation_requests,
            [Box::<[u8]>::from(b"unavailable".as_slice())]
        );
    }

    #[test]
    fn rejects_the_first_explicit_null_order_and_normalizes_stored_sql() {
        let mut terms = named_columns(&[b"a", b"b"]);
        terms.0[0].sort_flags = SortFlags::DESC.union(SortFlags::BIG_NULL);
        terms.0[0].explicit_nulls_order = true;
        terms.0[1].explicit_nulls_order = true;
        assert_eq!(
            has_explicit_nulls(&terms).unwrap_err().message_bytes(),
            b"unsupported use of NULLS FIRST"
        );
        terms.0[0].sort_flags = SortFlags::DESC;
        assert_eq!(
            has_explicit_nulls(&terms).unwrap_err().message_bytes(),
            b"unsupported use of NULLS LAST"
        );

        let sql = b"CREATE UNIQUE INDEX IF NOT EXISTS main.[i'x] ON t(a DESC); SELECT 1";
        compile(&mut Host::new(), |context, _| {
            context.tail().sql_tail = sql;
            context.tail().last_token = Some(Token {
                bytes: b";",
                offset: sql.iter().position(|&byte| byte == b';').unwrap(),
            });
            let name = b"[i'x]";
            let statement = stored_index_sql(
                context,
                Token {
                    bytes: name,
                    offset: sql
                        .windows(name.len())
                        .position(|span| span == name)
                        .unwrap(),
                },
                true,
            )?;
            assert_eq!(
                statement.as_ref(),
                b"CREATE UNIQUE INDEX [i'x] ON t(a DESC)"
            );
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn reindex_sorts_before_clearing_and_checks_unique_keys_on_the_loop_back() {
        let mut host = Host::new();
        host.child.columns.push(column(b"a"));
        host.child.non_virtual_columns = 1;
        let mut index = allocate_index_object(2).unwrap();
        index.table = CHILD;
        index.name = b"idx".as_slice().into();
        index.root = SchemaRoot::Page(6);
        index.columns[1] = IndexedColumn::Rowid;
        index.on_error = ConflictAction::Abort;
        index.predicate = Some(expr_int32(0).unwrap());
        index.ascending_key_bug = true;
        host.index = Some(index);
        let program = compile(&mut host, |context, services| {
            context.begin_write_operation(DbId::MAIN, false)?;
            refill_index(context, &mut services.0, DbId::MAIN, INDEX)
                .map_err(RefillError::into_error)
        })
        .unwrap();
        let code = program.instructions();
        let pos = |op| code.iter().position(|insn| insn.opcode == op).unwrap();
        assert!(pos(Opcode::SorterInsert) < pos(Opcode::Clear));
        assert!(pos(Opcode::Clear) < pos(Opcode::OpenWrite));
        assert!(pos(Opcode::OpenWrite) < pos(Opcode::SorterSort));
        let compare = pos(Opcode::SorterCompare);
        assert_eq!(
            code[pos(Opcode::SorterNext)].p2.as_address().unwrap().0 as usize,
            compare
        );
        let pass = code[compare].p2.as_address().unwrap().0 as usize;
        assert_eq!(code[pass].opcode, Opcode::Goto);
        assert_eq!(
            code[pass].p2.as_address().unwrap().0 as usize,
            pos(Opcode::SorterData)
        );
        assert_eq!(
            code[compare + 1].p1,
            Int(ResultCode::CONSTRAINT.0 | (8 << 8))
        );
        assert!(!code.iter().any(|insn| insn.opcode == Opcode::SeekEnd));
    }

    #[derive(Default)]
    struct NestedStatements(Vec<Vec<u8>>);

    impl CompileActions for NestedStatements {
        type Value<'sql> = ();

        fn reduce<'sql>(
            &mut self,
            context: &mut Context<'_, 'sql, '_>,
            reduction: Reduction<'sql>,
            _: &mut [StackEntry<'sql, Self::Value<'sql>>],
        ) -> Result<Minor<'sql, Self::Value<'sql>>, ParseError> {
            if reduction.rule == Rule::FINISH_STATEMENT {
                assert!(context.is_nested());
                self.0.push(context.tail().sql_tail.to_vec());
            }
            Ok(Minor::Empty)
        }
    }

    #[test]
    fn drop_table_cleans_sequence_and_relocates_roots_in_descending_order() {
        let mut host = Host::new();
        host.child.flags.insert(TableFlags::AUTOINCREMENT);
        host.child.indexes.push(INDEX);
        let mut index = allocate_index_object(2).unwrap();
        index.table = CHILD;
        index.root = SchemaRoot::Page(7);
        host.index = Some(index);
        let mut nested = NestedStatements::default();
        let program = compile(&mut host, |context, _| {
            code_drop_table(
                context,
                &mut nested,
                TriggerTable {
                    db: DbId::MAIN,
                    id: CHILD,
                },
                false,
            )
        })
        .unwrap();
        assert_eq!(nested.0.len(), 4);
        assert_eq!(
            nested.0[0],
            b"DELETE FROM 'main'.sqlite_sequence WHERE name='child'"
        );
        assert_eq!(
            nested.0[1],
            b"DELETE FROM 'main'.sqlite_master WHERE tbl_name='child' and type!='trigger'"
        );
        assert!(nested.0[2].starts_with(b"UPDATE 'main'.sqlite_master SET rootpage=7 WHERE #"));
        assert!(nested.0[3].starts_with(b"UPDATE 'main'.sqlite_master SET rootpage=4 WHERE #"));
        let code = program.instructions();
        let drops: Vec<_> = code
            .iter()
            .filter(|insn| insn.opcode == Opcode::Destroy)
            .map(|insn| insn.p1)
            .collect();
        assert_eq!(drops, [Int(7), Int(4)]);
        assert!(code
            .windows(2)
            .any(|ops| ops[0].opcode == Opcode::DropTable && ops[1].opcode == Opcode::SetCookie));
    }
}
