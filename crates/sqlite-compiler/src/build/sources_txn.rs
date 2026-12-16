//! FROM and WITH construction, transaction lowering, and index maintenance.

use std::{mem, num::NonZeroU32, sync::Arc};

use core::malloc::DbMemory;
use core::printf::{
    sqlite3_str_accum_finish, sqlite3_str_accum_init, sqlite3_str_append, sqlite3_str_appendall,
    sqlite3_str_appendf, sqlite3_vmprintf_for_connection, FormattedString, PrintfArg,
    PrintfContext,
};
use core::sqliteint::{
    AuthorizerDecision, CollationLookup, CollationLookupMode, Column, ConflictAction, Cte, DbError,
    DbId, DbMask, DbResult, ExprList, FromTermSpec, Index, IndexId, IndexedColumn, JoinType,
    KeyCollation, KeyField, KeyInfo, Materialization, OnOrUsing, Parse, RenameTarget, ResultCode,
    SavepointOp, SchemaLoadState, Select, SelectFlags, SortFlags, SourceArguments, SourceBinding,
    SourceListId, SrcItem, SrcList, Subquery, TableId, Token, TransactionEnd, TransactionMode, With,
    LEGACY_SCHEMA_TABLE, LEGACY_TEMP_SCHEMA_TABLE, OMIT_TEMPDB, PREFERRED_SCHEMA_TABLE,
    PREFERRED_TEMP_SCHEMA_TABLE, SQLITE_MAX_DB,
};
use core::util::{dequote, str_i_cmp};
use syntax::parse::part_01::ParseError;
use vm::{Instruction, Opcode, Operand, P4};

use crate::auth::auth_check;
use crate::spine::CompileContext;

use super::indexes::RefillError;

pub(super) const MAX_FROM_TERMS: usize = 200;
const SQLITE_TRANSACTION: i32 = 22;
const SQLITE_SAVEPOINT: i32 = 32;
const LENGTH_LIMIT: usize = 0;
const CONSTRAINT_PRIMARYKEY: ResultCode = ResultCode(ResultCode::CONSTRAINT.0 | (6 << 8));
const CONSTRAINT_UNIQUE: ResultCode = ResultCode(ResultCode::CONSTRAINT.0 | (8 << 8));
const CONSTRAINT_ROWID: ResultCode = ResultCode(ResultCode::CONSTRAINT.0 | (10 << 8));
const P5_CONSTRAINT_UNIQUE: u16 = 2;

fn internal(message: &'static str) -> DbError {
    DbError::new(ResultCode::INTERNAL, message)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn name_from_token(token: Token<'_>) -> DbResult<Box<[u8]>> {
    let mut name = copy_bytes(token.bytes)?;
    dequote(&mut name)?;
    Ok(name.into_boxed_slice())
}

fn named_error(code: ResultCode, prefix: &[u8], name: &[u8]) -> DbError {
    let mut message = Vec::new();
    if let Err(error) = message.try_reserve_exact(prefix.len().saturating_add(name.len())) {
        return error.into();
    }
    message.extend_from_slice(prefix);
    message.extend_from_slice(name);
    DbError::from_bytes(code, message)
}

fn record_error(parse: &mut Parse<'_>, error: DbError) -> DbError {
    parse.errors = parse.errors.saturating_add(1);
    parse.tail.with = None;
    parse.error = Some(error.clone());
    error
}

fn check_parse(parse: &mut Parse<'_>) -> DbResult<()> {
    if let Some(error) = &parse.error {
        Err(error.clone())
    } else if parse.errors != 0 {
        Err(DbError::new(ResultCode::ERROR, "SQL compilation failed"))
    } else {
        Ok(())
    }
}

pub(crate) fn src_list_assign_cursors(
    context: &mut CompileContext<'_, '_, '_>,
    list: &mut SrcList,
) -> DbResult<()> {
    for item in &mut list.0 {
        if item.cursor.is_some() {
            continue;
        }
        item.cursor = Some(context.alloc_cursors(NonZeroU32::MIN)?);
        if let SourceBinding::Subquery(subquery) = &mut item.binding {
            src_list_assign_cursors(context, &mut subquery.select.source)?;
        }
    }
    Ok(())
}

pub(crate) fn subquery_detach(item: &mut SrcItem) -> Option<Box<Select>> {
    match mem::take(&mut item.binding) {
        SourceBinding::Subquery(subquery) => Some(subquery.select),
        binding => {
            item.binding = binding;
            None
        }
    }
}

pub(crate) fn src_item_attach_subquery(item: &mut SrcItem, select: Box<Select>) -> DbResult<()> {
    if matches!(item.binding, SourceBinding::Subquery(_)) {
        return Err(internal("FROM item already has a subquery"));
    }
    if select.flags.contains(SelectFlags::MULTI_VALUE) && select.prior.is_some() {
        let rows = std::iter::successors(Some(select.as_ref()), |term| term.prior.as_deref())
            .count();
        let rows = u32::try_from(rows)
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many VALUES rows"))?;
        item.arguments = SourceArguments::ValuesRowCount(rows);
    }
    item.binding = SourceBinding::Subquery(Subquery {
        select,
        materialize_entry: None,
        return_register: None,
        result_register: None,
    });
    Ok(())
}

pub(crate) fn reserve_sources(list: &mut SrcList, additional: usize) -> DbResult<()> {
    let old = list.0.len();
    let needed = old.saturating_add(additional);
    if needed > list.0.capacity() {
        if needed >= MAX_FROM_TERMS {
            return Err(DbError::new(
                ResultCode::ERROR,
                format!("too many FROM clause terms, max: {MAX_FROM_TERMS}"),
            ));
        }
        let capacity = (old + needed).min(MAX_FROM_TERMS);
        list.0.try_reserve_exact(capacity - old)?;
    }
    Ok(())
}

pub(crate) fn src_list_append_from_term<'sql>(
    parse: &mut Parse<'sql>,
    list: Option<SrcList>,
    term: FromTermSpec<'sql>,
    identity: Option<SourceListId>,
) -> DbResult<SrcList> {
    if list.is_none() && !matches!(term.constraint, OnOrUsing::None) {
        let error = match term.constraint {
            OnOrUsing::On(_) => "a JOIN clause is required before ON",
            OnOrUsing::Using(_) => "a JOIN clause is required before USING",
            OnOrUsing::None => unreachable!(),
        };
        return Err(record_error(parse, DbError::new(ResultCode::ERROR, error)));
    }
    let FromTermSpec {
        name,
        database,
        alias,
        select,
        constraint,
    } = term;
    if database.is_some() && (name.is_none() || select.is_some()) {
        return Err(record_error(parse, internal("invalid qualified FROM term")));
    }
    let item_no = list.as_ref().map_or(0, |list| list.0.len());
    let (first, second) = if database.is_some() {
        (database, name)
    } else {
        (name, None)
    };
    let mut list = super::indexes::src_list_append(parse, list, first, second)?;
    let result = (|| {
        let item = &mut list.0[item_no];
        item.alias = alias
            .filter(|token| !token.bytes.is_empty())
            .map(name_from_token)
            .transpose()?;
        item.on_or_using = constraint;
        if let Some(select) = select {
            src_item_attach_subquery(item, Box::new(select))?;
        }
        if let Some(token) = name.filter(|_| parse.tail.mode.in_rename_object()) {
            let list_id =
                identity.ok_or_else(|| internal("rename source list has no stable identity"))?;
            let item_no = u16::try_from(item_no)
                .map_err(|_| internal("rename source list index out of range"))?;
            parse.tail.rename_tokens.map(
                RenameTarget::SourceName {
                    list: list_id,
                    item: item_no,
                },
                token,
            )?;
        }
        Ok(list)
    })();
    result.map_err(|error| record_error(parse, error))
}

pub(crate) fn src_list_append_list(
    parse: &mut Parse<'_>,
    list: &mut SrcList,
    mut tail: SrcList,
) -> DbResult<()> {
    let Some(first) = tail.0.first() else {
        return Ok(());
    };
    let tag = first.join.intersects(JoinType::LEFT_OF_RIGHT_JOIN);
    reserve_sources(list, tail.0.len()).map_err(|error| record_error(parse, error))?;
    list.0.append(&mut tail.0);
    if tag {
        list.0[0].join.insert(JoinType::LEFT_OF_RIGHT_JOIN);
    }
    Ok(())
}

fn argument_target(list: &mut SrcList) -> DbResult<&mut SrcItem> {
    let item = list
        .0
        .last_mut()
        .ok_or_else(|| internal("missing FROM term for arguments"))?;
    if item.not_indexed
        || matches!(
            item.arguments,
            SourceArguments::IndexedBy { .. } | SourceArguments::TableFunction(_)
        )
    {
        return Err(internal(
            "FROM term already has an index clause or function arguments",
        ));
    }
    Ok(item)
}

/// `None` for the name represents NOT INDEXED; an absent clause needs no call.
pub(crate) fn src_list_indexed_by(
    list: Option<&mut SrcList>,
    name: Option<Token<'_>>,
) -> DbResult<()> {
    let Some(list) = list else {
        return Ok(());
    };
    if name.is_some_and(|token| token.bytes.is_empty()) {
        return Ok(());
    }
    let item = argument_target(list)?;
    if let Some(token) = name {
        if item.cte_use.is_some() {
            return Err(internal("resolved CTE cannot be indexed"));
        }
        item.arguments = SourceArguments::IndexedBy {
            name: name_from_token(token)?,
            index: None,
        };
    } else {
        item.not_indexed = true;
    }
    Ok(())
}

pub(crate) fn src_list_func_args(list: Option<&mut SrcList>, arguments: ExprList) -> DbResult<()> {
    if let Some(list) = list {
        argument_target(list)?.arguments = SourceArguments::TableFunction(arguments);
    }
    Ok(())
}

pub(crate) fn src_list_shift_join_type(list: &mut SrcList) {
    if list.0.len() <= 1 {
        return;
    }
    for index in (1..list.0.len()).rev() {
        list.0[index].join = list.0[index - 1].join;
    }
    list.0[0].join = JoinType::default();
    if let Some(right) = list
        .0
        .iter()
        .rposition(|item| item.join.intersects(JoinType::RIGHT))
    {
        for item in &mut list.0[..right] {
            item.join.insert(JoinType::LEFT_OF_RIGHT_JOIN);
        }
    }
}

fn db_ids(count: usize) -> DbResult<impl DoubleEndedIterator<Item = DbId> + ExactSizeIterator> {
    if count > SQLITE_MAX_DB {
        return Err(internal("too many database slots"));
    }
    Ok((0..count as u8).map(|slot| DbId::new(slot).expect("validated database slot")))
}

fn authorize(
    context: &mut CompileContext<'_, '_, '_>,
    action: i32,
    operation: &[u8],
    name: Option<&[u8]>,
) -> DbResult<bool> {
    match auth_check(context, action, Some(operation), name, None)? {
        AuthorizerDecision::Allow => Ok(true),
        AuthorizerDecision::Ignore => Ok(false),
        AuthorizerDecision::Deny => {
            context.with_parse(check_parse)?;
            Err(DbError::new(ResultCode::AUTH, "not authorized"))
        }
    }
}

pub(crate) fn begin_transaction(
    context: &mut CompileContext<'_, '_, '_>,
    mode: TransactionMode,
) -> DbResult<()> {
    if !authorize(context, SQLITE_TRANSACTION, b"BEGIN", None)? {
        return Ok(());
    }
    context.with_vdbe(|_| Ok(()))?;
    if mode != TransactionMode::Deferred {
        for db in db_ids(context.connection().databases.len())? {
            let open = context.connection().databases[db.index()].btree.is_some();
            let shared = context.catalog_schema(db)?.shared_cache && open;
            context.edit_vdbe(|vdbe, host| {
                let kind = if open && host.database_is_read_only(db)? {
                    0
                } else if mode == TransactionMode::Exclusive {
                    2
                } else {
                    1
                };
                let mut transaction = Instruction::new(Opcode::Transaction, 0, kind, 0);
                transaction.p1 = Operand::Database(db);
                vdbe.code().emit(transaction)?;
                vdbe.code().uses_btree(db, shared);
                Ok(())
            })?;
        }
    }
    context.with_vdbe(|vdbe| vdbe.code().emit_op0(Opcode::AutoCommit).map(|_| ()))
}

pub(crate) fn end_transaction(
    context: &mut CompileContext<'_, '_, '_>,
    end: TransactionEnd,
) -> DbResult<()> {
    let rollback = end == TransactionEnd::Rollback;
    let operation = if rollback {
        b"ROLLBACK".as_slice()
    } else {
        b"COMMIT"
    };
    if authorize(context, SQLITE_TRANSACTION, operation, None)? {
        context.with_vdbe(|vdbe| {
            vdbe.code()
                .emit_op2(Opcode::AutoCommit, 1, i32::from(rollback))
                .map(|_| ())
        })?;
    }
    Ok(())
}

pub(crate) fn savepoint(
    context: &mut CompileContext<'_, '_, '_>,
    op: SavepointOp,
    name: Token<'_>,
) -> DbResult<()> {
    let name = name_from_token(name)?;
    context.with_vdbe(|_| Ok(()))?;
    let operation: &[u8] = match op {
        SavepointOp::Begin => b"BEGIN",
        SavepointOp::Release => b"RELEASE",
        SavepointOp::Rollback => b"ROLLBACK",
    };
    if authorize(context, SQLITE_SAVEPOINT, operation, Some(&name))? {
        context.with_vdbe(|vdbe| {
            vdbe.code()
                .emit_op4(
                    Opcode::Savepoint,
                    op as i32,
                    0,
                    0,
                    P4::Bytes(Arc::from(name)),
                )
                .map(|_| ())
        })?;
    }
    Ok(())
}

pub(crate) fn open_temp_database(context: &mut CompileContext<'_, '_, '_>) -> DbResult<()> {
    let temp = context
        .connection()
        .databases
        .get(DbId::TEMP.index())
        .ok_or_else(|| internal("missing TEMP database slot"))?;
    if temp.btree.is_none() && context.explain_mode() == 0 {
        // The host owns the B-tree open, TEMP flags, and pending page size.
        context.open_temp_database()?;
    }
    Ok(())
}

fn code_verify_schema_at_toplevel(
    context: &mut CompileContext<'_, '_, '_>,
    db: DbId,
) -> DbResult<()> {
    context.catalog_schema(db)?;
    let newly_used = context.with_parse(|parse| {
        let first = !parse.cookie_mask.test(db);
        parse.cookie_mask.set(db);
        Ok(first)
    })?;
    if newly_used && db == DbId::TEMP && !OMIT_TEMPDB {
        open_temp_database(context)?;
        context.catalog_schema(db)?;
    }
    Ok(())
}

pub(crate) fn code_verify_schema(
    context: &mut CompileContext<'_, '_, '_>,
    db: DbId,
) -> DbResult<()> {
    code_verify_schema_at_toplevel(context, db)
}

pub(crate) fn code_verify_named_schema(
    context: &mut CompileContext<'_, '_, '_>,
    name: Option<&[u8]>,
) -> DbResult<()> {
    let mut matches = DbMask::default();
    let count = context.connection().databases.len();
    for (id, db) in db_ids(count)?.zip(context.connection().databases) {
        if db.btree.is_some() && name.is_none_or(|name| str_i_cmp(name, &db.schema_name) == 0) {
            matches.set(id);
        }
    }
    for db in db_ids(count)?.filter(|&id| matches.test(id)) {
        code_verify_schema(context, db)?;
    }
    Ok(())
}

pub(crate) fn begin_write_operation(
    context: &mut CompileContext<'_, '_, '_>,
    multi: bool,
    db: DbId,
) -> DbResult<()> {
    let verify = code_verify_schema_at_toplevel(context, db);
    context.with_parse(|parse| {
        parse.write_mask.set(db);
        parse.multi_write |= multi;
        Ok(())
    })?;
    verify
}

pub(crate) fn multi_write(context: &mut CompileContext<'_, '_, '_>) -> DbResult<()> {
    context.with_parse(|parse| {
        parse.multi_write = true;
        Ok(())
    })
}

pub(crate) fn may_abort(context: &mut CompileContext<'_, '_, '_>) -> DbResult<()> {
    context.with_parse(|parse| {
        parse.may_abort = true;
        Ok(())
    })
}

pub(crate) fn halt_constraint(
    context: &mut CompileContext<'_, '_, '_>,
    code: ResultCode,
    on_error: ConflictAction,
    message: Option<&[u8]>,
    kind: u16,
) -> DbResult<()> {
    if code.primary() != ResultCode::CONSTRAINT && !context.is_nested() {
        return Err(internal(
            "constraint Halt requires a constraint result code",
        ));
    }
    if on_error == ConflictAction::Abort {
        may_abort(context)?;
    }
    context.with_vdbe(|vdbe| {
        let mut halt = Instruction::new(Opcode::Halt, code.0, on_error as i32, 0);
        if let Some(message) = message {
            halt.p4 = P4::Bytes(Arc::from(copy_bytes(message)?));
        }
        halt.p5 = kind;
        vdbe.code().emit(halt).map(|_| ())
    })
}

fn length_limit(context: &CompileContext<'_, '_, '_>) -> DbResult<u32> {
    u32::try_from(context.connection().limits[LENGTH_LIMIT])
        .map_err(|_| internal("negative length limit"))
}

fn constraint_detail(
    result: DbResult<Option<FormattedString>>,
) -> DbResult<Option<FormattedString>> {
    match result {
        // StrAccum discards an over-limit detail. The extended Halt code is unchanged.
        Err(error) if error.code == ResultCode::TOOBIG => Ok(None),
        result => result,
    }
}

pub(crate) fn unique_constraint(
    context: &mut CompileContext<'_, '_, '_>,
    on_error: ConflictAction,
    index: &Index,
    table_name: &[u8],
    columns: &[Column],
) -> DbResult<()> {
    let detail = constraint_detail((|| {
        let mut acc = sqlite3_str_accum_init(None, length_limit(context)?, 0);
        if !index.expressions.0.is_empty() {
            sqlite3_str_appendf(
                &mut acc,
                b"index '%q'",
                &[PrintfArg::Text(Some(&index.name))],
                &mut PrintfContext::default(),
            )?;
        } else {
            let keys = index
                .columns
                .get(..usize::from(index.key_columns))
                .ok_or_else(|| internal("unique index key columns out of range"))?;
            for (position, column) in keys.iter().enumerate() {
                let IndexedColumn::Column(column) = column else {
                    return Err(internal("expected a named unique index column"));
                };
                let column = columns
                    .get(usize::from(*column))
                    .ok_or_else(|| internal("unique index table column out of range"))?;
                if position != 0 {
                    sqlite3_str_append(&mut acc, b", ")?;
                }
                sqlite3_str_appendall(&mut acc, Some(table_name))?;
                sqlite3_str_append(&mut acc, b".")?;
                sqlite3_str_appendall(&mut acc, Some(&column.name))?;
            }
        }
        sqlite3_str_accum_finish(acc)
    })())?;
    let code = if index.is_primary_key() {
        CONSTRAINT_PRIMARYKEY
    } else {
        CONSTRAINT_UNIQUE
    };
    halt_constraint(
        context,
        code,
        on_error,
        detail.as_ref().map(AsRef::as_ref),
        P5_CONSTRAINT_UNIQUE,
    )
}

pub(crate) fn rowid_constraint(
    context: &mut CompileContext<'_, '_, '_>,
    on_error: ConflictAction,
    table_name: &[u8],
    columns: &[Column],
    integer_primary_key_column: Option<u16>,
) -> DbResult<()> {
    let (code, column) = match integer_primary_key_column {
        Some(column) => (
            CONSTRAINT_PRIMARYKEY,
            columns
                .get(usize::from(column))
                .ok_or_else(|| internal("integer primary key column out of range"))?
                .name
                .as_ref(),
        ),
        None => (CONSTRAINT_ROWID, b"rowid".as_slice()),
    };
    let detail = {
        let memory = context
            .connection_memory()
            .cloned()
            .unwrap_or_else(|| DbMemory::default().memory());
        constraint_detail(
            sqlite3_vmprintf_for_connection(
                &memory,
                length_limit(context)?,
                b"%s.%s",
                &[
                    PrintfArg::Text(Some(table_name)),
                    PrintfArg::Text(Some(column)),
                ],
                &mut PrintfContext::default(),
            )
            .map(Some),
        )?
    };
    halt_constraint(
        context,
        code,
        on_error,
        detail.as_ref().map(AsRef::as_ref),
        P5_CONSTRAINT_UNIQUE,
    )
}

fn collation_match(name: &[u8], index: &Index) -> bool {
    index.collations.iter().any(|collation| {
        let indexed_name = match collation {
            KeyCollation::IntrinsicBinary => b"BINARY".as_slice(),
            KeyCollation::Named(name) => name,
        };
        str_i_cmp(indexed_name, name) == 0
    })
}

fn reindex_named_objects(
    context: &mut CompileContext<'_, '_, '_>,
    name: &[u8],
    qualified: Option<DbId>,
) -> DbResult<(Option<TableId>, Option<IndexId>)> {
    let databases = context.connection().databases;
    let count = databases.len();
    let mut table_db = None;
    let mut index_dbs = DbMask::default();
    if let Some(db) = qualified {
        let qualifier = &databases[db.index()].schema_name;
        for (id, database) in db_ids(count)?.zip(databases) {
            if str_i_cmp(&database.schema_name, qualifier) == 0 {
                table_db.get_or_insert(id);
                index_dbs.set(id);
            } else if id == DbId::MAIN && str_i_cmp(qualifier, b"main") == 0 {
                index_dbs.set(id);
            }
        }
    }
    let mut table = None;
    let mut index = None;
    for db in db_ids(count)?.map(|db| match db {
        DbId::MAIN if count > 1 => DbId::TEMP,
        DbId::TEMP => DbId::MAIN,
        db => db,
    }) {
        let search_table = table.is_none() && table_db.is_none_or(|id| id == db);
        let search_index = index.is_none() && (qualified.is_none() || index_dbs.test(db));
        if !search_table && !search_index {
            continue;
        }
        let schema = context.catalog_schema(db)?.schema;
        if search_table {
            table = schema.tables.find(name).copied();
            if table.is_none() && qualified.is_some() {
                let preferred = str_i_cmp(name, PREFERRED_SCHEMA_TABLE) == 0;
                let temp_alias = str_i_cmp(name, LEGACY_SCHEMA_TABLE) == 0
                    || str_i_cmp(name, PREFERRED_TEMP_SCHEMA_TABLE) == 0;
                if db == DbId::TEMP && (preferred || temp_alias) {
                    table = schema.tables.find(LEGACY_TEMP_SCHEMA_TABLE).copied();
                } else if preferred {
                    table = schema.tables.find(LEGACY_SCHEMA_TABLE).copied();
                }
            }
        }
        if search_index {
            index = schema.indexes.find(name).copied();
        }
        if table.is_some() && index.is_some() {
            break;
        }
    }
    if table.is_none() && qualified.is_none() {
        let alias = if str_i_cmp(name, PREFERRED_SCHEMA_TABLE) == 0 {
            Some((DbId::MAIN, LEGACY_SCHEMA_TABLE))
        } else if str_i_cmp(name, PREFERRED_TEMP_SCHEMA_TABLE) == 0 {
            Some((DbId::TEMP, LEGACY_TEMP_SCHEMA_TABLE))
        } else {
            None
        };
        if let Some((db, legacy)) = alias.filter(|(db, _)| db.index() < count) {
            table = context
                .catalog_schema(db)?
                .schema
                .tables
                .find(legacy)
                .copied();
        }
    }
    Ok((table, index))
}

/// Rebuild using the CREATE INDEX leaf's code generator. Recorded SQL errors
/// still allow the remaining indexes' authorizer checks.
pub(crate) fn reindex<'sql>(
    context: &mut CompileContext<'_, 'sql, '_>,
    first: Option<Token<'sql>>,
    second: Option<Token<'sql>>,
    mut refill_index: impl FnMut(
        &mut CompileContext<'_, 'sql, '_>,
        DbId,
        IndexId,
    ) -> Result<(), RefillError>,
) -> Result<(), ParseError> {
    context.read_schema()?;
    context.with_parse(check_parse)?;
    let (object, database) = match second {
        Some(object) => (
            Some(object),
            Some(first.ok_or_else(|| internal("qualified REINDEX has no database name"))?),
        ),
        None => (first, None),
    };
    let qualified = if let Some(database) = database {
        if context.connection().schema_load.busy != SchemaLoadState::Idle {
            let error = context.with_parse(|parse| {
                Ok(record_error(
                    parse,
                    DbError::new(ResultCode::ERROR, "corrupt database"),
                ))
            })?;
            return Err(error.into());
        }
        let name = name_from_token(database)?;
        let view = context.connection();
        let db = db_ids(view.databases.len())?
            .zip(view.databases)
            .rev()
            .find(|(id, db)| {
                str_i_cmp(&db.schema_name, &name) == 0
                    || (*id == DbId::MAIN && str_i_cmp(&name, b"main") == 0)
            })
            .map(|(id, _)| id);
        Some(match db {
            Some(db) => db,
            None => {
                let error = named_error(ResultCode::ERROR, b"unknown database ", database.bytes);
                let error = context.with_parse(|parse| Ok(record_error(parse, error)))?;
                let span = (error.code != ResultCode::NOMEM)
                    .then(|| database.offset.checked_add(database.bytes.len()))
                    .flatten()
                    .map(|end| database.offset..end);
                return Err(ParseError { error, span });
            }
        })
    } else {
        None
    };
    let name = object.map(name_from_token).transpose()?;
    let all = name.is_none();
    let expressions = qualified.is_none()
        && name
            .as_deref()
            .is_some_and(|name| str_i_cmp(name, b"expressions") == 0);
    let collation = if let Some(name) = name.as_deref().filter(|_| qualified.is_none()) {
        let encoding = context.connection().encoding;
        context.with_collations(|_, host| {
            let found = host.find_coll_seq(encoding, Some(name), CollationLookupMode::Existing)?;
            Ok((!matches!(found, CollationLookup::Absent)).then_some(name))
        })?
    } else {
        None
    };
    let (target_table, target_index) = match name.as_deref() {
        Some(name) if collation.is_none() => reindex_named_objects(context, name, qualified)?,
        _ => (None, None),
    };
    if !(all
        || expressions
        || collation.is_some()
        || target_table.is_some()
        || target_index.is_some())
    {
        let error = context.with_parse(|parse| {
            Ok(record_error(
                parse,
                DbError::new(
                    ResultCode::ERROR,
                    "unable to identify the object to be reindexed",
                ),
            ))
        })?;
        return Err(error.into());
    }

    // Keep only stable IDs across refill callbacks. Follow schema hash order,
    // then the table's index-list order, so an overlapping match is emitted once.
    let mut indexes = Vec::new();
    for db in db_ids(context.connection().databases.len())? {
        if qualified.is_some_and(|selected| selected != db) {
            continue;
        }
        context.catalog_schema(db)?;
        context.edit_parse(|_, host| {
            let catalog = host.schema(db)?;
            for entry in catalog.schema.tables.iter() {
                let table = host.table(entry.data)?;
                if table.schema != catalog.id {
                    return Err(DbError::new(
                        ResultCode::SCHEMA,
                        "database schema has changed",
                    ));
                }
                if table.is_virtual() {
                    continue;
                }
                for &id in &table.indexes {
                    let index = host.index(id)?;
                    if index.schema != catalog.id {
                        return Err(DbError::new(
                            ResultCode::SCHEMA,
                            "database schema has changed",
                        ));
                    }
                    if all
                        || Some(entry.data) == target_table
                        || Some(id) == target_index
                        || (expressions && index.has_expression)
                        || collation.is_some_and(|name| collation_match(name, index))
                    {
                        indexes.try_reserve(1)?;
                        indexes.push((db, id));
                    }
                }
            }
            Ok(())
        })?;
    }
    for (db, index) in indexes {
        begin_write_operation(context, false, db)?;
        if let Err(RefillError::Fatal(error)) = refill_index(context, db, index) {
            return Err(error.into());
        }
        context.validate_planning_catalog()?;
    }
    context.with_parse(check_parse)?;
    Ok(())
}

pub(crate) enum IndexKey<'a> {
    Installed(DbId, IndexId),
    Draft(&'a Index),
}

pub(crate) fn key_info_of_index(
    context: &mut CompileContext<'_, '_, '_>,
    index: IndexKey<'_>,
) -> DbResult<Arc<KeyInfo>> {
    context.with_parse(check_parse)?;
    let index = match index {
        IndexKey::Installed(db, index) => return context.catalog_index_key_info(db, index),
        IndexKey::Draft(index) => index,
    };
    let count = index.columns.len();
    if index.collations.len() != count
        || index.sort_orders.len() != count
        || usize::from(index.key_columns) > count
        || index
            .sort_orders
            .iter()
            .any(|sort| sort.intersects(SortFlags::BIG_NULL))
    {
        return Err(internal("invalid index key descriptor"));
    }
    let view = context.connection();
    let (encoding, schema_load) = (view.encoding, view.schema_load.busy);
    let key_fields = if index.unique_not_null {
        index.key_columns
    } else {
        u16::try_from(count).map_err(|_| internal("too many index key fields"))?
    };
    let mut fields = Vec::new();
    fields.try_reserve_exact(count)?;
    let mut missing = None;
    for (collation, &sort) in index.collations.iter().zip(&index.sort_orders) {
        let collation = match collation {
            KeyCollation::IntrinsicBinary => KeyCollation::IntrinsicBinary,
            KeyCollation::Named(name) => {
                let lookup = context.with_collations(|parse, host| {
                    host.locate_coll_seq(parse, name, schema_load)
                        .map(|lookup| match lookup {
                            CollationLookup::Callable(_) => true,
                            CollationLookup::Unresolved { .. } => {
                                schema_load != SchemaLoadState::Idle
                            }
                            CollationLookup::Absent => false,
                        })
                });
                context.validate_planning_catalog()?;
                match lookup {
                    Ok(true) => {}
                    Ok(false) => {
                        let error = named_error(
                            ResultCode::ERROR_MISSING_COLLSEQ,
                            b"no such collation sequence: ",
                            name,
                        );
                        if error.code != ResultCode::ERROR_MISSING_COLLSEQ {
                            return Err(error);
                        }
                        missing = Some(error);
                    }
                    Err(error) if error.code == ResultCode::ERROR_MISSING_COLLSEQ => {
                        missing = Some(error);
                    }
                    Err(error) => return Err(error),
                }
                KeyCollation::Named(copy_bytes(name)?.into_boxed_slice())
            }
        };
        fields.push(KeyField { collation, sort });
    }
    if let Some(error) = missing {
        return Err(error);
    }
    context.with_parse(check_parse)?;
    Ok(Arc::new(KeyInfo::Index {
        encoding,
        key_fields,
        fields,
    }))
}

pub(crate) fn cte_new(
    name: Token<'_>,
    columns: ExprList,
    query: Select,
    materialization: Materialization,
) -> DbResult<Cte> {
    Ok(Cte {
        name: name_from_token(name)?,
        columns,
        query: Box::new(query),
        circular_error: None,
        usage: None,
        materialization,
    })
}

pub(crate) fn with_add(parse: &mut Parse<'_>, with: &mut With, cte: Cte) -> DbResult<()> {
    let mut duplicate = None;
    for previous in &with.ctes {
        if str_i_cmp(&previous.name, &cte.name) == 0 {
            let error = named_error(ResultCode::ERROR, b"duplicate WITH table name: ", &cte.name);
            if error.code == ResultCode::NOMEM {
                return Err(record_error(parse, error));
            }
            duplicate = Some(record_error(parse, error));
        }
    }
    if let Err(error) = with.ctes.try_reserve(1) {
        return Err(record_error(parse, error.into()));
    }
    with.ctes.push(cte);
    duplicate.map_or(Ok(()), Err)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;

    use core::sqliteint::{
        AuthorizerRequest, BtreeId, CollSeq, CollationHost, CollationRegistry, Column,
        ConnectionFlags, ConnectionId, ConnectionView, CursorId, Db, DbFlags, DiagnosticHost,
        Encoding, Expr, ExprOp, ExprOrigin, FunctionResolution, IdList, IndexKind, IndexSample,
        OpenState, ParseMode, ParseTail, ResolvedCollation, Schema, SchemaId, SchemaInitInfo,
        SchemaRoot, SqlHost, StatementId, Table, TableKind, Trigger, TriggerId, VirtualTableId,
        SQLITE_N_LIMIT,
    };
    use core::vdbemem::Mem;
    use vm::Pc;

    use crate::expr::ast_affinity::{expr_list_append, AstCopy};
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;

    macro_rules! unused_callbacks {
        ($(fn $name:ident($($args:tt)*) $(-> $result:ty)?;)*) => {$(
            fn $name($($args)*) $(-> $result)? {
                unreachable!(concat!("unexpected test callback: ", stringify!($name)))
            }
        )*};
    }

    fn token(bytes: &[u8]) -> Token<'_> {
        Token { bytes, offset: 0 }
    }

    fn term() -> FromTermSpec<'static> {
        FromTermSpec {
            name: None,
            database: None,
            alias: None,
            select: None,
            constraint: OnOrUsing::None,
        }
    }

    fn sources(count: usize) -> SrcList {
        SrcList((0..count).map(|_| SrcItem::default()).collect())
    }

    type AuthEvent = (i32, Vec<u8>, Option<Vec<u8>>);

    struct Host {
        databases: Vec<Db>,
        schemas: [Schema; 3],
        tables: Vec<Table>,
        indexes: Vec<Index>,
        init: SchemaInitInfo,
        limits: [i32; SQLITE_N_LIMIT],
        authorizer: AuthorizerDecision,
        auth: Vec<AuthEvent>,
        reads: usize,
        readonly_probes: RefCell<Vec<DbId>>,
        temp_opens: usize,
        temp_error: Option<DbError>,
        collations: CollationRegistry,
        collation_requests: Vec<Vec<u8>>,
    }

    impl Default for Host {
        fn default() -> Self {
            Self {
                databases: [b"main".as_slice(), b"temp", b"aux"]
                    .into_iter()
                    .enumerate()
                    .map(|(slot, name)| Db {
                        schema_name: name.into(),
                        btree: (slot != 1).then_some(BtreeId(slot as u32)),
                        safety_level: 0,
                        explicit_synchronous: false,
                        schema: SchemaId(slot as u32),
                    })
                    .collect(),
                schemas: Default::default(),
                tables: Vec::new(),
                indexes: Vec::new(),
                init: Default::default(),
                limits: [1000; SQLITE_N_LIMIT],
                authorizer: AuthorizerDecision::Allow,
                auth: Vec::new(),
                reads: 0,
                readonly_probes: RefCell::new(Vec::new()),
                temp_opens: 0,
                temp_error: None,
                collations: CollationRegistry::default(),
                collation_requests: Vec::new(),
            }
        }
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                id: ConnectionId(1),
                databases: &self.databases,
                encoding: Encoding::Utf8,
                flags: ConnectionFlags::default(),
                db_flags: DbFlags::default(),
                disabled_optimizations: 0,
                limits: &self.limits,
                schema_load: &self.init,
                in_autocommit: true,
                open_state: OpenState::Open,
            }
        }

        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            Ok(CatalogSchema {
                id: self.databases[db.index()].schema,
                schema: &self.schemas[db.index()],
                shared_cache: true,
            })
        }

        fn database_is_read_only(&self, db: DbId) -> DbResult<bool> {
            assert!(self.databases[db.index()].btree.is_some());
            self.readonly_probes.borrow_mut().push(db);
            Ok(db.index() == 2)
        }

        fn table(&self, id: TableId) -> DbResult<&Table> {
            Ok(&self.tables[id.0 as usize])
        }

        fn index(&self, id: IndexId) -> DbResult<&Index> {
            Ok(&self.indexes[id.0 as usize])
        }

        fn index_key_info(
            &mut self,
            _: &mut Parse<'_>,
            db: DbId,
            id: IndexId,
        ) -> DbResult<Arc<KeyInfo>> {
            let index = &mut self.indexes[id.0 as usize];
            let installed = self.schemas[db.index()].indexes.find(&index.name) == Some(&id);
            index
                .build_key_info(
                    installed,
                    Encoding::Utf8,
                    &mut self.collations,
                    |_, _, name| {
                        self.collation_requests.push(name.to_vec());
                        Ok(())
                    },
                )
                .map(Arc::new)
        }

        fn collations(&mut self) -> &mut dyn CollationHost {
            self
        }

        fn authorize(&mut self, req: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            assert_eq!(req.database, None);
            self.auth.push((
                req.action,
                req.detail1.unwrap().to_vec(),
                req.detail2.map(<[u8]>::to_vec),
            ));
            Ok(self.authorizer)
        }

        fn read_schema(&mut self, _: &mut Parse<'_>) -> DbResult<()> {
            self.reads += 1;
            Ok(())
        }

        fn open_temp_database(&mut self, parse: &mut Parse<'_>) -> DbResult<()> {
            assert!(parse.cookie_mask.test(DbId::TEMP));
            assert!(self.databases[1].btree.is_none());
            self.temp_opens += 1;
            if let Some(error) = self.temp_error.take() {
                return Err(error);
            }
            self.databases[1].btree = Some(BtreeId(1));
            Ok(())
        }

        unused_callbacks! {
            fn trigger(&self, _: TriggerId) -> DbResult<&Trigger>;
            fn index_samples(&self, _: IndexId) -> DbResult<&[IndexSample]>;
            fn install_schema_object(&mut self, _: DbId, _: SchemaObject) -> DbResult<()>;
            fn retained_binding(&self, _: StatementId, _: NonZeroU32) -> DbResult<Option<&Mem<'_>>>;
            fn find_function(&self, _: &[u8], _: i16, _: Encoding, _: bool) -> FunctionResolution<'_>;
            fn diagnostics(&mut self) -> &mut dyn DiagnosticHost;
            fn connect_vtab(&mut self, _: &mut Parse<'_>, _: TableId) -> DbResult<VirtualTableId>;
            fn best_index(&mut self, _: VirtualTableId, _: VtabPlanRequest<'_>) -> DbResult<VtabPlan>;
            fn set_text_encoding(&mut self, _: Encoding) -> DbResult<()>;
            fn set_connection_flags(&mut self, _: ConnectionFlags, _: ConnectionFlags) -> DbResult<()>;
            fn sql_host(&mut self) -> &mut dyn SqlHost;
        }
    }

    impl CollationHost for Host {
        fn find_coll_seq(
            &mut self,
            encoding: Encoding,
            name: Option<&[u8]>,
            mode: CollationLookupMode,
        ) -> DbResult<CollationLookup<'_>> {
            self.collations.find_coll_seq(encoding, name.unwrap(), mode)
        }

        fn locate_coll_seq(
            &mut self,
            _: &mut Parse<'_>,
            name: &[u8],
            loading: SchemaLoadState,
        ) -> DbResult<CollationLookup<'_>> {
            self.collations
                .locate_coll_seq(Encoding::Utf8, name, loading, |_, _, name| {
                    self.collation_requests.push(name.to_vec());
                    Ok(())
                })
        }

        unused_callbacks! {
            fn expr_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr) -> DbResult<Option<ResolvedCollation<'_>>>;
            fn expr_nn_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn expr_coll_seq_match(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<bool>;
            fn expr_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare_coll_seq(&mut self, _: &mut Parse<'_>, _: &Expr, _: &Expr) -> DbResult<ResolvedCollation<'_>>;
            fn binary_compare(&self, _: &[u8], _: &[u8]) -> std::cmp::Ordering;
            fn is_binary(&self, _: Option<ResolvedCollation<'_>>) -> bool;
            fn expr_add_collate_token(&mut self, _: &mut Parse<'_>, _: Expr, _: Token<'_>, _: bool) -> DbResult<Expr>;
            fn expr_add_collate_string(&mut self, _: &mut Parse<'_>, _: Expr, _: &[u8]) -> DbResult<Expr>;
        }

        fn expr_skip_collate<'a>(&self, _: &'a Expr) -> &'a Expr {
            unreachable!()
        }

        fn expr_skip_collate_and_likely<'a>(&self, _: &'a Expr) -> &'a Expr {
            unreachable!()
        }
    }

    fn scoped<T>(
        host: &mut Host,
        tail: ParseTail<'static>,
        depth: u8,
        f: impl FnOnce(&mut CompileContext<'_, 'static, '_>) -> T,
    ) -> T {
        let mut parse = Parse::default();
        let mut state = CompileState::new(host, &mut parse, 10_000);
        f(&mut CompileContext::new(
            &mut state,
            Default::default(),
            tail,
            depth,
        ))
    }

    fn body(ctx: &mut CompileContext<'_, '_, '_>) -> Vec<Instruction> {
        ctx.with_vdbe(|vdbe| {
            let code = vdbe.code();
            (1..code.next_pc().0)
                .map(|pc| code.instruction_mut(Pc(pc)).map(|op| op.clone()))
                .collect()
        })
        .unwrap()
    }

    fn table(name: &[u8], schema: u32, indexes: Vec<IndexId>) -> Table {
        Table {
            name: name.into(),
            columns: Vec::new(),
            indexes,
            affinities: Vec::new(),
            checks_or_view_column_names: ExprList::default(),
            root: SchemaRoot::Page(3),
            flags: Default::default(),
            integer_primary_key_column: None,
            non_virtual_columns: 0,
            row_estimate: 0,
            row_size_estimate: 0,
            key_conflict: ConflictAction::None,
            kind: TableKind::Ordinary {
                add_column_offset: 0,
                foreign_keys: Vec::new(),
                defaults: ExprList::default(),
            },
            triggers: Vec::new(),
            schema: SchemaId(schema),
            column_hashes: [0; 16],
        }
    }

    fn index(name: &[u8], schema: u32, table: u32) -> Index {
        Index {
            name: name.into(),
            columns: vec![IndexedColumn::Column(0), IndexedColumn::Rowid],
            row_estimates: Vec::new(),
            table: TableId(table),
            affinities: Vec::new(),
            schema: SchemaId(schema),
            sort_orders: vec![SortFlags::DESC, SortFlags::default()],
            collations: vec![KeyCollation::IntrinsicBinary, KeyCollation::IntrinsicBinary],
            predicate: None,
            expressions: ExprList::default(),
            root: SchemaRoot::Page(4),
            row_size_estimate: 0,
            key_columns: 1,
            on_error: ConflictAction::Abort,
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
        }
    }

    #[test]
    fn from_term_preserves_name_token_and_unions() {
        let mut parse = Parse::default();
        let first = src_list_append_from_term(
            &mut parse,
            None,
            FromTermSpec {
                constraint: OnOrUsing::Using(IdList::default()),
                ..term()
            },
            None,
        );
        assert_eq!(
            first.unwrap_err().message_bytes(),
            b"a JOIN clause is required before USING"
        );
        parse = Parse::default();
        parse.tail.mode = ParseMode::Rename;
        let name = Token {
            bytes: b"\"a\"\"b\"",
            offset: 15,
        };
        let id = SourceListId(3);
        let mut list = src_list_append_from_term(
            &mut parse,
            None,
            FromTermSpec {
                name: Some(name),
                database: Some(token(b"[aux]")),
                alias: Some(token(b"`short`")),
                ..term()
            },
            Some(id),
        )
        .unwrap();
        assert_eq!(list.0[0].name.as_deref(), Some(b"a\"b".as_slice()));
        assert_eq!(list.0[0].alias.as_deref(), Some(b"short".as_slice()));
        assert!(matches!(&list.0[0].binding, SourceBinding::Database(db) if db.as_ref() == b"aux"));
        assert_eq!(
            parse
                .tail
                .rename_tokens
                .lookup(RenameTarget::SourceName { list: id, item: 0 }),
            Some(name)
        );
        src_list_indexed_by(Some(&mut list), Some(token(b"[ix]"))).unwrap();
        assert!(matches!(
            &list.0[0].arguments, SourceArguments::IndexedBy { name, index: None }
                if name.as_ref() == b"ix"
        ));
        assert!(src_list_func_args(Some(&mut list), ExprList::default()).is_err());

        let select = Select {
            flags: core::sqliteint::SelectFlags::NESTED_FROM,
            ..Select::default()
        };
        let mut list = src_list_append_from_term(
            &mut parse,
            Some(list),
            FromTermSpec {
                select: Some(select),
                ..term()
            },
            None,
        )
        .unwrap();
        assert!(list.0[1].is_nested_from());
        let original = subquery_detach(&mut list.0[1]).unwrap();
        let mut retain = |_| unreachable!();
        let mut allocate = || unreachable!();
        let mut copy = AstCopy::new(&mut retain, &mut allocate);
        src_item_attach_subquery(
            &mut list.0[1],
            Box::new(copy.select_dup(&original, false).unwrap()),
        )
        .unwrap();
        assert!(list.0[1].is_nested_from());
        let mut duplicate = subquery_detach(&mut list.0[1]).unwrap();
        duplicate.flags = Default::default();
        assert_ne!(original.flags, duplicate.flags);
        src_list_indexed_by(Some(&mut list), None).unwrap();
        assert!(list.0[1].not_indexed);
        drop(list);

        let mut list = sources(1);
        src_list_func_args(Some(&mut list), ExprList::default()).unwrap();
        assert!(
            matches!(&list.0[0].arguments, SourceArguments::TableFunction(args) if args.0.is_empty())
        );
    }

    #[test]
    fn shift_and_append_keep_the_rightmost_right_join_tag_and_from_limit() {
        let mut tail = sources(5);
        tail.0[0].join = JoinType::RIGHT;
        tail.0[1].join = JoinType::INNER;
        tail.0[2].join = JoinType::RIGHT.union(JoinType::LEFT);
        tail.0[3].join = JoinType::CROSS;
        src_list_shift_join_type(&mut tail);
        let tag = JoinType::LEFT_OF_RIGHT_JOIN;
        assert_eq!(tail.0[0].join, tag);
        assert_eq!(tail.0[1].join, tag.union(JoinType::RIGHT));
        assert_eq!(tail.0[2].join, tag.union(JoinType::INNER));
        assert_eq!(tail.0[3].join, JoinType::RIGHT.union(JoinType::LEFT));
        assert_eq!(tail.0[4].join, JoinType::CROSS);
        let mut parse = Parse::default();
        let mut head = sources(1);
        src_list_append_list(&mut parse, &mut head, tail).unwrap();
        assert_eq!(head.0[0].join, tag);

        for _ in head.0.len()..MAX_FROM_TERMS {
            head = src_list_append_from_term(&mut parse, Some(head), term(), None).unwrap();
        }
        let error = src_list_append_list(&mut parse, &mut head, sources(1)).unwrap_err();
        assert_eq!(
            error.message_bytes(),
            b"too many FROM clause terms, max: 200"
        );
        assert_eq!(head.0.len(), MAX_FROM_TERMS);
        assert_eq!(parse.error, Some(error));
    }

    #[test]
    fn cursor_assignment_is_preorder_and_does_not_revisit_assigned_subqueries() {
        scoped(&mut Host::default(), ParseTail::default(), 0, |ctx| {
            let mut list = sources(3);
            for item in &mut list.0[..2] {
                let sel = Box::new(Select {
                    source: sources(1),
                    ..Select::default()
                });
                src_item_attach_subquery(item, sel).unwrap();
            }
            list.0[1].cursor = Some(CursorId(12));
            src_list_assign_cursors(ctx, &mut list).unwrap();
            src_list_assign_cursors(ctx, &mut list).unwrap();
            assert_eq!(list.0[0].cursor, Some(CursorId(0)));
            assert_eq!(list.0[2].cursor, Some(CursorId(2)));
            assert_eq!(
                subquery_detach(&mut list.0[0]).unwrap().source.0[0].cursor,
                Some(CursorId(1))
            );
            assert_eq!(
                subquery_detach(&mut list.0[1]).unwrap().source.0[0].cursor,
                None
            );
            ctx.with_parse(|parse| {
                assert_eq!(parse.cursors, 3);
                parse.cursors = i32::MAX as u32;
                Ok(())
            })
            .unwrap();
            assert_eq!(
                src_list_assign_cursors(ctx, &mut sources(1))
                    .unwrap_err()
                    .code,
                ResultCode::TOOBIG
            );
        });
    }

    #[test]
    fn begin_modes_use_the_live_btree_flag_and_preserve_slot_order() {
        for (mode, write) in [
            (TransactionMode::Deferred, None),
            (TransactionMode::Immediate, Some(1)),
            (TransactionMode::Exclusive, Some(2)),
        ] {
            let mut host = Host::default();
            scoped(&mut host, ParseTail::default(), 0, |ctx| {
                begin_transaction(ctx, mode).unwrap();
                let ops = body(ctx);
                let tail = ops.last().unwrap();
                assert_eq!(tail.opcode, Opcode::AutoCommit);
                assert_eq!(tail.p1.as_i32().unwrap(), 0);
                if let Some(write) = write {
                    assert_eq!(ops.len(), 4);
                    for (slot, (op, access)) in ops[..3].iter().zip([write, write, 0]).enumerate() {
                        assert_eq!(op.opcode, Opcode::Transaction);
                        assert_eq!(op.p1.as_database().unwrap().index(), slot);
                        assert_eq!(op.p2.as_i32().unwrap(), access);
                        assert_eq!(op.p5, 0);
                    }
                    ctx.with_vdbe(|vdbe| {
                        assert!(vdbe.code().metadata.databases.test(DbId::TEMP));
                        assert!(!vdbe.code().metadata.lock_mask.test(DbId::TEMP));
                        assert!(vdbe.code().metadata.lock_mask.test(DbId::MAIN));
                        Ok(())
                    })
                    .unwrap();
                } else {
                    assert_eq!(ops.len(), 1);
                }
            });
            assert_eq!(
                host.auth,
                vec![(SQLITE_TRANSACTION, b"BEGIN".to_vec(), None)]
            );
            let probes = host.readonly_probes.into_inner();
            assert_eq!(
                probes,
                if write.is_some() {
                    vec![DbId::MAIN, DbId::new(2).unwrap()]
                } else {
                    vec![]
                }
            );
        }
    }

    #[test]
    fn savepoint_and_end_transactions_authorize_the_dequoted_operation() {
        let mut host = Host::default();
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            end_transaction(ctx, TransactionEnd::Commit).unwrap();
            end_transaction(ctx, TransactionEnd::Rollback).unwrap();
            for op in [
                SavepointOp::Begin,
                SavepointOp::Release,
                SavepointOp::Rollback,
            ] {
                savepoint(ctx, op, token(b"'a''b'")).unwrap();
            }
            let ops = body(ctx);
            for (op, rollback) in ops[..2].iter().zip([0, 1]) {
                assert_eq!(op.opcode, Opcode::AutoCommit);
                assert_eq!(op.p1.as_i32().unwrap(), 1);
                assert_eq!(op.p2.as_i32().unwrap(), rollback);
            }
            for (op, action) in ops[2..].iter().zip(0..3) {
                assert_eq!(op.opcode, Opcode::Savepoint);
                assert_eq!(op.p1.as_i32().unwrap(), action);
                assert!(matches!(&op.p4, P4::Bytes(name) if name.as_ref() == b"a'b"));
            }
        });
        assert_eq!(
            host.auth,
            [
                (SQLITE_TRANSACTION, b"COMMIT".to_vec(), None),
                (SQLITE_TRANSACTION, b"ROLLBACK".to_vec(), None),
                (SQLITE_SAVEPOINT, b"BEGIN".to_vec(), Some(b"a'b".to_vec())),
                (SQLITE_SAVEPOINT, b"RELEASE".to_vec(), Some(b"a'b".to_vec())),
                (
                    SQLITE_SAVEPOINT,
                    b"ROLLBACK".to_vec(),
                    Some(b"a'b".to_vec())
                ),
            ]
        );
        for decision in [AuthorizerDecision::Deny, AuthorizerDecision::Ignore] {
            host.authorizer = decision;
            scoped(&mut host, ParseTail::default(), 0, |ctx| {
                let result = savepoint(ctx, SavepointOp::Begin, token(b"p"));
                if decision == AuthorizerDecision::Deny {
                    assert_eq!(result.unwrap_err().code, ResultCode::AUTH);
                } else {
                    result.unwrap();
                }
                assert!(body(ctx).is_empty());
            });
        }
    }

    #[test]
    fn temp_open_is_lazy_and_schema_verification_shares_write_flags() {
        let mut host = Host::default();
        for explain in [1, 2] {
            scoped(
                &mut host,
                ParseTail {
                    explain,
                    ..ParseTail::default()
                },
                0,
                |ctx| {
                    ctx.code_verify_schema(DbId::TEMP).unwrap();
                    ctx.begin_write_operation(DbId::TEMP, true).unwrap();
                    ctx.begin_write_operation(DbId::MAIN, false).unwrap();
                    ctx.with_parse(|parse| {
                        assert!(parse.cookie_mask.test(DbId::TEMP));
                        assert!(parse.write_mask.test(DbId::TEMP));
                        assert!(parse.write_mask.test(DbId::MAIN));
                        assert!(parse.multi_write);
                        Ok(())
                    })
                    .unwrap();
                },
            );
        }
        assert_eq!(host.temp_opens, 0);

        scoped(&mut host, ParseTail::default(), 1, |ctx| {
            code_verify_named_schema(ctx, Some(b"AUX")).unwrap();
            ctx.with_parse(|parse| {
                assert!(!parse.cookie_mask.test(DbId::MAIN));
                assert!(!parse.cookie_mask.test(DbId::TEMP));
                assert!(parse.cookie_mask.test(DbId::new(2).unwrap()));
                Ok(())
            })
            .unwrap();
            code_verify_named_schema(ctx, None).unwrap();
            ctx.code_verify_schema(DbId::TEMP).unwrap();
            ctx.code_verify_schema(DbId::TEMP).unwrap();
            multi_write(ctx).unwrap();
            ctx.with_parse(|parse| {
                assert!(parse.cookie_mask.test(DbId::MAIN));
                assert!(parse.cookie_mask.test(DbId::TEMP));
                assert!(parse.multi_write);
                assert!(parse.write_mask.is_empty());
                Ok(())
            })
            .unwrap();
        });
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            ctx.code_verify_schema(DbId::TEMP).unwrap();
        });
        assert_eq!(host.temp_opens, 1);

        let mut host = Host {
            temp_error: Some(DbError::new(ResultCode::NOMEM, "temp allocation failed")),
            ..Host::default()
        };
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            assert_eq!(
                ctx.begin_write_operation(DbId::TEMP, false)
                    .unwrap_err()
                    .code,
                ResultCode::NOMEM
            );
            ctx.with_parse(|parse| {
                assert!(parse.cookie_mask.test(DbId::TEMP));
                assert!(parse.write_mask.test(DbId::TEMP));
                Ok(())
            })
            .unwrap();
        });
    }

    #[test]
    fn unique_and_rowid_halts_keep_extended_codes_and_raw_diagnostics() {
        let mut host = Host::default();
        let mut table = table(b"t", 0, vec![]);
        table.columns.push(Column {
            name: b"c\xff".as_slice().into(),
            declared_type: None,
            standard_type: Default::default(),
            collation: None,
            affinity: Default::default(),
            not_null: ConflictAction::None,
            size_estimate: 0,
            name_hash: 0,
            default_index: None,
            flags: core::sqliteint::ColumnFlags::VIRTUAL,
        });
        let mut index = index(b"i'quoted", 0, 0);
        index.has_expression = true;
        index.has_virtual_column = true;
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            unique_constraint(ctx, ConflictAction::Fail, &index, &table.name, &table.columns)
                .unwrap();
            rowid_constraint(ctx, ConflictAction::Replace, &table.name, &table.columns, None)
                .unwrap();
            ctx.with_parse(|parse| {
                assert!(!parse.may_abort);
                Ok(())
            })
            .unwrap();
            rowid_constraint(ctx, ConflictAction::Abort, &table.name, &table.columns, Some(0))
                .unwrap();
            index.columns[0] = IndexedColumn::Expression;
            index.has_virtual_column = false;
            expr_list_append(
                &mut index.expressions,
                Expr::new(ExprOp::Column, ExprOrigin::Offset(0)),
            )
            .unwrap();
            unique_constraint(ctx, ConflictAction::Rollback, &index, &table.name, &table.columns)
                .unwrap();
            let ops = body(ctx);
            for (op, (code, message)) in ops.iter().zip([
                (2067, b"t.c\xff".as_slice()),
                (2579, b"t.rowid"),
                (1555, b"t.c\xff"),
                (2067, b"index 'i''quoted'"),
            ]) {
                assert_eq!(op.opcode, Opcode::Halt);
                assert_eq!(op.p1.as_i32().unwrap(), code);
                assert_eq!(op.p5, 2);
                assert!(matches!(&op.p4, P4::Bytes(bytes) if bytes.as_ref() == message));
            }
            ctx.with_parse(|parse| {
                assert!(parse.may_abort);
                Ok(())
            })
            .unwrap();
        });
        host.limits[LENGTH_LIMIT] = 12;
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            unique_constraint(ctx, ConflictAction::Abort, &index, &table.name, &table.columns)
                .unwrap();
            assert!(matches!(body(ctx)[0].p4, P4::None));
        });
        host.limits[LENGTH_LIMIT] = 3;
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            rowid_constraint(ctx, ConflictAction::Abort, &table.name, &table.columns, Some(0))
                .unwrap();
            assert!(matches!(&body(ctx)[0].p4, P4::Bytes(bytes) if bytes.as_ref() == b"t.c\xff"));
        });
    }

    #[test]
    fn reindex_rebuilds_the_union_without_duplicate_refills() {
        let mut host = Host {
            tables: vec![
                table(b"expressions", 0, vec![IndexId(0), IndexId(1)]),
                table(b"aux_table", 2, vec![IndexId(2), IndexId(3)]),
            ],
            indexes: vec![
                index(b"main_expr", 0, 0),
                index(b"main_plain", 0, 0),
                index(b"expressions", 2, 1),
                index(b"aux_plain", 2, 1),
            ],
            ..Host::default()
        };
        host.indexes[0].has_expression = true;
        host.indexes[2].has_expression = true;
        for (id, table) in host.tables.iter().enumerate() {
            host.schemas[table.schema.0 as usize]
                .tables
                .insert(table.name.clone(), Some(TableId(id as u32)))
                .unwrap();
        }
        for (id, index) in host.indexes.iter().enumerate() {
            host.schemas[index.schema.0 as usize]
                .indexes
                .insert(index.name.clone(), Some(IndexId(id as u32)))
                .unwrap();
        }
        let aux = DbId::new(2).unwrap();
        for (first, second, expected) in [
            (
                token(b"Expressions"),
                None,
                vec![
                    (DbId::MAIN, IndexId(0)),
                    (DbId::MAIN, IndexId(1)),
                    (aux, IndexId(2)),
                ],
            ),
            (
                token(b"[aux]"),
                Some(token(b"Expressions")),
                vec![(aux, IndexId(2))],
            ),
        ] {
            scoped(&mut host, ParseTail::default(), 0, |ctx| {
                let mut seen = Vec::new();
                reindex(
                    ctx,
                    Some(first),
                    second,
                    |ctx, db, index| {
                        ctx.with_parse(|parse| {
                            assert!(parse.write_mask.test(db));
                            Ok(())
                        })?;
                        seen.push((db, index));
                        Ok(())
                    },
                )
                .unwrap();
                assert_eq!(seen, expected);
            });
        }
        assert_eq!(host.reads, 2);

        host.indexes[3].collations[1] = KeyCollation::Named(b"eXpressions".as_slice().into());
        host.collations
            .register(CollSeq {
                name: b"expressions".as_slice().into(),
                encoding: Encoding::Utf8,
                compare: Some(Box::new(<[u8]>::cmp)),
                aligned: false,
                destructor: None,
            })
            .unwrap();
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            let mut seen = Vec::new();
            reindex(ctx, Some(token(b"Expressions")), None, |_, db, index| {
                seen.push((db, index));
                Ok(())
            })
            .unwrap();
            assert_eq!(
                seen,
                [
                    (DbId::MAIN, IndexId(0)),
                    (aux, IndexId(2)),
                    (aux, IndexId(3))
                ]
            );
        });
        assert!(host.collation_requests.is_empty());

        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            let mut seen = Vec::new();
            let error = reindex(ctx, Some(token(b"aux_table")), None, |ctx, _, index| {
                seen.push(index);
                if index == IndexId(2) {
                    let error = ctx.with_parse(|parse| {
                        Ok(record_error(parse, DbError::new(ResultCode::AUTH, "not authorized")))
                    })?;
                    return Err(RefillError::Recorded(error));
                }
                Ok(())
            })
            .unwrap_err();
            assert_eq!(error.error.code, ResultCode::AUTH);
            assert_eq!(seen, [IndexId(2), IndexId(3)]);
        });

        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            let unknown = Token {
                bytes: b"[unknown]",
                offset: 8,
            };
            let error = reindex(
                ctx,
                Some(unknown),
                Some(token(b"x")),
                |_, _, _| unreachable!(),
            )
            .unwrap_err();
            assert_eq!(error.error.message_bytes(), b"unknown database [unknown]");
            assert_eq!(error.span, Some(8..17));
        });
    }

    #[test]
    fn draft_and_installed_keys_distinguish_missing_collation_from_retry() {
        let mut host = Host::default();
        let mut draft = index(b"i", 0, 0);
        draft.unique_not_null = true;
        draft.collations[0] = KeyCollation::Named(b"custom".as_slice().into());
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            assert_eq!(
                key_info_of_index(ctx, IndexKey::Draft(&draft))
                    .unwrap_err()
                    .code,
                ResultCode::ERROR_MISSING_COLLSEQ
            );
        });
        assert!(!draft.no_query);
        assert_eq!(host.collation_requests, [b"custom".to_vec()]);
        host.indexes.push(index(b"installed", 0, 0));
        host.indexes[0].collations[0] = KeyCollation::Named(b"custom".as_slice().into());
        host.schemas[0]
            .indexes
            .insert(b"installed".as_slice().into(), Some(IndexId(0)))
            .unwrap();
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            assert_eq!(
                key_info_of_index(ctx, IndexKey::Installed(DbId::MAIN, IndexId(0)))
                    .unwrap_err()
                    .code,
                ResultCode::ERROR_RETRY
            );
        });
        assert!(host.indexes[0].no_query);
        host.collations
            .register(CollSeq {
                name: b"custom".as_slice().into(),
                encoding: Encoding::Utf8,
                compare: Some(Box::new(<[u8]>::cmp)),
                aligned: false,
                destructor: None,
            })
            .unwrap();
        scoped(&mut host, ParseTail::default(), 0, |ctx| {
            for (unique_not_null, expected) in [(true, 1), (false, 2)] {
                draft.unique_not_null = unique_not_null;
                let key = key_info_of_index(ctx, IndexKey::Draft(&draft)).unwrap();
                assert!(matches!(
                    key.as_ref(),
                    KeyInfo::Index { key_fields, fields, .. }
                        if *key_fields == expected && fields.len() == 2
                            && fields[0].sort == SortFlags::DESC
                            && fields[1].collation == KeyCollation::IntrinsicBinary
                ));
            }
        });
    }

    #[test]
    fn with_duplicate_is_case_insensitive_and_retains_the_parsed_cte() {
        let mut parse = Parse::default();
        let mut with = With::default();
        for (spelling, mode) in [
            (b"[W\xff]".as_slice(), Materialization::Yes),
            (b"w\xff", Materialization::No),
        ] {
            let cte = cte_new(
                token(spelling),
                ExprList::default(),
                Select::default(),
                mode,
            )
            .unwrap();
            let result = with_add(&mut parse, &mut with, cte);
            if mode == Materialization::Yes {
                result.unwrap();
            } else {
                assert_eq!(
                    result.unwrap_err().message_bytes(),
                    b"duplicate WITH table name: w\xff"
                );
            }
        }
        assert_eq!(with.ctes[1].materialization, Materialization::No);
        assert_eq!(parse.errors, 1);
        drop(with);
    }
}
