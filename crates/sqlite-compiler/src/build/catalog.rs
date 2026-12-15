//! Prepare-time schema lookup, object lifecycle, and statement finalization.

use std::{mem, num::NonZeroU16, num::NonZeroU32};

use core::global::SQLITE3_CONFIG;
use core::printf::{
    sqlite3_str_accum_init, sqlite3_str_appendf, sqlite3_str_finish,
    sqlite3_vmprintf_for_connection, PrintfArg, PrintfContext, SQLITE_PRINT_BUF_SIZE,
};
use core::sqliteint::{
    schema_table, AuthorizerDecision, Column, ColumnFlags, ConnectionFlags, CursorId, Db, DbError,
    DbFlags, DbId, DbMask, DbResult, Expr, ExprArguments, ExprDetail, ExprFlags, ExprList,
    ExprLiteral, ExprOp, FKey, FrameBound, ImposterMode, Index, IndexId, IndexedColumn,
    LocateFlags, Parse, Pc, PrepareFlags, Register, ResultCode, Schema, SchemaFlags, SchemaId,
    SchemaLoadState, SourceBinding, SrcItem, StatementId, Table, TableFlags, TableId, TableKind,
    TableLock, Token, VmSchemaUsage, WalkControl, Walker, LEGACY_SCHEMA_TABLE,
    LEGACY_TEMP_SCHEMA_TABLE, OMIT_TEMPDB, PREFERRED_SCHEMA_TABLE, PREFERRED_TEMP_SCHEMA_TABLE,
    SCHEMA_ROOT, SQLITE_MAX_DB,
    SQLITE_PRINTF_INTERNAL,
};
use core::util::dequote;
use storage::pager::PAGER_JOURNALMODE_QUERY;
use syntax::parse::{part_01::ParseError, TK_FUNCTION};
use vm::Operand::{Address, Cursor, Database, Int, Register as Reg};
use vm::{Opcode, P4};

use super::indexes::read_only_shadow_tables;
use crate::auth::{auth_check, SQLITE_FUNCTION};
use crate::delete::{copy_bytes, emit, error_parts, internal, op};
use crate::dispatch::CompileActions;
use crate::host::CompileHost;
use crate::expr::ast_affinity::expr_list_append;
use crate::expr::emit::{ExprEmitServices, ExprEmitter};
use crate::insert::sqlite3_autoincrement_begin;
use crate::spine::CompileContext;

type Context<'scope, 'sql, 'draft> = CompileContext<'scope, 'sql, 'draft>;
const ZERO: vm::Operand = Int(0);
const LENGTH_LIMIT: usize = 0;

/// Rebind CHECK and generated-column expressions when publishing a table draft.
pub fn rebind_table_expressions(table: &mut Table, draft: TableId, live: TableId) {
    let TableKind::Ordinary { defaults, .. } = &mut table.kind else {
        return;
    };
    let mut parse = Parse::default();
    let mut walker = Walker {
        parse: &mut parse,
        expr_callback: Some(|walker, expr| {
            let (draft, live) = walker.context;
            if matches!(expr.detail, ExprDetail::Table(Some(id)) if id == draft) {
                expr.detail = ExprDetail::Table(Some(live));
            }
            WalkControl::Continue
        }),
        select_callback: None,
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
        context: (draft, live),
    };
    crate::walker::walk_expr_list(&mut walker, &mut table.checks_or_view_column_names);
    crate::walker::walk_expr_list(&mut walker, defaults);
}

fn record_error<T>(context: &mut Context<'_, '_, '_>, error: DbError) -> DbResult<T> {
    context.with_parse(|parse| {
        parse.errors = parse.errors.saturating_add(1);
        parse.error = Some(error.clone());
        parse.tail.with = None;
        Ok(())
    })?;
    Err(error)
}

fn attached_slots(count: usize) -> DbResult<impl DoubleEndedIterator<Item = DbId>> {
    if count > SQLITE_MAX_DB {
        return Err(internal("too many database slots"));
    }
    Ok((0..count).map(|i| DbId::new(i as u8).expect("validated database slot")))
}

fn search_order(count: usize) -> DbResult<impl Iterator<Item = DbId>> {
    let slots = attached_slots(count)?;
    Ok((!OMIT_TEMPDB && count > 1)
        .then_some(DbId::TEMP)
        .into_iter()
        .chain(slots.filter(|&db| db != DbId::TEMP)))
}

fn same_name(a: &[u8], b: &[u8]) -> bool {
    a.eq_ignore_ascii_case(b)
}

pub(crate) fn name_from_token(token: Option<Token<'_>>) -> DbResult<Option<Box<[u8]>>> {
    token
        .map(|token| {
            let mut name = copy_bytes(token.bytes)?.into_vec();
            dequote(&mut name)?;
            Ok(name.into_boxed_slice())
        })
        .transpose()
}

pub(crate) fn find_db_name(databases: &[Db], name: Option<&[u8]>) -> DbResult<Option<DbId>> {
    let Some(name) = name else { return Ok(None) };
    Ok(attached_slots(databases.len())?.rev().find(|&db| {
        same_name(&databases[db.index()].schema_name, name)
            || (db == DbId::MAIN && same_name(name, b"main"))
    }))
}

pub(crate) fn find_db(databases: &[Db], token: Option<Token<'_>>) -> DbResult<Option<DbId>> {
    find_db_name(databases, name_from_token(token)?.as_deref())
}

pub(crate) fn two_part_name<'sql>(
    context: &mut Context<'_, 'sql, '_>,
    first: Token<'sql>,
    second: Option<Token<'sql>>,
) -> Result<(DbId, Token<'sql>), ParseError> {
    let init = context.connection().schema_load;
    let Some(second) = second.filter(|token| !token.bytes.is_empty()) else {
        return Ok((init.db.unwrap_or(DbId::MAIN), first));
    };
    if init.busy != SchemaLoadState::Idle {
        return record_error(context, DbError::new(ResultCode::ERROR, "corrupt database"))
            .map_err(ParseError::from);
    }
    if let Some(db) = find_db(context.connection().databases, Some(first))? {
        return Ok((db, second));
    }
    let error = error_parts(ResultCode::ERROR, &[b"unknown database ", first.bytes]);
    record_error(context, error).map_err(|error| ParseError {
        span: (error.code == ResultCode::ERROR)
            .then(|| first.offset.checked_add(first.bytes.len()))
            .flatten()
            .map(|end| first.offset..end),
        error,
    })
}

pub(crate) fn database_for_schema(databases: &[Db], schema: SchemaId) -> DbResult<DbId> {
    attached_slots(databases.len())?
        .find(|db| databases[db.index()].schema == schema)
        .ok_or_else(|| DbError::new(ResultCode::SCHEMA, "schema is no longer attached"))
}

pub(crate) fn table_database(databases: &[Db], name: &[u8]) -> DbResult<Option<DbId>> {
    // An official name takes precedence over the legacy MAIN alias.
    Ok(attached_slots(databases.len())?
        .find(|db| same_name(&databases[db.index()].schema_name, name))
        .or_else(|| (!databases.is_empty() && same_name(name, b"main")).then_some(DbId::MAIN)))
}

pub(crate) fn preferred_table_name(name: &[u8]) -> &[u8] {
    if same_name(name, LEGACY_SCHEMA_TABLE) {
        PREFERRED_SCHEMA_TABLE
    } else if same_name(name, LEGACY_TEMP_SCHEMA_TABLE) {
        PREFERRED_TEMP_SCHEMA_TABLE
    } else {
        name
    }
}

pub(crate) fn find_table_in_schema(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    name: &[u8],
) -> DbResult<Option<TableId>> {
    Ok(lookup_table_in_schema(
        context.catalog_schema(db)?.schema,
        db,
        name,
    ))
}

pub(crate) fn lookup_table_in_schema(schema: &Schema, db: DbId, name: &[u8]) -> Option<TableId> {
    let tables = &schema.tables;
    tables.find(name).copied().or_else(|| {
        let is_alias = same_name(name, PREFERRED_SCHEMA_TABLE)
            || (db == DbId::TEMP
                && (same_name(name, LEGACY_SCHEMA_TABLE)
                    || same_name(name, PREFERRED_TEMP_SCHEMA_TABLE)));
        if is_alias {
            tables.find(schema_table(db)).copied()
        } else {
            None
        }
    })
}

pub(crate) fn find_table(
    context: &mut Context<'_, '_, '_>,
    name: &[u8],
    database: Option<&[u8]>,
) -> DbResult<Option<(DbId, TableId)>> {
    let databases = context.connection().databases;
    let count = databases.len();
    if let Some(database) = database {
        return match table_database(databases, database)? {
            Some(db) => Ok(find_table_in_schema(context, db, name)?.map(|id| (db, id))),
            None => Ok(None),
        };
    }
    find_unqualified_table(count, name, |db, table| {
        Ok(context.catalog_schema(db)?.schema.tables.find(table).copied())
    })
}

/// Resolve a table name without preparing SQL or recording compiler schema use.
pub fn find_table_in_catalog(
    host: &impl CompileHost,
    name: &[u8],
    database: Option<&[u8]>,
) -> DbResult<Option<TableId>> {
    let view = host.connection();
    if let Some(database) = database {
        let Some(db) = table_database(view.databases, database)? else {
            return Ok(None);
        };
        return Ok(lookup_table_in_schema(host.schema(db)?.schema, db, name));
    }
    Ok(find_unqualified_table(view.databases.len(), name, |db, table| {
        Ok(host.schema(db)?.schema.tables.find(table).copied())
    })?
    .map(|(_, table)| table))
}

fn find_unqualified_table(
    count: usize,
    name: &[u8],
    mut lookup: impl FnMut(DbId, &[u8]) -> DbResult<Option<TableId>>,
) -> DbResult<Option<(DbId, TableId)>> {
    for db in search_order(count)? {
        if let Some(id) = lookup(db, name)? {
            return Ok(Some((db, id)));
        }
    }
    // Unqualified lookup tries all exact spellings before either schema alias.
    for (db, alias) in [
        (DbId::MAIN, PREFERRED_SCHEMA_TABLE),
        (DbId::TEMP, PREFERRED_TEMP_SCHEMA_TABLE),
    ] {
        if db.index() < count && same_name(alias, name) {
            return Ok(lookup(db, schema_table(db))?.map(|id| (db, id)));
        }
    }
    Ok(None)
}

pub(crate) fn find_index(
    context: &mut Context<'_, '_, '_>,
    name: &[u8],
    database: Option<&[u8]>,
) -> DbResult<Option<(DbId, IndexId)>> {
    for db in search_order(context.connection().databases.len())? {
        if let Some(qualifier) = database {
            let slot = &context.connection().databases[db.index()];
            if !(same_name(&slot.schema_name, qualifier)
                || (db == DbId::MAIN && same_name(b"main", qualifier)))
            {
                continue;
            }
        }
        if let Some(&index) = context.catalog_schema(db)?.schema.indexes.find(name) {
            return Ok(Some((db, index)));
        }
    }
    Ok(None)
}

fn locate(
    context: &mut Context<'_, '_, '_>,
    flags: LocateFlags,
    name: &[u8],
    database: Option<&[u8]>,
    fixed: Option<SchemaId>,
    on_missing: impl FnOnce(&mut Context<'_, '_, '_>) -> DbResult<()>,
) -> DbResult<Option<(DbId, TableId)>> {
    if !context
        .connection()
        .db_flags
        .contains(DbFlags::SCHEMA_KNOWN_OK)
    {
        context.read_schema()?;
    }
    let fixed_db = fixed
        .map(|schema| database_for_schema(context.connection().databases, schema))
        .transpose()?;
    let found = match fixed_db {
        Some(db) => find_table_in_schema(context, db, name)?.map(|id| (db, id)),
        None => find_table(context, name, database)?,
    };
    let no_vtab = context.with_parse(|parse| {
        Ok(PrepareFlags(u32::from(parse.prep_flags)).contains(PrepareFlags::NO_VTAB))
    })?;
    if let Some((db, id)) = found {
        if !no_vtab || !context.catalog_table(db, id)?.is_virtual() {
            return Ok(found);
        }
        // An existing virtual table rejected by NO_VTAB is an error even for NO_ERROR.
    } else {
        if !no_vtab && context.connection().schema_load.busy == SchemaLoadState::Idle {
            if let Some(table) = context.locate_eponymous_table(name)? {
                return Ok(Some(table));
            }
        }
        if flags.contains(LocateFlags::NO_ERROR) {
            return Ok(None);
        }
        context.with_parse(|parse| {
            parse.check_schema = true;
            Ok(())
        })?;
        on_missing(context)?;
    }
    let connection = context.connection();
    let database = fixed_db
        .map(|db| connection.databases[db.index()].schema_name.as_ref())
        .or(database);
    let prefix: &[u8] = if flags.contains(LocateFlags::VIEW) {
        b"no such view: "
    } else {
        b"no such table: "
    };
    let error = if let Some(database) = database {
        error_parts(ResultCode::ERROR, &[prefix, database, b".", name])
    } else {
        error_parts(ResultCode::ERROR, &[prefix, name])
    };
    record_error(context, error)
}

pub(crate) fn locate_table(
    context: &mut Context<'_, '_, '_>,
    flags: LocateFlags,
    name: &[u8],
    database: Option<&[u8]>,
) -> DbResult<Option<(DbId, TableId)>> {
    locate(context, flags, name, database, None, |_| Ok(()))
}

pub(crate) fn locate_table_item(
    context: &mut Context<'_, '_, '_>,
    flags: LocateFlags,
    item: &SrcItem,
) -> DbResult<Option<(DbId, TableId)>> {
    locate_item(context, flags, item, |_| Ok(()))
}

pub(crate) fn require_table_item(
    context: &mut Context<'_, '_, '_>,
    item: &SrcItem,
    on_missing: impl FnOnce(&mut Context<'_, '_, '_>) -> DbResult<()>,
) -> DbResult<(DbId, TableId)> {
    locate_item(context, LocateFlags::default(), item, on_missing)?
        .ok_or_else(|| internal("required catalog lookup returned no table"))
}

fn locate_item(
    context: &mut Context<'_, '_, '_>,
    flags: LocateFlags,
    item: &SrcItem,
    on_missing: impl FnOnce(&mut Context<'_, '_, '_>) -> DbResult<()>,
) -> DbResult<Option<(DbId, TableId)>> {
    let name = item
        .name
        .as_deref()
        .ok_or_else(|| internal("unnamed catalog source"))?;
    let (database, schema) = match &item.binding {
        SourceBinding::Unqualified => (None, None),
        SourceBinding::Database(db) => (Some(db.as_ref()), None),
        SourceBinding::FixedSchema(schema) => (None, Some(*schema)),
        SourceBinding::Subquery(_) => return Err(internal("catalog lookup requested for a subquery")),
    };
    locate(context, flags, name, database, schema, on_missing)
}

pub(crate) fn writable_schema(flags: ConnectionFlags) -> bool {
    flags.contains(ConnectionFlags::WRITE_SCHEMA) && !flags.contains(ConnectionFlags::DEFENSIVE)
}

pub(crate) fn check_object_name(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    name: &[u8],
    object_type: &[u8],
    table_name: &[u8],
) -> DbResult<()> {
    let connection = context.connection();
    if writable_schema(connection.flags)
        || connection.schema_load.imposter_table != ImposterMode::Off
        || !SQLITE3_CONFIG
            .read()
            .map_err(|_| internal("poisoned SQLite configuration"))?
            .extra_schema_checks
    {
        return Ok(());
    }
    if connection.schema_load.busy != SchemaLoadState::Idle {
        let row = context.schema_load_row()?;
        if row.object_type.is_some_and(|s| same_name(s, object_type))
            && row.name.is_some_and(|s| same_name(s, name))
            && row.table_name.is_some_and(|s| same_name(s, table_name))
        {
            return Ok(());
        }
        // The loader supplies the final malformed-schema diagnostic.
        return record_error(context, DbError::new(ResultCode::ERROR, ""));
    }
    if (!context.is_nested() && name.get(..7).is_some_and(|s| same_name(s, b"sqlite_")))
        || (read_only_shadow_tables(context)? && context.shadow_table_name(db, name)?)
    {
        let error = error_parts(
            ResultCode::ERROR,
            &[b"object name reserved for internal use: ", name],
        );
        return record_error(context, error);
    }
    Ok(())
}

pub(crate) fn column_set_expr(table: &mut Table, column: usize, expression: Expr) -> DbResult<()> {
    let TableKind::Ordinary { defaults, .. } = &mut table.kind else {
        return Err(internal("column expression requires an ordinary table"));
    };
    let column = table
        .columns
        .get_mut(column)
        .ok_or_else(|| internal("column expression is out of range"))?;
    if let Some(index) = column.default_index {
        let item = defaults
            .0
            .get_mut(usize::from(index.get()) - 1)
            .ok_or_else(|| internal("missing column expression"))?;
        item.expr = expression;
    } else {
        let index = u16::try_from(defaults.0.len().saturating_add(1))
            .ok()
            .and_then(NonZeroU16::new)
            .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many columns"))?;
        expr_list_append(defaults, expression)?;
        column.default_index = Some(index);
    }
    Ok(())
}

pub(crate) fn column_expr<'a>(table: &'a Table, column: &Column) -> Option<&'a Expr> {
    let TableKind::Ordinary { defaults, .. } = &table.kind else {
        return None;
    };
    let index = usize::from(column.default_index?.get()) - 1;
    defaults.0.get(index).map(|item| &item.expr)
}

fn auth_functions(context: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<()> {
    let ExprLiteral::Token(name) = &expr.literal else {
        return Err(internal("function expression has no name"));
    };
    let decision = auth_check(context, SQLITE_FUNCTION, None, Some(name), None)?;
    if decision == AuthorizerDecision::Allow {
        return context.validate_planning_catalog();
    }
    let error = error_parts(
        ResultCode::ERROR,
        &[b"not authorized to use function: ", name],
    );
    if !context.is_nested() {
        context.with_diagnostics(|_, diagnostics| {
            diagnostics.record_error_offset_of_expr(expr);
            Ok(())
        })?;
    }
    record_error(context, error)
}

// Walk only expressions: the upstream walker has no SELECT callback here.
fn walk_functions(mut expr: &Expr, check: &mut impl FnMut(&Expr) -> DbResult<()>) -> DbResult<()> {
    loop {
        if expr.op == ExprOp::Token(TK_FUNCTION) {
            check(expr)?;
        }
        if expr
            .flags
            .intersects(ExprFlags::TOKEN_ONLY.union(ExprFlags::LEAF))
        {
            return Ok(());
        }
        if let Some(left) = expr.left.as_deref() {
            walk_functions(left, check)?;
        }
        if let Some(right) = expr.right.as_deref() {
            expr = right;
            continue;
        }
        match &expr.arguments {
            ExprArguments::Select(_) => return Ok(()),
            ExprArguments::List(args) => walk_function_list(args, check)?,
            ExprArguments::None => {}
        }
        if let ExprDetail::Window(window) = &expr.detail {
            walk_function_list(&window.order_by, check)?;
            walk_function_list(&window.partition, check)?;
            if let Some(filter) = window.filter.as_deref() {
                walk_functions(filter, check)?;
            }
            for bound in [&window.start, &window.end] {
                if let FrameBound::Preceding(expr) | FrameBound::Following(expr) = bound {
                    walk_functions(expr, check)?;
                }
            }
        }
        return Ok(());
    }
}

fn walk_function_list(
    list: &ExprList,
    check: &mut impl FnMut(&Expr) -> DbResult<()>,
) -> DbResult<()> {
    for item in &list.0 {
        walk_functions(&item.expr, check)?;
    }
    Ok(())
}

pub(crate) fn authorize_default_functions(
    context: &mut Context<'_, '_, '_>,
    expr: &Expr,
) -> DbResult<()> {
    if context.has_authorizer()
        && context.connection().schema_load.busy == SchemaLoadState::Idle
        && !context.tail().mode.is_special()
    {
        walk_functions(expr, &mut |function| auth_functions(context, function))?;
    }
    Ok(())
}

/// Column reads stop this default's authorization walk on SQL denial, but
/// still allow independent reads to run. The parse retains the SQL error.
pub(crate) fn authorize_column_default(
    context: &mut Context<'_, '_, '_>,
    expr: &Expr,
) -> DbResult<()> {
    match authorize_default_functions(context, expr) {
        Err(error) if context.is_latched_sql_error(&error) => Ok(()),
        result => result,
    }
}

pub(crate) fn column_set_coll(column: &mut Column, name: Box<[u8]>) {
    column.collation = Some(name);
    column.flags.insert(ColumnFlags::HAS_COLLATION);
}

pub fn delete_column_names(table: &mut Table) {
    table.columns = Vec::new();
    table.non_virtual_columns = 0;
    table.column_hashes.fill(0);
    if let TableKind::Ordinary { defaults, .. } = &mut table.kind {
        *defaults = ExprList::default();
    }
}

pub(crate) fn primary_key_index(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    indexes: &[IndexId],
) -> DbResult<Option<IndexId>> {
    for &id in indexes {
        if context.catalog_index(db, id)?.is_primary_key() {
            return Ok(Some(id));
        }
    }
    Ok(None)
}

pub(crate) fn table_column_to_index(index: &Index, column: IndexedColumn) -> Option<usize> {
    index.columns.iter().position(|&entry| entry == column)
}

/// Translate a stored rowid-table column number, skipping virtual columns.
pub(crate) fn storage_column_to_table(columns: &[Column], column: usize) -> DbResult<usize> {
    columns
        .iter()
        .enumerate()
        .filter(|(_, column)| !column.flags.contains(ColumnFlags::VIRTUAL))
        .nth(column)
        .map(|(index, _)| index)
        .ok_or_else(|| internal("invalid storage column"))
}

pub(crate) fn table_column_to_storage(table: &Table, column: i16) -> DbResult<i16> {
    if column < 0 {
        return Ok(column);
    }
    let pos = column as usize;
    let current = table
        .columns
        .get(pos)
        .ok_or_else(|| internal("invalid table column"))?;
    if !table.flags.contains(TableFlags::HAS_VIRTUAL) {
        return Ok(column);
    }
    let stored_before = table.columns[..pos]
        .iter()
        .filter(|column| !column.flags.contains(ColumnFlags::VIRTUAL))
        .count();
    let index = if current.flags.contains(ColumnFlags::VIRTUAL) {
        usize::from(table.non_virtual_columns) + pos - stored_before
    } else {
        stored_before
    };
    i16::try_from(index).map_err(|_| internal("storage column out of range"))
}

fn lock_table(
    locks: &mut Vec<TableLock>,
    db: DbId,
    root_page: u32,
    write: bool,
    name: &[u8],
) -> DbResult<()> {
    if let Some(existing) = locks
        .iter_mut()
        .find(|l| (l.db, l.root_page) == (db, root_page))
    {
        existing.write |= write;
    } else {
        let name = copy_bytes(name)
            .and_then(|name| {
                locks.try_reserve(1)?;
                Ok(name)
            })
            .inspect_err(|_| *locks = Vec::new())?;
        locks.push(TableLock {
            db,
            root_page,
            write,
            name,
        });
    }
    Ok(())
}

pub(crate) fn table_lock(
    context: &mut Context<'_, '_, '_>,
    db: DbId,
    root_page: u32,
    write: bool,
    name: &[u8],
) -> DbResult<()> {
    if db == DbId::TEMP || !context.catalog_schema(db)?.shared_cache {
        return Ok(());
    }
    context
        .with_parse(|parse| lock_table(&mut parse.table_locks, db, root_page, write, name))
        .inspect_err(|error| {
            if error.code == ResultCode::NOMEM {
                if let Some(memory) = context.connection_memory() {
                    memory.oom_fault();
                }
            }
        })
}

fn code_table_locks(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    let mut locks = context.with_parse(|parse| Ok(mem::take(&mut parse.table_locks)))?;
    // Other lowering paths can queue directly on the parse, including detached trigger drafts.
    let mut kept = 0;
    for i in 0..locks.len() {
        let lock = &locks[i];
        if lock.db == DbId::TEMP || !context.catalog_schema(lock.db)?.shared_cache {
            continue;
        }
        let (key, write) = ((lock.db, lock.root_page), lock.write);
        if let Some(existing) = locks[..kept]
            .iter_mut()
            .find(|l| (l.db, l.root_page) == key)
        {
            existing.write |= write;
        } else {
            locks.swap(kept, i);
            kept += 1;
        }
    }
    locks.truncate(kept);
    context.with_vdbe(|vdbe| {
        let code = vdbe.code();
        for lock in locks {
            code.uses_btree(lock.db, true);
            code.emit(vm::Instruction {
                opcode: Opcode::TableLock,
                p1: Database(lock.db),
                p2: Int(lock.root_page as i32),
                p3: Int(i32::from(lock.write)),
                p4: P4::Bytes(lock.name.into()),
                p5: 0,
            })?;
        }
        Ok(())
    })
}

pub(crate) fn open_schema_table(context: &mut Context<'_, '_, '_>, db: DbId) -> DbResult<()> {
    let shared = context.catalog_schema(db)?.shared_cache;
    table_lock(context, db, SCHEMA_ROOT, true, LEGACY_SCHEMA_TABLE)?;
    context.with_parse(|parse| {
        parse.cursors = parse.cursors.max(1);
        Ok(())
    })?;
    context.with_vdbe(|vdbe| {
        vdbe.code().uses_btree(db, shared);
        Ok(())
    })?;
    emit(
        context,
        Opcode::OpenWrite,
        [Cursor(CursorId(0)), Int(SCHEMA_ROOT as i32), Database(db)],
        P4::Int32(5),
        0,
    )?;
    Ok(())
}

pub(crate) fn force_not_read_only(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    let register = context.alloc_registers(NonZeroU32::MIN)?;
    let shared = context.catalog_schema(DbId::MAIN)?.shared_cache;
    context.with_vdbe(|vdbe| {
        let code = vdbe.code();
        code.uses_btree(DbId::MAIN, shared);
        code.emit(vm::Instruction {
            opcode: Opcode::JournalMode,
            p1: Database(DbId::MAIN),
            p2: Reg(register),
            p3: Int(i32::from(PAGER_JOURNALMODE_QUERY)),
            p4: P4::None,
            p5: 0,
        })?;
        Ok(())
    })
}

fn check_parse_error(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    if context
        .connection_memory()
        .is_some_and(|memory| memory.malloc_failed())
    {
        return Err(DbError::new(ResultCode::NOMEM, "out of memory"));
    }
    context.with_parse(|parse| {
        if let Some(error) = &parse.error {
            Err(error.clone())
        } else if parse.errors != 0 {
            Err(DbError::new(ResultCode::ERROR, "SQL compilation failed"))
        } else {
            Ok(())
        }
    })
}

pub(crate) fn nested_parse(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    format: &[u8],
    arguments: &[PrintfArg<'_>],
) -> Result<(), ParseError> {
    check_parse_error(context)?;
    if context.tail().mode.is_special() {
        return Ok(());
    }
    let maximum = u32::try_from(context.connection().limits[LENGTH_LIMIT])
        .map_err(|_| internal("negative SQL length limit"))?;
    let mut printf = PrintfContext::default();
    let formatted = if let Some(memory) = context.connection_memory() {
        sqlite3_vmprintf_for_connection(memory, maximum, format, arguments, &mut printf).map(Some)
    } else {
        (|| {
            let mut base = Vec::new();
            base.try_reserve_exact(SQLITE_PRINT_BUF_SIZE)?;
            base.resize(SQLITE_PRINT_BUF_SIZE, 0);
            let mut acc = sqlite3_str_accum_init(Some(base), maximum, SQLITE_PRINTF_INTERNAL);
            sqlite3_str_appendf(&mut acc, format, arguments, &mut printf)?;
            sqlite3_str_finish(Some(acc))
        })()
    };
    let sql = match formatted {
        Ok(sql) => sql,
        Err(error) => {
            context.with_parse(|parse| {
                parse.errors = parse.errors.saturating_add(1);
                parse.error = Some(error.clone());
                Ok(())
            })?;
            return Err(error.into());
        }
    };
    context.compile_nested(sql.as_deref().unwrap_or_default(), actions)
}

fn returning_layout(
    context: &mut Context<'_, '_, '_>,
) -> DbResult<Option<(CursorId, Register, i32)>> {
    let returning = context.with_parse(|parse| {
        Ok(parse.returning.as_ref().and_then(|ret| {
            (ret.cursor.is_some() || ret.first_register.is_some())
                .then_some((ret.cursor, ret.first_register))
        }))
    })?;
    let Some((cursor, start)) = returning else {
        return Ok(None);
    };
    let columns = context.with_vdbe(|vdbe| Ok(vdbe.code().layout.result_columns))?;
    if columns == 0 {
        return Ok(None);
    }
    let cursor = cursor.ok_or_else(|| internal("RETURNING buffer cursor was not allocated"))?;
    let start = start.ok_or_else(|| internal("RETURNING buffer registers were not allocated"))?;
    let columns = i32::try_from(columns).map_err(|_| internal("too many RETURNING columns"))?;
    Ok(Some((cursor, start, columns)))
}

fn drain_returning(
    context: &mut Context<'_, '_, '_>,
    cursor: CursorId,
    start: Register,
    columns: i32,
) -> DbResult<()> {
    context.with_vdbe(|vdbe| {
        let code = vdbe.code();
        code.emit_op0(Opcode::FkCheck)?;
        let rewind = code.emit(vm::Instruction {
            p1: Cursor(cursor),
            ..vm::Instruction::new(Opcode::Rewind, 0, 0, 0)
        })?;
        let first = code.next_pc();
        for column in 0..columns {
            let register = start
                .0
                .checked_add(column as u32)
                .ok_or_else(|| internal("RETURNING register out of range"))?;
            code.emit(vm::Instruction {
                p1: Cursor(cursor),
                p2: Int(column),
                p3: Reg(Register(register)),
                ..vm::Instruction::new(Opcode::Column, 0, 0, 0)
            })?;
        }
        code.emit(vm::Instruction {
            p1: Reg(start),
            p2: Int(columns),
            ..vm::Instruction::new(Opcode::ResultRow, 0, 0, 0)
        })?;
        code.emit(vm::Instruction {
            p1: Cursor(cursor),
            p2: Address(first),
            ..vm::Instruction::new(Opcode::Next, 0, 0, 0)
        })?;
        code.jump_here(rewind)
    })
}

/// Emit the outer FINISH_STATEMENT epilogue. The dispatch spine packages the
/// completed draft after the parser has returned the tail and binding names.
pub(crate) fn finish_coding(
    context: &mut Context<'_, '_, '_>,
    expressions: &mut dyn ExprEmitServices,
) -> DbResult<()> {
    if context.is_nested() || context.active_trigger_id().is_some() {
        return Ok(());
    }
    check_parse_error(context)?;
    let loading = context.connection().schema_load.busy != SchemaLoadState::Idle;
    if loading && !context.has_vdbe_draft()? {
        return Ok(());
    }
    let returning = returning_layout(context)?;
    if let Some((cursor, first, columns)) = returning {
        drain_returning(context, cursor, first, columns)?;
    }
    context.with_vdbe(|vdbe| {
        vdbe.code().emit_op0(Opcode::Halt)?;
        vdbe.code().jump_here(Pc(0))
    })?;

    let (used, write) = context.with_parse(|parse| Ok((parse.cookie_mask, parse.write_mask)))?;
    for db in attached_slots(context.connection().databases.len())?.filter(|&db| used.test(db)) {
        let catalog = context.catalog_schema(db)?;
        let (cookie, generation, shared) = (
            catalog.schema.cookie,
            catalog.schema.generation,
            catalog.shared_cache,
        );
        context.with_vdbe(|vdbe| {
            vdbe.code().uses_btree(db, shared);
            Ok(())
        })?;
        emit(
            context,
            Opcode::Transaction,
            [Database(db), Int(i32::from(write.test(db))), Int(cookie)],
            P4::Int32(generation as i32),
            u16::from(!loading),
        )?;
    }

    for table in mem::take(&mut context.tail().virtual_table_locks) {
        let owner = context.edit_parse(|_, host| Ok(host.table(table)?.schema))?;
        let db = database_for_schema(context.connection().databases, owner)?;
        // DML connects the instance before registering a write.
        let instance = context.connect_vtab(db, table)?;
        emit(
            context,
            Opcode::VBegin,
            [ZERO; 3],
            P4::VirtualTable(instance),
            0,
        )?;
    }
    code_table_locks(context)?;
    sqlite3_autoincrement_begin(context)?;
    context.with_parse(|parse| {
        parse.ok_const_factor = false;
        Ok(())
    })?;
    ExprEmitter::new(context, expressions).emit_initializers()?;
    if let Some((cursor, _, columns)) = returning {
        op(
            context,
            Opcode::OpenEphemeral,
            [Cursor(cursor), Int(columns), ZERO],
        )?;
    }
    context.with_vdbe(|vdbe| vdbe.code().emit_goto(Address(Pc(1))).map(|_| ()))
}

/// Engine-owned slots and statement state, under connection admission.
pub trait SchemaResetHost: VmSchemaUsage {
    fn databases(&self) -> &[Db];
    fn databases_mut(&mut self) -> &mut Vec<Db>;
    fn db_flags_mut(&mut self) -> &mut DbFlags;
    fn schema_flags_mut(&mut self, schema: SchemaId) -> Option<&mut SchemaFlags>;
    fn has_schema_lock(&self) -> bool;
    fn set_pending_schema_reset(&mut self, pending: bool);
    fn with_all_btrees<T>(&mut self, reset: impl FnOnce(&mut Self) -> DbResult<T>) -> DbResult<T>;
    fn expire_using_schema(&mut self, db: DbId, excluding: Option<StatementId>);
    /// Expire statements now, rather than marking running statements for deferred expiration.
    fn expire_all_statements(&mut self);
    /// Release schema objects and clear LOADED and RESET_WANTED.
    fn clear_schema(&mut self, schema: SchemaId);
    fn unlock_pending_vtabs(&mut self);
}

pub fn collapse_database_array(databases: &mut Vec<Db>) {
    let mut slot = 0;
    databases.retain(|db| {
        let keep = slot < 2 || db.btree.is_some();
        slot += 1;
        keep
    });
}

pub fn commit_internal_changes(flags: &mut DbFlags) {
    flags.remove(DbFlags::SCHEMA_CHANGE);
}

pub fn reset_one_schema(
    host: &mut impl SchemaResetHost,
    database: Option<DbId>,
    excluding: Option<StatementId>,
) -> DbResult<()> {
    if let Some(database) = database {
        for db in [database, DbId::TEMP] {
            let schema = host
                .databases()
                .get(db.index())
                .ok_or_else(|| internal("invalid schema reset slot"))?
                .schema;
            host.schema_flags_mut(schema)
                .ok_or_else(|| internal("missing schema to reset"))?
                .insert(SchemaFlags::RESET_WANTED);
        }
        host.db_flags_mut().remove(DbFlags::SCHEMA_KNOWN_OK);
        host.set_pending_schema_reset(true);
    }
    if host.has_schema_lock() {
        return Ok(());
    }
    let mut in_use = DbMask::default();
    host.schema_in_use(excluding, &mut in_use);
    host.set_pending_schema_reset(false);
    for db in attached_slots(host.databases().len())? {
        let schema = host.databases()[db.index()].schema;
        if !host
            .schema_flags_mut(schema)
            .is_some_and(|f| f.contains(SchemaFlags::RESET_WANTED))
        {
            continue;
        }
        if in_use.test(db) {
            host.set_pending_schema_reset(true);
        } else {
            host.expire_using_schema(db, excluding);
            host.clear_schema(schema);
            host.db_flags_mut().remove(DbFlags::SCHEMA_KNOWN_OK);
        }
    }
    Ok(())
}

pub fn reset_all_schemas_of_connection(host: &mut impl SchemaResetHost) -> DbResult<()> {
    host.with_all_btrees(|host| {
        for db in attached_slots(host.databases().len())? {
            let schema = host.databases()[db.index()].schema;
            let locked = host.has_schema_lock();
            if let Some(flags) = host.schema_flags_mut(schema) {
                if locked {
                    flags.insert(SchemaFlags::RESET_WANTED);
                } else {
                    host.clear_schema(schema);
                }
            }
        }
        host.expire_all_statements();
        host.db_flags_mut()
            .remove(DbFlags::SCHEMA_CHANGE.union(DbFlags::SCHEMA_KNOWN_OK));
        host.unlock_pending_vtabs();
        Ok(())
    })?;
    if !host.has_schema_lock() {
        collapse_database_array(host.databases_mut());
    }
    Ok(())
}

/// The owning catalog supplies stable object slots. A release need not be the
/// last reference; only the last release transfers the descriptor for teardown.
pub trait SchemaObjects {
    fn release_table(&mut self, table: TableId) -> DbResult<Option<Table>>;
    fn table_mut(&mut self, table: TableId) -> DbResult<&mut Table>;
    /// Take the descriptor and release any statistics owned separately by the catalog.
    fn take_index(&mut self, index: IndexId) -> DbResult<Index>;
    /// Remove the outgoing keys from the parent-name index and release their cached actions.
    fn unlink_foreign_keys(&mut self, schema: &mut Schema, table: TableId, keys: &[FKey]);
    fn clear_vtab(&mut self, table: TableId);
    fn reset_views(&mut self, schema: &mut Schema);
}

pub fn free_index(objects: &mut impl SchemaObjects, index: IndexId) -> DbResult<()> {
    drop(objects.take_index(index)?);
    Ok(())
}

pub fn unlink_and_delete_index(
    schema: &mut Schema,
    objects: &mut impl SchemaObjects,
    name: Box<[u8]>,
    flags: &mut DbFlags,
) -> DbResult<()> {
    if let Some(id) = schema
        .indexes
        .insert(name, None)
        .map_err(|(error, _)| error)?
    {
        let index = objects.take_index(id)?;
        objects
            .table_mut(index.table)?
            .indexes
            .retain(|&entry| entry != id);
        drop(index);
    }
    flags.insert(DbFlags::SCHEMA_CHANGE);
    Ok(())
}

fn delete_table_object(
    schema: &mut Schema,
    objects: &mut impl SchemaObjects,
    id: TableId,
    mut table: Table,
) -> DbResult<()> {
    for index in mem::take(&mut table.indexes) {
        if table.is_virtual() {
            free_index(objects, index)?;
        } else {
            let index = objects.take_index(index)?;
            schema
                .indexes
                .insert(index.name, None)
                .map_err(|(error, _)| error)?;
        }
    }
    match &table.kind {
        TableKind::Ordinary { foreign_keys, .. } => {
            objects.unlink_foreign_keys(schema, id, foreign_keys)
        }
        TableKind::Virtual { .. } => objects.clear_vtab(id),
        TableKind::View { .. } => {}
    }
    delete_column_names(&mut table);
    Ok(())
}

pub fn delete_table(
    schema: &mut Schema,
    objects: &mut impl SchemaObjects,
    table: Option<TableId>,
) -> DbResult<()> {
    if let Some(id) = table {
        if let Some(table) = objects.release_table(id)? {
            delete_table_object(schema, objects, id, table)?;
        }
    }
    Ok(())
}

pub use delete_table as delete_table_generic;

pub fn unlink_and_delete_table(
    schema: &mut Schema,
    objects: &mut impl SchemaObjects,
    name: Box<[u8]>,
    flags: &mut DbFlags,
) -> DbResult<()> {
    let table = schema
        .tables
        .insert(name, None)
        .map_err(|(error, _)| error)?;
    delete_table_generic(schema, objects, table)?;
    objects.reset_views(schema);
    flags.insert(DbFlags::SCHEMA_CHANGE);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{
        Affinity, AuthorizerRequest, BtreeId, CollationHost, ConnectionView, DiagnosticHost,
        Encoding, FunctionResolution, IndexKind, IndexSample, SchemaInitInfo, SqlHost, Trigger,
        TriggerId, VirtualTableId,
    };
    use core::vdbemem::Mem;
    use syntax::parse::part_01::{Minor, Reduction, Rule, StackEntry};

    use crate::build::indexes::allocate_index_object;
    use crate::build::tables::add_returning;
    use crate::delete::tests::{column, Host as DmlHost, Services};
    use crate::host::{CatalogSchema, CompileHost, SchemaObject, VtabPlan, VtabPlanRequest};
    use crate::spine::CompileState;

    const ATTACHED: DbId = DbId::new(2).unwrap();
    const MAIN_TABLE: TableId = TableId(10);
    const TEMP_TABLE: TableId = TableId(11);
    const VIRTUAL: TableId = TableId(12);
    const INSTANCE: VirtualTableId = VirtualTableId(20);

    fn slot(name: &[u8], id: u32, open: bool) -> Db {
        Db {
            schema_name: name.into(),
            btree: open.then_some(BtreeId(id)),
            safety_level: 0,
            explicit_synchronous: false,
            schema: SchemaId(id),
        }
    }

    struct Host {
        common: DmlHost,
        databases: Vec<Db>,
        schemas: [Schema; 3],
        table: Table,
        init: SchemaInitInfo,
        row: Option<crate::build::SchemaLoadRow<'static>>,
        schema_reads: usize,
        eponymous_requests: usize,
        authorizations: Vec<Box<[u8]>>,
    }

    impl Host {
        fn new() -> Self {
            let mut table = DmlHost::new().parent;
            table.kind = TableKind::Virtual { arguments: vec![] };
            table.schema = SchemaId(0);
            Self {
                common: DmlHost::new(),
                databases: vec![
                    slot(b"renamed", 0, true),
                    slot(b"temp", 1, false),
                    slot(b"aux", 2, true),
                ],
                schemas: std::array::from_fn(|i| Schema {
                    cookie: (100 + i) as i32,
                    generation: u32::MAX - i as u32,
                    ..Schema::default()
                }),
                table,
                init: SchemaInitInfo::default(),
                row: None,
                schema_reads: 0,
                eponymous_requests: 0,
                authorizations: Vec::new(),
            }
        }

        fn table_name(&mut self, db: DbId, name: &[u8], table: TableId) {
            self.schemas[db.index()]
                .tables
                .insert(name.into(), Some(table))
                .unwrap();
        }
    }

    impl CompileHost for Host {
        fn connection(&self) -> ConnectionView<'_> {
            ConnectionView {
                databases: &self.databases,
                schema_load: &self.init,
                ..self.common.connection()
            }
        }
        fn schema(&self, db: DbId) -> DbResult<CatalogSchema<'_>> {
            Ok(CatalogSchema {
                id: self.databases[db.index()].schema,
                schema: &self.schemas[db.index()],
                shared_cache: db == DbId::MAIN,
            })
        }
        fn read_schema(&mut self, _: &mut core::sqliteint::Parse<'_>) -> DbResult<()> {
            self.schema_reads += 1;
            Ok(())
        }
        fn table(&self, id: TableId) -> DbResult<&Table> {
            assert_eq!(id, VIRTUAL);
            Ok(&self.table)
        }
        fn locate_eponymous_table(&mut self, name: &[u8]) -> DbResult<Option<(DbId, TableId)>> {
            self.eponymous_requests += 1;
            Ok((name == b"pragma_test").then_some((DbId::MAIN, VIRTUAL)))
        }
        fn connect_vtab(
            &mut self,
            _: &mut core::sqliteint::Parse<'_>,
            id: TableId,
        ) -> DbResult<VirtualTableId> {
            assert_eq!(id, VIRTUAL);
            Ok(INSTANCE)
        }
        fn schema_load_row(&self) -> DbResult<crate::build::SchemaLoadRow<'_>> {
            Ok(self.row.expect("test schema row"))
        }
        fn authorize(&mut self, req: AuthorizerRequest<'_>) -> DbResult<AuthorizerDecision> {
            assert_eq!(req.action, SQLITE_FUNCTION);
            assert_eq!(req.detail1, None);
            let name = req.detail2.expect("function name");
            self.authorizations.push(name.into());
            Ok(if name == b"deny" {
                AuthorizerDecision::Ignore
            } else {
                AuthorizerDecision::Allow
            })
        }
        fn index(&self, id: IndexId) -> DbResult<&Index> {
            self.common.index(id)
        }
        fn trigger(&self, id: TriggerId) -> DbResult<&Trigger> {
            self.common.trigger(id)
        }
        fn index_samples(&self, id: IndexId) -> DbResult<&[IndexSample]> {
            self.common.index_samples(id)
        }
        fn install_schema_object(&mut self, db: DbId, object: SchemaObject) -> DbResult<()> {
            self.common.install_schema_object(db, object)
        }
        fn retained_binding(
            &self,
            stmt: StatementId,
            parameter: NonZeroU32,
        ) -> DbResult<Option<&Mem<'_>>> {
            self.common.retained_binding(stmt, parameter)
        }
        fn find_function(
            &self,
            name: &[u8],
            arity: i16,
            encoding: Encoding,
            prefer_builtin: bool,
        ) -> FunctionResolution<'_> {
            self.common
                .find_function(name, arity, encoding, prefer_builtin)
        }
        fn collations(&mut self) -> &mut dyn CollationHost {
            self.common.collations()
        }
        fn diagnostics(&mut self) -> &mut dyn DiagnosticHost {
            self.common.diagnostics()
        }
        fn best_index(
            &mut self,
            id: VirtualTableId,
            plan: VtabPlanRequest<'_>,
        ) -> DbResult<VtabPlan> {
            self.common.best_index(id, plan)
        }
        fn open_temp_database(&mut self, _: &mut core::sqliteint::Parse<'_>) -> DbResult<()> {
            self.databases[1].btree = Some(BtreeId(1));
            Ok(())
        }
        fn set_text_encoding(&mut self, encoding: Encoding) -> DbResult<()> {
            self.common.set_text_encoding(encoding)
        }
        fn set_connection_flags(
            &mut self,
            set: ConnectionFlags,
            clear: ConnectionFlags,
        ) -> DbResult<()> {
            self.common.set_connection_flags(set, clear)
        }
        fn sql_host(&mut self) -> &mut dyn SqlHost {
            self.common.sql_host()
        }
    }

    fn scoped(
        host: &mut Host,
        prep_flags: PrepareFlags,
        test: impl FnOnce(&mut Context<'_, '_, '_>),
    ) {
        let mut parse = core::sqliteint::Parse {
            prep_flags: prep_flags.0 as u8,
            ..Default::default()
        };
        let mut state = CompileState::new(host, &mut parse, 500);
        test(&mut CompileContext::new(
            &mut state,
            Default::default(),
            Default::default(),
            0,
        ));
    }

    #[test]
    fn table_and_index_names_obey_qualified_and_unqualified_search_rules() {
        let mut host = Host::new();
        host.table_name(DbId::MAIN, b"t", MAIN_TABLE);
        host.table_name(DbId::TEMP, b"T", TEMP_TABLE);
        host.table_name(DbId::MAIN, LEGACY_SCHEMA_TABLE, TableId(20));
        host.table_name(DbId::TEMP, LEGACY_TEMP_SCHEMA_TABLE, TableId(21));
        host.table_name(ATTACHED, b"SQLITE_SCHEMA", TableId(22));
        host.schemas[0]
            .indexes
            .insert(b"i".as_slice().into(), Some(IndexId(1)))
            .unwrap();
        host.schemas[1]
            .indexes
            .insert(b"i".as_slice().into(), Some(IndexId(2)))
            .unwrap();
        scoped(&mut host, PrepareFlags::default(), |context| {
            assert_eq!(
                find_table(context, b"t", None).unwrap(),
                Some((DbId::TEMP, TEMP_TABLE))
            );
            assert_eq!(
                find_table(context, b"T", Some(b"MAIN")).unwrap(),
                Some((DbId::MAIN, MAIN_TABLE))
            );
            assert_eq!(
                find_table(context, b"sqlite_schema", None).unwrap(),
                Some((ATTACHED, TableId(22)))
            );
            assert_eq!(
                find_table(context, b"SQLITE_SCHEMA", Some(b"renamed")).unwrap(),
                Some((DbId::MAIN, TableId(20)))
            );
            assert_eq!(
                find_table(context, b"sqlite_master", Some(b"temp")).unwrap(),
                Some((DbId::TEMP, TableId(21)))
            );
            assert_eq!(
                find_index(context, b"I", None).unwrap(),
                Some((DbId::TEMP, IndexId(2)))
            );
            assert_eq!(
                find_index(context, b"I", Some(b"MAIN")).unwrap(),
                Some((DbId::MAIN, IndexId(1)))
            );
            let fixed = SrcItem {
                name: Some(b"t".as_slice().into()),
                binding: SourceBinding::FixedSchema(SchemaId(0)),
                ..SrcItem::default()
            };
            assert_eq!(
                locate_table_item(context, LocateFlags::default(), &fixed).unwrap(),
                Some((DbId::MAIN, MAIN_TABLE))
            );
        });
        assert_eq!(host.schema_reads, 1);
        assert_eq!(
            preferred_table_name(b"SQLITE_TEMP_MASTER"),
            b"sqlite_temp_schema"
        );
    }

    #[test]
    fn locate_distinguishes_misses_disabled_virtual_tables_and_eponymous_tables() {
        let mut host = Host::new();
        host.table_name(DbId::MAIN, b"vt", VIRTUAL);
        scoped(&mut host, PrepareFlags::NO_VTAB, |context| {
            assert!(
                locate_table(context, LocateFlags::NO_ERROR, b"absent", None)
                    .unwrap()
                    .is_none()
            );
            let error =
                locate_table(context, LocateFlags::NO_ERROR, b"vt", Some(b"main")).unwrap_err();
            assert_eq!(error.message_bytes(), b"no such table: main.vt");
            assert!(!context.with_parse(|p| Ok(p.check_schema)).unwrap());
        });
        assert_eq!(host.eponymous_requests, 0);
        scoped(&mut host, PrepareFlags::default(), |context| {
            assert_eq!(
                locate_table(
                    context,
                    LocateFlags::default(),
                    b"pragma_test",
                    Some(b"aux")
                )
                .unwrap(),
                Some((DbId::MAIN, VIRTUAL))
            );
            let error = locate_table(context, LocateFlags::VIEW, b"absent", None).unwrap_err();
            assert_eq!(error.message_bytes(), b"no such view: absent");
            assert!(context.with_parse(|p| Ok(p.check_schema)).unwrap());
        });
        assert_eq!(host.eponymous_requests, 2);
    }

    #[test]
    fn names_preserve_token_bytes_and_validate_the_stored_schema_row() {
        let mut host = Host::new();
        let object = Token {
            bytes: b"\"quo\"\"ted\xff\"",
            offset: 10,
        };
        let db = Token {
            bytes: b"[mAiN]",
            offset: 3,
        };
        assert_eq!(
            name_from_token(Some(object)).unwrap().as_deref(),
            Some(b"quo\"ted\xff".as_slice())
        );
        assert_eq!(name_from_token(None).unwrap(), None);
        scoped(&mut host, PrepareFlags::default(), |context| {
            assert_eq!(
                two_part_name(context, db, Some(object)).unwrap(),
                (DbId::MAIN, object)
            );
            let unknown = Token {
                bytes: b"'missing'",
                offset: 3,
            };
            let error = two_part_name(context, unknown, Some(object)).unwrap_err();
            assert_eq!(error.error.message_bytes(), b"unknown database 'missing'");
            assert_eq!(error.span, Some(3..12));
        });
        scoped(&mut host, PrepareFlags::default(), |context| {
            let error =
                check_object_name(context, DbId::MAIN, b"SQlite_foo", b"table", b"SQlite_foo")
                    .unwrap_err();
            assert_eq!(
                error.message_bytes(),
                b"object name reserved for internal use: SQlite_foo"
            );
        });
        host.init.busy = SchemaLoadState::Loading;
        host.init.db = Some(ATTACHED);
        host.row = Some(crate::build::SchemaLoadRow {
            object_type: Some(b"INDEX"),
            name: Some(b"i"),
            table_name: Some(b"t"),
        });
        scoped(&mut host, PrepareFlags::default(), |context| {
            assert_eq!(
                two_part_name(context, object, None).unwrap(),
                (ATTACHED, object)
            );
            check_object_name(context, ATTACHED, b"I", b"index", b"T").unwrap();
            let error = check_object_name(context, ATTACHED, b"I", b"index", b"other").unwrap_err();
            assert_eq!(
                (error.code, error.message_bytes()),
                (ResultCode::ERROR, b"".as_slice())
            );
        });
        assert!(writable_schema(ConnectionFlags::WRITE_SCHEMA));
        assert!(!writable_schema(
            ConnectionFlags::WRITE_SCHEMA.union(ConnectionFlags::DEFENSIVE)
        ));
    }

    #[test]
    fn columns_partition_storage_and_authorize_expression_functions_in_order() {
        use core::sqliteint::ExprOrigin;
        use syntax::parse::{TK_INTEGER, TK_PLUS};

        let mut table = DmlHost::new().parent;
        table.columns = (0..5).map(|_| column(b"k", Affinity::Integer)).collect();
        table.columns[0].flags.insert(ColumnFlags::VIRTUAL);
        table.columns[2].flags.insert(ColumnFlags::STORED);
        table.columns[3].flags.insert(ColumnFlags::VIRTUAL);
        table.flags.insert(TableFlags::HAS_VIRTUAL);
        table.non_virtual_columns = 3;
        assert_eq!(
            (0..5)
                .map(|i| table_column_to_storage(&table, i).unwrap())
                .collect::<Vec<_>>(),
            [3, 0, 1, 4, 2]
        );
        assert_eq!(
            (0..3)
                .map(|i| storage_column_to_table(&table.columns, i).unwrap())
                .collect::<Vec<_>>(),
            [1, 2, 4]
        );
        assert_eq!(table_column_to_storage(&table, -1), Ok(-1));
        assert!(storage_column_to_table(&table.columns, 3).is_err());

        let mut index = allocate_index_object(3).unwrap();
        index.columns = vec![
            IndexedColumn::Column(2),
            IndexedColumn::Rowid,
            IndexedColumn::Column(2),
        ];
        assert_eq!(
            table_column_to_index(&index, IndexedColumn::Column(2)),
            Some(0)
        );
        assert_eq!(table_column_to_index(&index, IndexedColumn::Rowid), Some(1));

        let function = |name: &[u8]| {
            let mut expr = Expr::new(ExprOp::Token(TK_FUNCTION), ExprOrigin::Offset(0));
            expr.literal = ExprLiteral::Token(name.into());
            expr
        };
        let original = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
        column_set_expr(&mut table, 0, original).unwrap();
        column_set_expr(&mut table, 1, function(b"not_used")).unwrap();
        let mut expression = function(b"outer");
        let mut inside = Expr::new(ExprOp::Token(TK_PLUS), ExprOrigin::Offset(0));
        inside.left = Some(Box::new(function(b"deny")));
        inside.right = Some(Box::new(function(b"skipped")));
        let mut args = ExprList::default();
        expr_list_append(&mut args, inside).unwrap();
        expression.arguments = ExprArguments::List(args);
        column_set_expr(&mut table, 0, expression).unwrap();
        assert_eq!(table.columns[0].default_index, NonZeroU16::new(1));
        assert_eq!(table.columns[1].default_index, NonZeroU16::new(2));
        let mut host = Host::new();
        scoped(&mut host, PrepareFlags::default(), |context| {
            let expr = column_expr(&table, &table.columns[0]).unwrap();
            let error = authorize_default_functions(context, expr).unwrap_err();
            assert_eq!(
                error.message_bytes(),
                b"not authorized to use function: deny"
            );
        });
        assert_eq!(
            host.authorizations
                .iter()
                .map(|name| name.as_ref())
                .collect::<Vec<_>>(),
            [b"outer".as_slice(), b"deny"]
        );
        column_set_coll(&mut table.columns[0], b"binary".as_slice().into());
        column_set_coll(&mut table.columns[0], b"NoCase".as_slice().into());
        assert_eq!(
            table.columns[0].collation.as_deref(),
            Some(b"NoCase".as_slice())
        );
        delete_column_names(&mut table);
        assert!(table.columns.is_empty());
        assert!(
            matches!(table.kind, TableKind::Ordinary { defaults, .. } if defaults.0.is_empty())
        );
    }

    #[test]
    fn column_expression_rejects_a_dangling_default_slot() {
        use core::sqliteint::ExprOrigin;
        use syntax::parse::TK_INTEGER;

        let mut table = DmlHost::new().parent;
        let mut field = column(b"k", Affinity::Integer);
        field.default_index = NonZeroU16::new(1);
        table.columns.push(field);
        let expression = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
        let error = column_set_expr(&mut table, 0, expression).unwrap_err();
        assert_eq!(error.code, ResultCode::INTERNAL);
        assert_eq!(error.message_bytes(), b"missing column expression");
        assert!(column_expr(&table, &table.columns[0]).is_none());
    }

    #[test]
    fn finish_orders_transactions_vtabs_locks_and_the_returning_buffer() {
        use core::sqliteint::ExprOrigin;
        use syntax::parse::TK_INTEGER;

        let mut host = Host::new();
        let mut parse = core::sqliteint::Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 500);
        let mut context =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        context.code_verify_schema(ATTACHED).unwrap();
        context.begin_write_operation(DbId::MAIN, true).unwrap();
        context.register_vtab_write(DbId::MAIN, VIRTUAL).unwrap();
        open_schema_table(&mut context, DbId::MAIN).unwrap();
        table_lock(&mut context, DbId::MAIN, 9, false, b"first").unwrap();
        table_lock(&mut context, DbId::MAIN, 9, true, b"renamed").unwrap();
        table_lock(&mut context, DbId::TEMP, 10, true, b"no-temp-lock").unwrap();
        table_lock(&mut context, ATTACHED, 10, true, b"not-shared").unwrap();
        add_returning(&mut context, ExprList::default()).unwrap();
        context.with_vdbe(|vdbe| vdbe.set_num_columns(2)).unwrap();
        assert!(returning_layout(&mut context).unwrap().is_none());
        let cursor = context.alloc_cursors(NonZeroU32::MIN).unwrap();
        let register = context
            .alloc_registers(NonZeroU32::new(2).unwrap())
            .unwrap();
        context
            .with_parse(|parse| {
                let returning = parse.returning.as_mut().unwrap();
                returning.cursor = Some(cursor);
                returning.first_register = Some(register);
                Ok(())
            })
            .unwrap();
        let mut services = Services::default();
        let mut literal = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
        literal.literal = ExprLiteral::Integer(42);
        let constant = ExprEmitter::new(&mut context, &mut services)
            .expr_code_run_just_once(&literal, None)
            .unwrap();
        finish_coding(&mut context, &mut services).unwrap();
        let tail = context.into_tail();
        let code = state
            .finish(b"test", tail, false, false, false)
            .unwrap()
            .unwrap();
        let instructions = code.program.instructions();
        assert_eq!(
            instructions.iter().map(|op| op.opcode).collect::<Vec<_>>(),
            [
                Opcode::Init,
                Opcode::OpenWrite,
                Opcode::FkCheck,
                Opcode::Rewind,
                Opcode::Column,
                Opcode::Column,
                Opcode::ResultRow,
                Opcode::Next,
                Opcode::Halt,
                Opcode::Transaction,
                Opcode::Transaction,
                Opcode::VBegin,
                Opcode::TableLock,
                Opcode::TableLock,
                Opcode::Integer,
                Opcode::OpenEphemeral,
                Opcode::Goto
            ]
        );
        assert_eq!(instructions[0].p2, Address(Pc(9)));
        assert_eq!(instructions[3].p2, Address(Pc(8)));
        assert_eq!(instructions[7].p2, Address(Pc(4)));
        assert_eq!(
            (
                instructions[9].p1,
                instructions[9].p2,
                instructions[9].p3,
                instructions[9].p5
            ),
            (Database(DbId::MAIN), Int(1), Int(100), 1)
        );
        assert_eq!(
            (instructions[10].p1, instructions[10].p2),
            (Database(ATTACHED), Int(0))
        );
        assert!(matches!(&instructions[9].p4, P4::Int32(-1)));
        assert!(matches!(&instructions[11].p4, P4::VirtualTable(INSTANCE)));
        assert!(matches!(&instructions[13].p4, P4::Bytes(name) if name.as_ref() == b"first"));
        assert_eq!(instructions[13].p3, Int(1));
        assert_eq!(
            (instructions[14].p1, instructions[14].p2),
            (Int(42), Reg(constant))
        );
        assert_eq!(instructions[16].p2, Address(Pc(1)));
    }

    #[test]
    fn schema_loading_leaves_absent_drafts_absent_but_finalizes_existing_drafts() {
        let mut host = Host::new();
        host.init.busy = SchemaLoadState::Loading;
        host.init.db = Some(DbId::MAIN);
        let mut parse = core::sqliteint::Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, 500);
        let mut context =
            CompileContext::new(&mut state, Default::default(), Default::default(), 0);
        finish_coding(&mut context, &mut Services::default()).unwrap();
        assert_eq!(context.has_vdbe_draft(), Ok(false));
        context.code_verify_schema(DbId::MAIN).unwrap();
        force_not_read_only(&mut context).unwrap();
        finish_coding(&mut context, &mut Services::default()).unwrap();
        let tail = context.into_tail();
        let code = state
            .finish(b"test", tail, false, false, false)
            .unwrap()
            .unwrap();
        assert!(!code.program.read_only());
        assert_eq!(code.program.instructions()[1].opcode, Opcode::JournalMode);
        assert_eq!(
            code.program.instructions()[1].p3,
            Int(i32::from(PAGER_JOURNALMODE_QUERY))
        );
        assert_eq!(code.program.instructions()[3].opcode, Opcode::Transaction);
        assert_eq!(code.program.instructions()[3].p5, 0);
    }

    #[derive(Default)]
    struct Nested {
        finishes: u32,
    }

    impl CompileActions for Nested {
        type Value<'sql> = ();

        fn reduce<'sql>(
            &mut self,
            context: &mut Context<'_, 'sql, '_>,
            reduction: Reduction<'sql>,
            _: &mut [StackEntry<'sql, Self::Value<'sql>>],
        ) -> Result<Minor<'sql, Self::Value<'sql>>, ParseError> {
            if reduction.rule == Rule::FINISH_STATEMENT {
                assert!(context
                    .connection()
                    .db_flags
                    .contains(DbFlags::PREFER_BUILTIN));
                self.finishes += 1;
                finish_coding(context, &mut Services::default())?;
            }
            Ok(Minor::Empty)
        }
    }

    #[test]
    fn generated_sql_inherits_the_draft_and_enforces_the_length_limit() {
        const INLINE_TEXT_LEN: usize = SQLITE_PRINT_BUF_SIZE - b"SELECT '';".len() - 1;
        let mut host = Host::new();
        host.common.limits[LENGTH_LIMIT] = 32;
        scoped(&mut host, PrepareFlags::default(), |context| {
            let mut actions = Nested::default();
            let name = Token {
                bytes: b"outer",
                offset: 0,
            };
            context.tail().name_token = Some(name);
            nested_parse(
                context,
                &mut actions,
                b"SELECT %Q;",
                &[PrintfArg::Text(Some(b"a'b"))],
            )
            .unwrap();
            assert_eq!(actions.finishes, 1);
            assert_eq!(context.tail().name_token, Some(name));
            assert!(!context
                .connection()
                .db_flags
                .contains(DbFlags::PREFER_BUILTIN));
            assert!(!context.has_vdbe_draft().unwrap());
            nested_parse(
                context,
                &mut actions,
                b"SELECT %Q;",
                &[PrintfArg::Text(Some(&[b'a'; INLINE_TEXT_LEN]))],
            )
            .unwrap();
            let error = nested_parse(
                context,
                &mut actions,
                b"SELECT %Q;",
                &[PrintfArg::Text(Some(&[b'a'; INLINE_TEXT_LEN + 1]))],
            )
            .unwrap_err();
            assert_eq!(error.error.code, ResultCode::TOOBIG);
            assert_eq!(
                context
                    .with_parse(|p| Ok(p.error.as_ref().map(|e| e.code)))
                    .unwrap(),
                Some(ResultCode::TOOBIG)
            );
            assert_eq!(actions.finishes, 2);
        });
    }

    struct Resets {
        slots: Vec<Db>,
        flags: DbFlags,
        schemas: [SchemaFlags; 4],
        locked: bool,
        all_btrees: bool,
        pending: bool,
        expires: Vec<(DbId, Option<StatementId>)>,
        events: Vec<&'static str>,
    }

    impl VmSchemaUsage for Resets {
        fn schema_in_use(&self, excluding: Option<StatementId>, out: &mut DbMask) {
            if excluding != Some(StatementId(7)) {
                out.set(ATTACHED);
            }
        }
    }

    impl SchemaResetHost for Resets {
        fn databases(&self) -> &[Db] {
            &self.slots
        }
        fn databases_mut(&mut self) -> &mut Vec<Db> {
            assert!(!self.all_btrees);
            &mut self.slots
        }
        fn db_flags_mut(&mut self) -> &mut DbFlags {
            &mut self.flags
        }
        fn schema_flags_mut(&mut self, schema: SchemaId) -> Option<&mut SchemaFlags> {
            self.schemas.get_mut(schema.0 as usize)
        }
        fn has_schema_lock(&self) -> bool {
            self.locked
        }
        fn set_pending_schema_reset(&mut self, pending: bool) {
            self.pending = pending;
        }
        fn with_all_btrees<T>(
            &mut self,
            reset: impl FnOnce(&mut Self) -> DbResult<T>,
        ) -> DbResult<T> {
            assert!(!self.all_btrees);
            self.all_btrees = true;
            let result = reset(self);
            self.all_btrees = false;
            result
        }
        fn expire_using_schema(&mut self, db: DbId, excluding: Option<StatementId>) {
            assert!(self.schemas[self.slots[db.index()].schema.0 as usize]
                .contains(SchemaFlags::RESET_WANTED));
            self.expires.push((db, excluding));
        }
        fn expire_all_statements(&mut self) {
            assert!(self.all_btrees);
            self.events.push("expire");
        }
        fn clear_schema(&mut self, schema: SchemaId) {
            self.schemas[schema.0 as usize]
                .remove(SchemaFlags::RESET_WANTED.union(SchemaFlags::LOADED));
        }
        fn unlock_pending_vtabs(&mut self) {
            assert!(self.all_btrees);
            self.events.push("unlock");
        }
    }

    #[test]
    fn schema_reset_defers_active_schemas_and_collapses_only_detached_auxiliaries() {
        let mut host = Resets {
            slots: vec![
                slot(b"main", 0, true),
                slot(b"temp", 1, false),
                slot(b"gone", 3, false),
                slot(b"aux", 2, true),
            ],
            flags: DbFlags::SCHEMA_KNOWN_OK.union(DbFlags::SCHEMA_CHANGE),
            schemas: [SchemaFlags::LOADED; 4],
            locked: true,
            all_btrees: false,
            pending: false,
            expires: vec![],
            events: vec![],
        };
        reset_one_schema(&mut host, Some(ATTACHED), None).unwrap();
        assert!(host.pending && host.expires.is_empty());
        assert!(!host.flags.contains(DbFlags::SCHEMA_KNOWN_OK));
        host.locked = false;
        reset_one_schema(&mut host, None, None).unwrap();
        assert!(host.pending);
        assert_eq!(host.expires, [(DbId::TEMP, None)]);
        reset_one_schema(&mut host, None, Some(StatementId(7))).unwrap();
        assert!(!host.pending);
        assert_eq!(host.expires[1], (ATTACHED, Some(StatementId(7))));
        assert!(host.flags.contains(DbFlags::SCHEMA_CHANGE));
        commit_internal_changes(&mut host.flags);
        assert!(!host.flags.contains(DbFlags::SCHEMA_CHANGE));
        host.locked = true;
        reset_all_schemas_of_connection(&mut host).unwrap();
        assert!(host
            .schemas
            .iter()
            .all(|flags| flags.contains(SchemaFlags::RESET_WANTED)));
        assert_eq!(host.slots.len(), 4);
        host.locked = false;
        reset_all_schemas_of_connection(&mut host).unwrap();
        assert_eq!(host.events, ["expire", "unlock", "expire", "unlock"]);
        assert_eq!(
            host.slots.iter().map(|db| db.schema).collect::<Vec<_>>(),
            [SchemaId(0), SchemaId(1), SchemaId(2)]
        );
    }

    #[test]
    fn index_and_table_deletion_respect_catalog_links_and_last_reference() {
        const PK: IndexId = IndexId(0);
        const OTHER: IndexId = IndexId(1);

        struct Objects {
            table: Option<Table>,
            indexes: [Option<Index>; 2],
            retained: bool,
            dropped: Vec<IndexId>,
            views_reset: bool,
            keys_unlinked: bool,
        }

        impl SchemaObjects for Objects {
            fn release_table(&mut self, id: TableId) -> DbResult<Option<Table>> {
                assert_eq!(id, MAIN_TABLE);
                Ok(if mem::take(&mut self.retained) {
                    None
                } else {
                    self.table.take()
                })
            }
            fn table_mut(&mut self, id: TableId) -> DbResult<&mut Table> {
                assert_eq!(id, MAIN_TABLE);
                Ok(self.table.as_mut().unwrap())
            }
            fn take_index(&mut self, id: IndexId) -> DbResult<Index> {
                self.dropped.push(id);
                Ok(self.indexes[id.0 as usize].take().unwrap())
            }
            fn unlink_foreign_keys(&mut self, _: &mut Schema, id: TableId, _: &[FKey]) {
                assert_eq!(id, MAIN_TABLE);
                self.keys_unlinked = true;
            }
            fn clear_vtab(&mut self, _: TableId) {
                panic!("ordinary table has no vtab instance")
            }
            fn reset_views(&mut self, _: &mut Schema) {
                self.views_reset = true;
            }
        }

        let make_index = |name: &[u8], kind| {
            let mut index = allocate_index_object(1).unwrap();
            index.name = name.into();
            index.table = MAIN_TABLE;
            index.kind = kind;
            index
        };
        let mut host = Host::new();
        host.common.index = Some(make_index(b"pk", IndexKind::PrimaryKey));
        scoped(&mut host, PrepareFlags::default(), |context| {
            let id = crate::delete::tests::INDEX;
            assert_eq!(
                primary_key_index(context, DbId::MAIN, &[id]).unwrap(),
                Some(id)
            );
        });

        let mut schema = Schema::default();
        schema
            .tables
            .insert(b"p".as_slice().into(), Some(MAIN_TABLE))
            .unwrap();
        schema
            .indexes
            .insert(b"pk".as_slice().into(), Some(PK))
            .unwrap();
        schema
            .indexes
            .insert(b"other".as_slice().into(), Some(OTHER))
            .unwrap();
        let mut table = host.common.parent;
        table.indexes = vec![PK, OTHER];
        let mut objects = Objects {
            table: Some(table),
            indexes: [
                host.common.index,
                Some(make_index(b"other", IndexKind::Application)),
            ],
            retained: true,
            dropped: Vec::new(),
            views_reset: false,
            keys_unlinked: false,
        };
        let mut flags = DbFlags::default();
        unlink_and_delete_index(
            &mut schema,
            &mut objects,
            b"OTHER".as_slice().into(),
            &mut flags,
        )
        .unwrap();
        assert_eq!(objects.table.as_ref().unwrap().indexes, [PK]);
        assert!(schema.indexes.find(b"other").is_none());
        assert!(flags.contains(DbFlags::SCHEMA_CHANGE));
        unlink_and_delete_table(
            &mut schema,
            &mut objects,
            b"P".as_slice().into(),
            &mut flags,
        )
        .unwrap();
        assert!(objects.views_reset);
        assert!(schema.tables.find(b"p").is_none());
        assert_eq!(schema.indexes.find(b"pk"), Some(&PK));
        assert!(!objects.keys_unlinked);
        delete_table(&mut schema, &mut objects, Some(MAIN_TABLE)).unwrap();
        assert!(objects.table.is_none());
        assert!(schema.indexes.find(b"pk").is_none());
        assert_eq!(objects.dropped, [OTHER, PK]);
        assert!(objects.keys_unlinked);
    }
}
