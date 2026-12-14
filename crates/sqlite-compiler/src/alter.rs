//! ALTER TABLE lowering and the internal scalars that edit stored DDL.

use std::{mem, num::NonZeroU32, ops::Range, sync::Arc};

use core::printf::{sqlite3_mprintf, PrintfArg, PrintfContext};
use core::sqliteint::{
    Affinity, AuthorizerDecision, BuiltinFunction, ColumnFlags, ColumnType, ConflictAction,
    ConnectionFlags, DbError, DbId, DbResult, Encoding, Expr, ExprArguments, ExprDetail, ExprFlags,
    ExprList, ExprListItem, ExprNameKind, ExprOp, FrameBound, FuncDef,
    FuncDefHash, FunctionImplementation, FunctionValue, IdList, IdListId, IndexedColumn,
    LocateFlags, NameContext, NameContextId, NameContextUse, NameFlags, OnOrUsing, Parse,
    ParseMode, PrepareFlags, RenameTarget, RenameTokens, ResolverScopes, ResultCode, Select,
    SelectFlags, SourceArguments, SourceBinding, SqlHost, SrcItem, SrcList,
    StepOutcome, Table, TableFlags, TableId, TableKind, Token, Trigger, TriggerStepKind, UpsertId,
    Value, WalkControl, Walker, Window, With, INITFLAG_ALTER_ADD, INITFLAG_ALTER_DROP,
    INITFLAG_ALTER_DROP_CONS, INITFLAG_ALTER_RENAME, OPFLAG_SAVEPOSITION, SQLITE_FUNC_INTERNAL,
};
use core::utf::utf8_char_len;
use core::util::dequote;
use core::vdbemem::{value_from_expr, ValueSettings};
use storage::btree::BTREE_FILE_FORMAT;
use syntax::parse::{
    TokenKind::{
        self, As, Check, Collate, Comma, Comment, Constraint, Default as DefaultToken, Deferrable,
        Foreign, Generated, Illegal, Lp, Not, Null, Primary, References, Rp, Semi, Set, Space,
        Unique,
    },
    TK_STRING, TK_TRIGGER,
};
use syntax::tokenize::{sqlite3_get_token, sqlite3_is_id_char, ParseOptions};
use vm::Operand::{Address, Cursor, Database, Int, Label as Jump, Register as Reg};
use vm::{Opcode, P4};

use crate::actions::CompilerActions;
use crate::auth::auth_check;
use crate::build::{
    catalog::{
        check_object_name, column_expr, find_db_name, find_index, find_table, find_table_in_schema,
        locate_table_item, lookup_table_in_schema, nested_parse, primary_key_index, table_database,
        writable_schema,
    },
    indexes::fail_if_concurrent_writer,
    sources_txn::may_abort,
    tables::{change_cookie, is_shadow_table_of, TableDraft},
};
use crate::delete::{
    copy_bytes, database_name, emit, error_parts, internal, label, op, register_at,
};
use crate::dispatch::CompileActions;
use crate::expr::{
    analysis_subqueries::is_rowid,
    ast_affinity::AstCopy,
    emit::{ExprEmitServices, ExprEmitter},
};
use crate::host::CompileHost;
use crate::insert::sqlite3_open_table;
use crate::resolve::{Resolver, ResolverServices};
use crate::select::output::{column_index, select_new};
use crate::spine::{CompileContext, RenameObject};
use crate::trigger::TriggerTable;
use crate::walker::{walk_expr, walk_expr_list, walk_select};
use crate::whereint::PlanningTable;

type Context<'scope, 'sql, 'draft> = CompileContext<'scope, 'sql, 'draft>;
const ZERO: vm::Operand = Int(0);
const ONE: NonZeroU32 = NonZeroU32::MIN;
pub(crate) const ALTER_TABLE: i32 = 26;
const SCHEMA_FILTER: &[u8] =
    b" WHERE name NOT LIKE 'sqliteX_%' ESCAPE 'X' AND sql NOT LIKE 'create virtual%'";
const RENAME_COLUMN_UPDATE: &[u8] =
    b"UPDATE \"%w\".sqlite_master SET sql=sqlite_rename_column(sql, type, name, %Q, %Q, %d, %Q, %d, %d) ";

fn text(bytes: &[u8]) -> PrintfArg<'_> {
    PrintfArg::Text(Some(bytes))
}

fn integer(value: impl Into<i64>) -> PrintfArg<'static> {
    PrintfArg::Integer(value.into())
}

fn sql_error(message: &'static str) -> DbError {
    DbError::new(ResultCode::ERROR, message)
}

fn corrupt() -> DbError {
    DbError::new(ResultCode::CORRUPT, "malformed database schema")
}

fn name_from_token(token: Token<'_>) -> DbResult<Box<[u8]>> {
    crate::build::catalog::name_from_token(Some(token))?
        .ok_or_else(|| internal("missing ALTER name"))
}

fn nested(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    format: &[u8],
    args: &[PrintfArg<'_>],
) -> DbResult<()> {
    nested_parse(context, actions, format, args).map_err(|error| error.error)
}

fn rename_test_schema(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    db: DbId,
    name: &[u8],
    when: &[u8],
    no_dqs: bool,
) -> DbResult<()> {
    mark_column_names(context)?;
    for (schema, temp) in schema_and_temp(db, name) {
        nested(
            context,
            actions,
            b"SELECT 1 FROM \"%w\".sqlite_master%s \
              AND sqlite_rename_test(%Q, sql, type, name, %d, %Q, %d)=NULL",
            &[
                text(schema),
                text(SCHEMA_FILTER),
                text(name),
                integer(i32::from(temp)),
                text(when),
                integer(i32::from(no_dqs)),
            ],
        )?;
    }
    Ok(())
}

fn schema_and_temp(db: DbId, name: &[u8]) -> impl Iterator<Item = (&[u8], bool)> {
    std::iter::once((name, db == DbId::TEMP))
        .chain((db != DbId::TEMP).then_some((b"temp".as_slice(), true)))
}

fn rename_fix_quotes(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    db: DbId,
    name: &[u8],
) -> DbResult<()> {
    for (schema, _) in schema_and_temp(db, name) {
        nested(
            context,
            actions,
            b"UPDATE \"%w\".sqlite_master SET sql=sqlite_rename_quotefix(%Q, sql)%s",
            &[text(schema), text(schema), text(SCHEMA_FILTER)],
        )?;
    }
    Ok(())
}

fn rename_reload_schema(context: &mut Context<'_, '_, '_>, db: DbId, flags: u32) -> DbResult<()> {
    change_cookie(context, db)?;
    let count = context.connection().databases.len();
    let mut attached = Vec::new();
    attached.try_reserve_exact(count)?;
    for slot in 0..count {
        let id = u8::try_from(slot)
            .ok()
            .and_then(DbId::new)
            .ok_or_else(|| internal("invalid database slot"))?;
        attached.push((id, context.catalog_schema(id)?.shared_cache));
    }
    let flags = u16::try_from(flags).map_err(|_| internal("invalid schema reload flags"))?;
    context.with_vdbe(|vdbe| {
        vdbe.add_parse_schema(db, None, flags, attached.iter().copied())?;
        if db != DbId::TEMP {
            vdbe.add_parse_schema(DbId::TEMP, None, flags, attached)?;
        }
        Ok(())
    })
}

fn is_alterable_table(context: &Context<'_, '_, '_>, table: &PlanningTable) -> DbResult<()> {
    if table
        .name
        .get(..7)
        .is_some_and(|s| s.eq_ignore_ascii_case(b"sqlite_"))
        || table.flags.contains(TableFlags::EPONYMOUS)
        || (table.flags.contains(TableFlags::SHADOW) && context.read_only_shadow_tables()?)
    {
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"table ", &table.name, b" may not be altered"],
        ));
    }
    Ok(())
}

fn is_real_table(table: &PlanningTable, operation: &[u8]) -> DbResult<()> {
    let kind = if table.is_view {
        b"view".as_slice()
    } else if table.is_virtual {
        b"virtual table"
    } else {
        return Ok(());
    };
    Err(error_parts(
        ResultCode::ERROR,
        &[
            b"cannot ",
            operation,
            b" ",
            kind,
            b" \"",
            &table.name,
            b"\"",
        ],
    ))
}

fn is_rowid_alias(table: &PlanningTable, name: &[u8], operation: &[u8]) -> DbResult<()> {
    if table.has_rowid() && is_rowid(name) {
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"cannot ", operation, b" rowid alias: ", name],
        ));
    }
    Ok(())
}

struct AlterTable {
    target: TriggerTable,
    database: Box<[u8]>,
    table: PlanningTable,
}

impl AlterTable {
    fn locate(context: &mut Context<'_, '_, '_>, source: &SrcList) -> DbResult<Self> {
        let [item] = source.0.as_slice() else {
            return Err(internal("ALTER TABLE requires one target"));
        };
        let (db, id) = locate_table_item(context, LocateFlags::default(), item)?
            .ok_or_else(|| internal("ALTER target lookup did not report an error"))?;
        Ok(Self {
            target: TriggerTable { db, id },
            database: database_name(context, db)?,
            table: context.catalog_table_owned(db, id)?,
        })
    }

    fn authorize(
        &self,
        context: &mut Context<'_, '_, '_>,
        column: Option<&[u8]>,
    ) -> DbResult<bool> {
        Ok(self.authorization(context, column)? == AuthorizerDecision::Allow)
    }

    fn authorization(
        &self,
        context: &mut Context<'_, '_, '_>,
        column: Option<&[u8]>,
    ) -> DbResult<AuthorizerDecision> {
        let result = auth_check(
            context,
            ALTER_TABLE,
            Some(&self.database),
            Some(&self.table.name),
            column,
        )?;
        context.validate_planning_catalog()?;
        Ok(result)
    }

    fn column(&self, token: Token<'_>, quoted_error: bool) -> DbResult<(u16, Box<[u8]>)> {
        let name = name_from_token(token)?;
        let Some(index) = self
            .table
            .columns
            .iter()
            .position(|c| c.name.eq_ignore_ascii_case(&name))
        else {
            return Err(if quoted_error {
                error_parts(
                    ResultCode::ERROR,
                    &[b"no such column: \"", token.bytes, b"\""],
                )
            } else {
                error_parts(ResultCode::ERROR, &[b"no such column: ", &name])
            });
        };
        Ok((u16::try_from(index).map_err(|_| corrupt())?, name))
    }
}

pub(crate) fn sqlite3_alter_rename_table(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    source: SrcList,
    new: Token<'_>,
) -> DbResult<()> {
    let alter = AlterTable::locate(context, &source)?;
    let TriggerTable { db, id } = alter.target;
    let name = name_from_token(new)?;
    if find_table_in_schema(context, db, &name)?.is_some()
        || find_index(context, &name, Some(&alter.database))?.is_some()
        || is_shadow_table_of(context, db, id, &name)?
    {
        return Err(error_parts(
            ResultCode::ERROR,
            &[
                b"there is already another table or index with this name: ",
                &name,
            ],
        ));
    }
    is_alterable_table(context, &alter.table)?;
    check_object_name(context, db, &name, b"table", &name)?;
    let old = &alter.table.name;
    let database = &alter.database;
    if alter.table.is_view {
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"view ", old, b" may not be altered"],
        ));
    }
    if !alter.authorize(context, None)? {
        return Ok(());
    }
    let rename_instance = if alter.table.is_virtual {
        let instance = context.connect_vtab(db, id)?;
        context.vtab_has_rename(db, instance)?.then_some(instance)
    } else {
        None
    };

    context.with_vdbe(|_| Ok(()))?;
    may_abort(context)?;
    let temp = i32::from(db == DbId::TEMP);
    let old_length = i64::try_from(utf8_char_len(old, None)).map_err(|_| corrupt())?;
    nested(
        context,
        actions,
        b"UPDATE \"%w\".sqlite_master SET \
            sql=CASE WHEN type='index' AND name LIKE 'sqliteX_autoindex%%' ESCAPE 'X' THEN sql \
              ELSE sqlite_rename_table(%Q, type, name, sql, %Q, %Q, %d) END, \
            tbl_name=CASE WHEN tbl_name=%Q COLLATE nocase AND (type!='trigger' OR %d=0 OR \
              sqlite_rename_test(%Q, sql, type, name, 1, 'after rename', 0)) \
              THEN %Q ELSE tbl_name END, \
            name=CASE WHEN type='table' AND tbl_name=%Q COLLATE nocase THEN %Q \
              WHEN type='index' AND name LIKE 'sqliteX_autoindex%%' ESCAPE 'X' \
              THEN 'sqlite_autoindex_' || %Q || substr(name,%d+18) ELSE name END \
          WHERE (type!='index' OR tbl_name=%Q COLLATE nocase) AND \
            (name NOT LIKE 'sqliteX_%%' ESCAPE 'X' OR \
              (type='index' AND name LIKE 'sqliteX_autoindex%%' ESCAPE 'X'))",
        &[
            text(database),
            text(database),
            text(old),
            text(&name),
            integer(temp),
            text(old),
            integer(temp),
            text(database),
            text(&name),
            text(old),
            text(&name),
            text(&name),
            integer(old_length),
            text(old),
        ],
    )?;
    if find_table_in_schema(context, db, b"sqlite_sequence")?.is_some() {
        nested(
            context,
            actions,
            b"UPDATE \"%w\".sqlite_sequence SET name=%Q WHERE name=%Q",
            &[text(database), text(&name), text(old)],
        )?;
    }
    if db != DbId::TEMP {
        nested(
            context,
            actions,
            b"UPDATE sqlite_temp_schema SET sql=sqlite_rename_table(%Q, type, name, sql, %Q, %Q, 1), \
              tbl_name=CASE WHEN tbl_name=%Q COLLATE nocase AND \
                sqlite_rename_test(%Q, sql, type, name, 1, 'after rename', 0) \
                THEN %Q ELSE tbl_name END WHERE type IN ('view', 'trigger')",
            &[text(database), text(old), text(&name), text(old), text(database), text(&name)],
        )?;
    }
    if let Some(instance) = rename_instance {
        let register = context.alloc_registers(ONE)?;
        emit(
            context,
            Opcode::String8,
            [ZERO, Reg(register), ZERO],
            P4::Bytes(Arc::from(name)),
            0,
        )?;
        emit(
            context,
            Opcode::VRename,
            [Reg(register), ZERO, ZERO],
            P4::VirtualTable(instance),
            0,
        )?;
    }
    rename_reload_schema(context, db, INITFLAG_ALTER_RENAME)?;
    rename_test_schema(context, actions, db, database, b"after rename", false)
}

pub(crate) fn sqlite3_alter_rename_column(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    source: SrcList,
    old: Token<'_>,
    new: Token<'_>,
) -> DbResult<()> {
    let alter = AlterTable::locate(context, &source)?;
    is_alterable_table(context, &alter.table)?;
    is_real_table(&alter.table, b"rename columns of")?;
    if !alter.authorize(context, None)? {
        return Ok(());
    }
    let (index, old) = alter.column(old, true)?;
    let db = alter.target.db;
    let database = &alter.database;
    rename_test_schema(context, actions, db, database, b"", false)?;
    rename_fix_quotes(context, actions, db, database)?;
    may_abort(context)?;
    let name = name_from_token(new)?;
    is_rowid_alias(&alter.table, &old, b"rename from")?;
    is_rowid_alias(&alter.table, &name, b"rename to")?;
    let quote = new
        .bytes
        .first()
        .is_some_and(|b| matches!(b, b'\'' | b'"' | b'`' | b'['));
    let table = &alter.table.name;
    let own = concat(&[
        RENAME_COLUMN_UPDATE,
        b"WHERE name NOT LIKE 'sqliteX_%%' ESCAPE 'X' AND (type!='index' OR tbl_name=%Q)",
    ])?;
    let quote = i32::from(quote);
    nested(
        context,
        actions,
        &own,
        &[
            text(database),
            text(database),
            text(table),
            integer(index),
            text(&name),
            integer(quote),
            integer(i32::from(db == DbId::TEMP)),
            text(table),
        ],
    )?;
    if db != DbId::TEMP {
        let temporary = concat(&[RENAME_COLUMN_UPDATE, b"WHERE type IN ('trigger', 'view')"])?;
        nested(
            context,
            actions,
            &temporary,
            &[
                text(b"temp"),
                text(database),
                text(table),
                integer(index),
                text(&name),
                integer(quote),
                integer(1),
            ],
        )?;
    }
    rename_reload_schema(context, db, INITFLAG_ALTER_RENAME)?;
    rename_test_schema(context, actions, db, database, b"after rename", true)
}

/// Keeps the ordinary CREATE-column reducers on a transient table, never on a catalog row.
pub(crate) struct AddColumnDraft<'sql> {
    pub(crate) draft: TableDraft<'sql>,
    alter: AlterTable,
}

pub(crate) fn sqlite3_alter_begin_add_column<'sql>(
    context: &mut Context<'_, 'sql, '_>,
    source: SrcList,
    name: Token<'sql>,
    copy: &mut AstCopy<'_>,
) -> DbResult<AddColumnDraft<'sql>> {
    let alter = AlterTable::locate(context, &source)?;
    if alter.table.is_virtual {
        return Err(sql_error("virtual tables may not be altered"));
    }
    if alter.table.is_view {
        return Err(sql_error("Cannot add a column to a view"));
    }
    is_alterable_table(context, &alter.table)?;
    may_abort(context)?;
    let TriggerTable { db, id } = alter.target;
    let columns = context.catalog_table_owned(db, id)?.columns;
    let live = context.catalog_table(db, id)?;
    let TableKind::Ordinary {
        add_column_offset,
        defaults,
        ..
    } = &live.kind
    else {
        return Err(internal("ADD COLUMN requires an ordinary table"));
    };
    let new = Table {
        name: concat(&[b"sqlite_altertab_", &live.name])?.into_boxed_slice(),
        // The catalog snapshot has already made fallible copies of these columns.
        columns,
        indexes: Vec::new(),
        affinities: Vec::new(),
        checks_or_view_column_names: ExprList::default(),
        root: core::sqliteint::SchemaRoot::Unassigned,
        flags: TableFlags::default(),
        integer_primary_key_column: None,
        non_virtual_columns: 0,
        row_estimate: 0,
        row_size_estimate: 0,
        key_conflict: ConflictAction::None,
        kind: TableKind::Ordinary {
            add_column_offset: *add_column_offset,
            foreign_keys: Vec::new(),
            defaults: copy.expr_list_dup(defaults, false)?,
        },
        triggers: Vec::new(),
        schema: live.schema,
        column_hashes: live.column_hashes,
    };
    let draft = TableDraft::for_transient(db, context.store_transient_table(new)?, name);
    Ok(AddColumnDraft { draft, alter })
}

fn sqlite3_error_if_not_empty(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    alter: &AlterTable,
    message: &[u8],
) -> DbResult<()> {
    nested(
        context,
        actions,
        b"SELECT sqlite_fail(%Q, 1) FROM \"%w\".\"%w\"",
        &[
            text(message),
            text(&alter.database),
            text(&alter.table.name),
        ],
    )
}

pub(crate) fn sqlite3_alter_finish_add_column(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    add: AddColumnDraft<'_>,
    definition: Token<'_>,
) -> DbResult<()> {
    let AddColumnDraft { draft, alter } = add;
    let new = context.take_transient_table(draft.table_id())?;
    if !alter.authorize(context, None)? {
        return Ok(());
    }
    let TableKind::Ordinary {
        add_column_offset,
        foreign_keys,
        ..
    } = &new.kind
    else {
        return Err(internal("invalid ADD COLUMN draft"));
    };
    let column = new
        .columns
        .last()
        .filter(|_| new.columns.len() == alter.table.columns.len() + 1)
        .ok_or_else(|| internal("ADD COLUMN did not produce one column"))?;
    if column.flags.contains(ColumnFlags::PRIMARY_KEY) {
        return Err(sql_error("Cannot add a PRIMARY KEY column"));
    }
    if !draft.indexes.indexes.is_empty() {
        return Err(sql_error("Cannot add a UNIQUE column"));
    }
    is_rowid_alias(&alter.table, &column.name, b"add")?;
    let generated = column.flags.intersects(ColumnFlags::GENERATED);
    let not_null = column.not_null != ConflictAction::None;
    let strict = alter.table.flags.contains(TableFlags::STRICT);
    let mut has_default = false;
    if !generated {
        if let Some(default) = column_expr(&new, column) {
            has_default = true;
            let view = context.connection();
            let value = value_from_expr(
                &ValueSettings {
                    length_limit: usize::try_from(view.limits[0])
                        .map_err(|_| internal("negative length limit"))?,
                    ..ValueSettings::default()
                },
                Some(default),
                Encoding::Utf8,
                Affinity::Blob,
            )?;
            match value {
                None => sqlite3_error_if_not_empty(
                    context,
                    actions,
                    &alter,
                    b"Cannot add a column with non-constant default",
                )?,
                Some(Value::Null) => has_default = false,
                _ => {}
            }
        }
        if has_default
            && !foreign_keys.is_empty()
            && context
                .connection()
                .flags
                .contains(ConnectionFlags::FOREIGN_KEYS)
        {
            sqlite3_error_if_not_empty(
                context,
                actions,
                &alter,
                b"Cannot add a REFERENCES column with non-NULL default value",
            )?;
        }
        if !has_default && not_null {
            sqlite3_error_if_not_empty(
                context,
                actions,
                &alter,
                b"Cannot add a NOT NULL column with default value NULL",
            )?;
        }
    } else if column.flags.contains(ColumnFlags::STORED) {
        sqlite3_error_if_not_empty(context, actions, &alter, b"cannot add a STORED column")?;
    }

    let offset = i64::try_from(*add_column_offset).map_err(|_| corrupt())?;
    let definition = alter_rtrim_fragment(definition.bytes);
    let db = alter.target.db;
    let database = &alter.database;
    let table = &alter.table.name;
    nested(
        context,
        actions,
        b"UPDATE \"%w\".sqlite_master SET \
          sql=printf('%%.%ds, ',sql) || %Q || substr(sql,1+length(printf('%%.%ds',sql))) \
          WHERE type='table' AND name=%Q",
        &[
            text(database),
            integer(offset),
            text(definition),
            integer(offset),
            text(table),
        ],
    )?;
    fail_if_concurrent_writer(context, alter.target)?;
    context.code_verify_schema(db)?;
    let register = context.alloc_registers(ONE)?;
    let at_least_three = label(context)?;
    op(
        context,
        Opcode::ReadCookie,
        [Database(db), Reg(register), Int(BTREE_FILE_FORMAT as i32)],
    )?;
    op(context, Opcode::AddImm, [Reg(register), Int(-2), ZERO])?;
    op(
        context,
        Opcode::IfPos,
        [Reg(register), Jump(at_least_three), ZERO],
    )?;
    op(
        context,
        Opcode::SetCookie,
        [Database(db), Int(BTREE_FILE_FORMAT as i32), Int(3)],
    )?;
    context.resolve_label(at_least_three)?;
    rename_reload_schema(context, db, INITFLAG_ALTER_ADD)?;

    if !new.checks_or_view_column_names.0.is_empty()
        || (generated && (not_null || (strict && column.standard_type != ColumnType::Any)))
    {
        mark_column_names(context)?;
        nested(
            context,
            actions,
            b"SELECT CASE WHEN quick_check GLOB 'CHECK*' THEN sqlite_fail('CHECK constraint failed', 1) \
              WHEN quick_check GLOB 'non-* value in*' THEN sqlite_fail('type mismatch on DEFAULT', 1) \
              ELSE sqlite_fail('NOT NULL constraint failed', 1) END FROM pragma_quick_check(%Q,%Q) \
              WHERE quick_check GLOB 'CHECK*' OR quick_check GLOB 'NULL*' OR quick_check GLOB 'non-* value in*'",
            &[text(table), text(database)],
        )?;
    } else if has_default && strict {
        let kind: &[u8] = match column.standard_type {
            ColumnType::Blob => b"blob",
            ColumnType::Int | ColumnType::Integer => b"integer",
            ColumnType::Real => b"real",
            ColumnType::Text => b"text",
            _ => return Ok(()),
        };
        mark_column_names(context)?;
        nested(
            context, actions,
            b"SELECT sqlite_fail('type mismatch on DEFAULT', 1) WHERE sqlite_check_type(%Q, %Q, %Q, %Q)",
            &[text(database), text(table), text(&column.name), text(kind)],
        )?;
    }
    Ok(())
}

fn mark_column_names(context: &mut Context<'_, '_, '_>) -> DbResult<()> {
    context.with_parse(|parse| {
        parse.column_names_set = true;
        Ok(())
    })
}

pub(crate) fn sqlite3_alter_drop_column(
    context: &mut Context<'_, '_, '_>,
    actions: &mut (impl CompileActions + ExprEmitServices),
    source: SrcList,
    column: Token<'_>,
) -> DbResult<()> {
    let alter = AlterTable::locate(context, &source)?;
    is_alterable_table(context, &alter.table)?;
    is_real_table(&alter.table, b"drop column from")?;
    let (index, name) = alter.column(column, true)?;
    is_rowid_alias(&alter.table, &name, b"drop")?;
    let flags = alter.table.columns[usize::from(index)].flags;
    if flags.intersects(ColumnFlags::PRIMARY_KEY.union(ColumnFlags::UNIQUE)) {
        let key = if flags.contains(ColumnFlags::PRIMARY_KEY) {
            b"PRIMARY KEY".as_slice()
        } else {
            b"UNIQUE"
        };
        return Err(error_parts(
            ResultCode::ERROR,
            &[b"cannot drop ", key, b" column: \"", &name, b"\""],
        ));
    }
    if alter.table.columns.len() <= 1 {
        return Err(error_parts(
            ResultCode::ERROR,
            &[
                b"cannot drop column \"",
                &name,
                b"\": no other columns exist",
            ],
        ));
    }
    if !alter.authorize(context, Some(&name))? {
        return Ok(());
    }
    let db = alter.target.db;
    let database = &alter.database;
    rename_test_schema(context, actions, db, database, b"", false)?;
    rename_fix_quotes(context, actions, db, database)?;
    nested(
        context,
        actions,
        b"UPDATE \"%w\".sqlite_master SET sql=sqlite_drop_column(%d, sql, %d) \
          WHERE type='table' AND tbl_name=%Q COLLATE nocase",
        &[
            text(database),
            integer(db.index() as i32),
            integer(index),
            text(&alter.table.name),
        ],
    )?;
    rename_reload_schema(context, db, INITFLAG_ALTER_DROP)?;
    rename_test_schema(context, actions, db, database, b"after drop column", true)?;
    op(context, Opcode::DbLock, [ZERO, ZERO, ZERO])?;
    if !flags.contains(ColumnFlags::VIRTUAL) {
        rewrite_dropped_column(context, actions, &alter, index)?;
    }
    Ok(())
}

fn rewrite_dropped_column(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl ExprEmitServices,
    alter: &AlterTable,
    dropped: u16,
) -> DbResult<()> {
    let TriggerTable { db, id } = alter.target;
    let table = &alter.table;
    let primary = if table.has_rowid() {
        None
    } else {
        let pk = primary_key_index(context, db, &table.indexes)?
            .ok_or_else(|| internal("WITHOUT ROWID table has no primary index"))?;
        Some(context.catalog_index_owned(db, pk)?)
    };
    let cursor = context.alloc_cursors(ONE)?;
    sqlite3_open_table(context, db, table, cursor, Opcode::OpenWrite)?;
    let done = label(context)?;
    let rewind = op(context, Opcode::Rewind, [Cursor(cursor), Jump(done), ZERO])?;
    let body = core::sqliteint::Pc(
        rewind
            .0
            .checked_add(1)
            .ok_or_else(|| internal("ALTER loop overflow"))?,
    );
    let rowid = context.alloc_registers(ONE)?;
    let width = primary
        .as_ref()
        .map_or(table.columns.len(), |pk| pk.columns.len());
    let width =
        NonZeroU32::new(u32::try_from(width).map_err(|_| corrupt())?).ok_or_else(corrupt)?;
    let values = context.alloc_registers(width)?;
    let record = context.alloc_registers(ONE)?;
    let mut count = 0;
    let key_width = if let Some(pk) = &primary {
        for field in 0..pk.key_columns {
            op(
                context,
                Opcode::Column,
                [
                    Cursor(cursor),
                    Int(i32::from(field)),
                    Reg(register_at(values, usize::from(field))?),
                ],
            )?;
        }
        count = usize::from(pk.key_columns);
        count
    } else {
        op(context, Opcode::Rowid, [Cursor(cursor), Reg(rowid), ZERO])?;
        0
    };
    let position = |pk: &core::sqliteint::Index, col| {
        pk.columns
            .iter()
            .position(|c| *c == IndexedColumn::Column(col))
            .ok_or_else(corrupt)
    };
    for (number, column) in table.columns.iter().enumerate() {
        let number = u16::try_from(number).map_err(|_| corrupt())?;
        if number == dropped || column.flags.contains(ColumnFlags::VIRTUAL) {
            continue;
        }
        let field = if let Some(pk) = &primary {
            let field = position(pk, number)?;
            if field < key_width {
                continue;
            }
            field - usize::from(field > position(pk, dropped)?)
        } else {
            count
        };
        let output = register_at(values, field)?;
        if table.integer_primary_key_column == Some(number) {
            op(context, Opcode::Null, [ZERO, Reg(output), ZERO])?;
        } else {
            ExprEmitter::new(context, actions).expr_code_get_column_of_table(
                id,
                cursor,
                i32::from(number),
                output,
            )?;
            context.with_vdbe(|vdbe| {
                vdbe.code().delete_prior_opcode(Opcode::RealAffinity);
                Ok(())
            })?;
        }
        count += 1;
    }
    if count == 0 {
        op(context, Opcode::Null, [ZERO, Reg(values), ZERO])?;
        count = 1;
    }
    let p5 = u16::from(OPFLAG_SAVEPOSITION);
    op(
        context,
        Opcode::MakeRecord,
        [
            Reg(values),
            Int(i32::try_from(count).map_err(|_| corrupt())?),
            Reg(record),
        ],
    )?;
    if let Some(pk) = primary {
        emit(
            context,
            Opcode::IdxInsert,
            [Cursor(cursor), Reg(record), Reg(values)],
            P4::Int32(i32::from(pk.key_columns)),
            p5,
        )?;
    } else {
        emit(
            context,
            Opcode::Insert,
            [Cursor(cursor), Reg(record), Reg(rowid)],
            P4::None,
            p5,
        )?;
    }
    op(context, Opcode::Next, [Cursor(cursor), Address(body), ZERO])?;
    context.resolve_label(done)
}

fn alter_find_table(context: &mut Context<'_, '_, '_>, source: &SrcList) -> DbResult<AlterTable> {
    let alter = AlterTable::locate(context, source)?;
    is_real_table(&alter.table, b"edit constraints of")?;
    is_alterable_table(context, &alter.table)?;
    Ok(alter)
}

fn alter_find_col(
    context: &mut Context<'_, '_, '_>,
    alter: &AlterTable,
    name: Token<'_>,
) -> DbResult<Option<u16>> {
    let (index, _) = alter.column(name, false)?;
    let decision =
        alter.authorization(context, Some(&alter.table.columns[usize::from(index)].name))?;
    Ok((decision != AuthorizerDecision::Deny).then_some(index))
}

pub(crate) enum ConstraintTarget<T, N = T> {
    Named(T),
    NotNull(N),
}

pub(crate) fn sqlite3_alter_drop_constraint(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    source: SrcList,
    constraint: ConstraintTarget<Token<'_>>,
) -> DbResult<()> {
    let alter = alter_find_table(context, &source)?;
    let argument = match constraint {
        ConstraintTarget::Named(token) => {
            if !alter.authorize(context, None)? {
                return Ok(());
            }
            let name = name_from_token(token)?;
            sqlite3_mprintf(b"%Q", &[text(&name)], &mut PrintfContext::default())?
        }
        ConstraintTarget::NotNull(token) => {
            let Some(index) = alter_find_col(context, &alter, token)? else {
                return Ok(());
            };
            sqlite3_mprintf(b"%d", &[integer(index)], &mut PrintfContext::default())?
        }
    };
    nested(
        context,
        actions,
        b"UPDATE \"%w\".sqlite_master SET sql=sqlite_drop_constraint(sql, %s) \
          WHERE type='table' AND tbl_name=%Q COLLATE nocase",
        &[
            text(&alter.database),
            text(argument.as_ref()),
            text(&alter.table.name),
        ],
    )?;
    rename_reload_schema(context, alter.target.db, INITFLAG_ALTER_DROP_CONS)
}

pub(crate) fn sqlite3_alter_set_not_null(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl CompileActions,
    source: SrcList,
    column: Token<'_>,
    definition: &[u8],
) -> DbResult<()> {
    let alter = alter_find_table(context, &source)?;
    let Some(index) = alter_find_col(context, &alter, column)? else {
        return Ok(());
    };
    fail_if_concurrent_writer(context, alter.target)?;
    nested(
        context,
        actions,
        b"SELECT sqlite_fail('constraint failed', %d) FROM %Q.%Q AS x WHERE x.%s IS NULL",
        &[
            integer(ResultCode::CONSTRAINT.0),
            text(&alter.database),
            text(&alter.table.name),
            text(column.bytes),
        ],
    )?;
    nested(
        context, actions,
        b"UPDATE \"%w\".sqlite_master SET sql=sqlite_add_constraint(sqlite_drop_constraint(sql, %d), %Q, %d) \
          WHERE type='table' AND tbl_name=%Q COLLATE nocase",
        &[text(&alter.database), integer(index), text(alter_rtrim_fragment(definition)), integer(index), text(&alter.table.name)],
    )?;
    rename_reload_schema(context, alter.target.db, INITFLAG_ALTER_DROP_CONS)
}

pub(crate) fn sqlite3_alter_add_constraint(
    context: &mut Context<'_, '_, '_>,
    actions: &mut (impl CompileActions + ResolverServices),
    source: SrcList,
    name: Option<Token<'_>>,
    definition: &[u8],
    expression_text: &[u8],
    mut expression: Expr,
) -> DbResult<()> {
    let alter = alter_find_table(context, &source)?;
    if !alter.authorize(context, None)? {
        return Ok(());
    }
    Resolver::new(actions, &mut Default::default()).resolve_self_reference(
        context,
        Some(alter.target.id),
        NameFlags::IS_CHECK,
        Some(&mut expression),
        None,
    )?;
    if let Some(name) = name {
        let name = name_from_token(name)?;
        nested(
            context, actions,
            b"SELECT sqlite_fail('constraint %q already exists', %d) FROM \"%w\".sqlite_master \
              WHERE type='table' AND tbl_name=%Q COLLATE nocase AND sqlite_find_constraint(sql, %Q)",
            &[text(&name), integer(ResultCode::ERROR.0), text(&alter.database), text(&alter.table.name), text(&name)],
        )?;
    }
    fail_if_concurrent_writer(context, alter.target)?;
    nested(
        context,
        actions,
        b"SELECT sqlite_fail('constraint failed', %d) FROM %Q.%Q WHERE (%s) IS FALSE",
        &[
            integer(ResultCode::CONSTRAINT.0),
            text(&alter.database),
            text(&alter.table.name),
            text(expression_text),
        ],
    )?;
    nested(
        context,
        actions,
        b"UPDATE \"%w\".sqlite_master SET sql=sqlite_add_constraint(sql, %Q, -1) \
          WHERE type='table' AND tbl_name=%Q COLLATE nocase",
        &[
            text(&alter.database),
            text(alter_rtrim_fragment(definition)),
            text(&alter.table.name),
        ],
    )?;
    rename_reload_schema(context, alter.target.db, INITFLAG_ALTER_DROP_CONS)
}

fn concat(parts: &[&[u8]]) -> DbResult<Vec<u8>> {
    let size = parts
        .iter()
        .try_fold(0usize, |len, part| len.checked_add(part.len()))
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "ALTER SQL is too long"))?;
    let mut output = Vec::new();
    output.try_reserve_exact(size)?;
    for part in parts {
        output.extend_from_slice(part);
    }
    Ok(output)
}

fn alter_rtrim_fragment(sql: &[u8]) -> &[u8] {
    let (mut offset, mut end) = (0, 0);
    loop {
        let (token, width) = sqlite3_get_token(&sql[offset..]);
        if token == Illegal {
            break;
        }
        let bytes = &sql[offset..offset + width];
        offset += width;
        match token {
            Comment if bytes.len() >= 4 && bytes.starts_with(b"/*") && bytes.ends_with(b"*/") => {
                end = offset
            }
            Comment | Space | Semi => {}
            _ => end = offset,
        }
    }
    &sql[..end]
}

fn get_whitespace(sql: &[u8]) -> usize {
    let mut offset = 0;
    while let (Space | Comment, width) = sqlite3_get_token(&sql[offset..]) {
        offset += width;
    }
    offset
}

fn get_constraint_token(sql: &[u8]) -> (TokenKind, usize) {
    let start = get_whitespace(sql);
    let (token, width) = sqlite3_get_token(&sql[start..]);
    let mut offset = start + width;
    if token != Lp {
        return (token, offset);
    }
    let mut nesting = 1;
    while nesting != 0 {
        let (token, width) = sqlite3_get_token(&sql[offset..]);
        offset += width;
        match token {
            Lp => nesting += 1,
            Rp => nesting -= 1,
            Illegal => return (Illegal, offset),
            _ => {}
        }
    }
    (Lp, offset)
}

fn get_constraint(sql: &[u8], mut kind: TokenKind) -> usize {
    let mut offset = 0;
    if kind == Foreign {
        offset = get_constraint(sql, Illegal);
        let (token, width) = get_constraint_token(&sql[offset..]);
        kind = token;
        offset += width;
    }
    if kind == References {
        offset += get_constraint_token(&sql[offset..]).1;
        offset += get_whitespace(&sql[offset..]);
        if sql.get(offset) == Some(&b'(') {
            offset += get_constraint_token(&sql[offset..]).1;
        }
    }
    let mut previous = Illegal;
    loop {
        let (token, width) = get_constraint_token(&sql[offset..]);
        if matches!(
            token,
            Constraint
                | Primary
                | Unique
                | Check
                | Collate
                | References
                | Foreign
                | Rp
                | Comma
                | Illegal
                | As
                | Generated
        ) || (token == DefaultToken && previous != Set)
            || (kind == Not && token == Deferrable)
            || (token == Not
                && (kind != References
                    || get_constraint_token(&sql[offset + width..]).0 != Deferrable))
        {
            return offset;
        }
        offset += width;
        previous = token;
    }
}

fn quoted_compare(kind: TokenKind, token: &[u8], name: &[u8]) -> DbResult<bool> {
    if kind == Illegal {
        return Ok(false);
    }
    let mut token = concat(&[token])?;
    dequote(&mut token)?;
    Ok(token.eq_ignore_ascii_case(name))
}

fn skip_create_table(sql: &[u8]) -> DbResult<usize> {
    let mut offset = 0;
    loop {
        let (token, width) = sqlite3_get_token(&sql[offset..]);
        offset += width;
        match token {
            Lp => return Ok(offset),
            Illegal => {
                let code = ResultCode::CORRUPT;
                return Err(DbError::new(code, canonical_error_message(code)));
            }
            _ => {}
        }
    }
}

fn find_constraint_func(sql: &[u8], name: &[u8]) -> DbResult<bool> {
    let Ok(mut offset) = skip_create_table(sql) else {
        return Ok(false);
    };
    loop {
        let (token, width) = get_constraint_token(&sql[offset..]);
        offset += width;
        match token {
            Constraint => {
                offset += get_whitespace(&sql[offset..]);
                let (kind, width) = get_constraint_token(&sql[offset..]);
                if quoted_compare(kind, &sql[offset..offset + width], name)? {
                    return Ok(true);
                }
            }
            Illegal => return Ok(false),
            _ => {}
        }
    }
}

fn add_constraint_func(sql: &[u8], definition: &[u8], column: i32) -> DbResult<Vec<u8>> {
    let invalid_schema = || {
        let code = ResultCode::CORRUPT;
        DbError::new(code, canonical_error_message(code))
    };
    let mut offset = skip_create_table(sql)?;
    let mut item = 0;
    loop {
        let (kind, width) = get_constraint_token(&sql[offset..]);
        if matches!(kind, Illegal | Rp | Comma) {
            return Err(invalid_schema());
        }
        offset += width;
        let (delimiter, delimiter_width) = loop {
            let (kind, width) = get_constraint_token(&sql[offset..]);
            match kind {
                Comma | Rp => break (kind, width),
                Illegal => return Err(invalid_schema()),
                _ => offset += width,
            }
        };
        if item == column || (column < 0 && delimiter == Rp) {
            break;
        }
        if delimiter == Rp {
            return Err(invalid_schema());
        }
        offset += delimiter_width;
        item += 1;
    }
    offset += get_whitespace(&sql[offset..]);
    let separator = if column < 0 { b", ".as_slice() } else { b" " };
    concat(&[&sql[..offset], separator, definition, &sql[offset..]])
}

fn drop_constraint_func(
    sql: &[u8],
    constraint: ConstraintTarget<&[u8], i32>,
    deferred_violations: bool,
) -> DbResult<Vec<u8>> {
    let mut offset = skip_create_table(sql)?;
    let (name, not_null) = match constraint {
        ConstraintTarget::Named(name) => (Some(name), None),
        ConstraintTarget::NotNull(column) => (None, Some(column)),
    };
    let mut item = 0;
    let found = loop {
        let mut start = offset;
        let (mut kind, width) = get_constraint_token(&sql[offset..]);
        offset += width;
        match kind {
            Constraint if name.is_some() || not_null == Some(item) => {
                offset += get_whitespace(&sql[offset..]);
                let (name_kind, width) = get_constraint_token(&sql[offset..]);
                let matched = match name {
                    Some(name) => quoted_compare(name_kind, &sql[offset..offset + width], name)?,
                    None => false,
                };
                offset += width;
                let (first, width) = get_constraint_token(&sql[offset..]);
                kind = first;
                if matches!(
                    first,
                    Constraint | DefaultToken | Collate | Comma | Rp | Generated | As
                ) {
                    kind = Check;
                } else {
                    offset += width;
                    offset += get_constraint(&sql[offset..], first);
                }
                if !matched && !(not_null.is_some_and(|column| column >= 0) && kind == Not) {
                    continue;
                }
                if !matches!(kind, Not | Check | References | Foreign) {
                    return Err(error_parts(
                        ResultCode::ERROR,
                        &[b"constraint may not be dropped: ", name.unwrap_or_default()],
                    ));
                }
                if matches!(kind, References | Foreign) && deferred_violations {
                    return Err(error_parts(
                        ResultCode::ERROR,
                        &[
                            b"cannot drop foreign key ",
                            name.unwrap_or_default(),
                            b": deferred foreign key violations are pending",
                        ],
                    ));
                }
            }

            Not if not_null == Some(item) && get_constraint_token(&sql[offset..]).0 == Null => {
                offset += get_constraint(&sql[offset..], Not);
            }
            Rp | Illegal => break None,
            Comma => {
                item += 1;
                continue;
            }
            _ => continue,
        }
        offset += get_whitespace(&sql[offset..]);
        let separator = match sqlite3_get_token(&sql[offset..]).0 {
            Rp | Comma => {
                if start > 0 && sql[start - 1] == b',' {
                    start -= 1;
                }
                b"".as_slice()
            }
            _ => b" ",
        };
        break Some((start, offset, separator));
    };
    match (found, name) {
        (Some((start, end, separator)), _) => concat(&[&sql[..start], separator, &sql[end..]]),
        (None, Some(name)) => Err(error_parts(
            ResultCode::ERROR,
            &[b"no such constraint: ", name],
        )),
        (None, None) => concat(&[sql]),
    }
}

/// The reduction backend owns identities that do not live in the inline AST.
/// A synthesized node has no source token; the backend must not reuse the
/// identity of a different occurrence with the same spelling.
pub trait RenameProvenance {
    fn expression_targets(&self, expr: &Expr) -> (Option<RenameTarget>, Option<RenameTarget>);
    fn source_target(&self, source: &SrcItem) -> Option<RenameTarget>;
    fn using_list_id(&self, source: &SrcItem) -> Option<IdListId>;
    fn expression_name_target(&self, item: &ExprListItem) -> Option<RenameTarget>;
    fn trigger_columns_id(&self, trigger: &Trigger) -> Option<IdListId>;
    fn insert_columns_id(&self, sources: &SrcList) -> Option<IdListId>;
}

/// The reduction and binding backend used for one stored DDL rewrite.
pub trait RenameServices: CompileActions + RenameProvenance {
    fn ensure_trigger_columns(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        db: DbId,
        table: TableId,
    ) -> DbResult<()>;

    fn prepare_rename_select(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        select: &mut Select,
    ) -> DbResult<()>;

    fn resolve_rename_expressions(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        scopes: &mut ResolverScopes<'_>,
        scope: NameContextId,
        expr: Option<&mut Expr>,
        list: Option<&mut ExprList>,
    ) -> DbResult<()>;

    fn rename_source_table<'a>(
        &'a self,
        context: &'a mut CompileContext<'_, '_, '_>,
        source: &SrcItem,
    ) -> DbResult<&'a Table>;

    fn copy_rename_sources(&mut self, sources: &SrcList) -> DbResult<SrcList>;

    fn copy_rename_with(&mut self, with: &With) -> DbResult<With>;

    fn with_rename_ctes<T>(
        &mut self,
        context: &mut CompileContext<'_, '_, '_>,
        with: With,
        inspect: impl FnOnce(&mut Self, &mut CompileContext<'_, '_, '_>) -> DbResult<T>,
    ) -> DbResult<T>;
}

pub(crate) fn sqlite3_rename_token_map<'sql>(
    parse: &mut Parse<'sql>,
    target: RenameTarget,
    token: Token<'sql>,
) -> DbResult<RenameTarget> {
    if parse.tail.mode == ParseMode::Unmap {
        return Ok(target);
    }
    debug_assert!(parse.errors != 0 || parse.tail.rename_tokens.lookup(target).is_none());
    parse.tail.rename_tokens.map(target, token)
}

pub(crate) fn sqlite3_rename_token_remap(
    parse: &mut Parse<'_>,
    from: RenameTarget,
    to: Option<RenameTarget>,
) {
    if let Some(to) = to {
        debug_assert!(
            from == to || parse.errors != 0 || parse.tail.rename_tokens.lookup(to).is_none()
        );
        parse.tail.rename_tokens.remap(from, to);
    } else {
        parse.tail.rename_tokens.unmap(from);
    }
}

#[derive(Default)]
struct RenameCtx<'sql> {
    selected: Vec<Token<'sql>>,
}

impl<'sql> RenameCtx<'sql> {
    fn find(
        &mut self,
        tokens: &mut RenameTokens<'sql>,
        target: Option<RenameTarget>,
    ) -> DbResult<()> {
        if let Some(target) = target.filter(|&target| tokens.lookup(target).is_some()) {
            self.selected.try_reserve(1)?;
            if let Some(token) = tokens.unmap(target) {
                self.selected.push(token);
            }
        }
        Ok(())
    }
}

fn delimit(bytes: &[u8], quote: u8, separate: bool) -> DbResult<Vec<u8>> {
    let size = bytes
        .len()
        .checked_add(bytes.iter().filter(|&&b| b == quote).count())
        .and_then(|len| len.checked_add(2 + usize::from(separate)))
        .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "ALTER identifier is too long"))?;
    let mut output = Vec::new();
    output.try_reserve_exact(size)?;
    output.push(quote);
    for &byte in bytes {
        output.push(byte);
        if byte == quote {
            output.push(quote);
        }
    }
    output.push(quote);
    if separate {
        output.push(b' ');
    }
    Ok(output)
}

#[derive(Clone, Copy)]
enum RenameEdit<'a> {
    Identifier { name: &'a [u8], always_quote: bool },
    DoubleQuotedStrings,
}

fn token_range(sql: &[u8], token: Token<'_>) -> DbResult<Range<usize>> {
    let end = token
        .offset
        .checked_add(token.bytes.len())
        .ok_or_else(corrupt)?;
    let range = token.offset..end;
    if token.bytes.is_empty() || sql.get(range.clone()) != Some(token.bytes) {
        return Err(corrupt());
    }
    Ok(range)
}

fn rename_edit_sql(
    sql: &[u8],
    mut rename: RenameCtx<'_>,
    edit: RenameEdit<'_>,
) -> DbResult<Vec<u8>> {
    rename.selected.sort_unstable_by_key(|token| token.offset);
    rename
        .selected
        .dedup_by_key(|token| (token.offset, token.bytes.len()));
    let mut result = Vec::new();
    result.try_reserve_exact(sql.len())?;
    let mut pos = 0;
    for token in rename.selected {
        let range = token_range(sql, token)?;
        let prefix = sql.get(pos..range.start).ok_or_else(corrupt)?;
        let next = sql.get(range.end).copied();
        let quoted;
        let replacement = match edit {
            RenameEdit::Identifier { name, always_quote }
                if !always_quote && sqlite3_is_id_char(token.bytes[0]) =>
            {
                name
            }
            RenameEdit::Identifier { name, .. } => {
                quoted = delimit(name, b'"', next == Some(b'"'))?;
                &quoted
            }
            RenameEdit::DoubleQuotedStrings => {
                let mut literal = concat(&[token.bytes])?;
                dequote(&mut literal)?;
                quoted = delimit(&literal, b'\'', next == Some(b'\''))?;
                &quoted
            }
        };
        result.try_reserve(
            prefix
                .len()
                .checked_add(replacement.len())
                .ok_or_else(corrupt)?,
        )?;
        result.extend_from_slice(prefix);
        result.extend_from_slice(replacement);
        pos = range.end;
    }
    result.try_reserve(sql.len() - pos)?;
    result.extend_from_slice(&sql[pos..]);
    Ok(result)
}

fn drop_column_func(
    context: &mut Context<'_, '_, '_>,
    object: RenameObject,
    sql: &[u8],
    column: i32,
) -> DbResult<Vec<u8>> {
    let RenameObject::Table { id, .. } = object else {
        return Err(corrupt());
    };
    let table = context.transient_table(id)?;
    let TableKind::Ordinary {
        add_column_offset, ..
    } = &table.kind
    else {
        return Err(corrupt());
    };
    let count = table.columns.len();
    let offset = *add_column_offset;
    let column = u16::try_from(column).map_err(|_| corrupt())?;
    if count <= 1 || usize::from(column) >= count {
        return Err(corrupt());
    }
    let token = |tokens: &RenameTokens<'_>, column| {
        token_range(
            sql,
            tokens
                .lookup(RenameTarget::ColumnName { table: id, column })
                .ok_or_else(corrupt)?,
        )
        .map(|range| range.start)
    };
    let tokens = &context.tail().rename_tokens;
    let (start, end) = if usize::from(column) < count - 1 {
        (token(tokens, column)?, token(tokens, column + 1)?)
    } else {
        let mut start = token(tokens, column - 1)?;
        loop {
            let (kind, width) = get_constraint_token(sql.get(start..).ok_or_else(corrupt)?);
            start += width;
            match kind {
                Comma => break (start - 1, offset),
                Illegal | Rp => return Err(corrupt()),
                _ => {}
            }
        }
    };
    if start >= end {
        return Err(corrupt());
    }
    concat(&[
        sql.get(..start).ok_or_else(corrupt)?,
        sql.get(end..).ok_or_else(corrupt)?,
    ])
}

trait RenameWalk: Sized {
    fn visit_expr(&mut self, expr: &Expr) -> DbResult<()>;
    fn enter_select(&mut self, select: &mut Select) -> DbResult<WalkControl>;

    fn walk_ctes(&mut self, with: &mut With) -> DbResult<()> {
        for cte in &mut with.ctes {
            walk_rename(self, |walker| {
                walk_select(walker, Some(&mut cte.query));
            })?;
        }
        Ok(())
    }
}

struct RenameWalker<'a, W> {
    visitor: &'a mut W,
    error: Option<DbError>,
}

fn rename_expr_cb<W: RenameWalk>(
    walker: &mut Walker<'_, '_, RenameWalker<'_, W>>,
    expr: &mut Expr,
) -> WalkControl {
    match walker.context.visitor.visit_expr(expr) {
        Ok(()) => WalkControl::Continue,
        Err(error) => {
            walker.context.error = Some(error);
            WalkControl::Abort
        }
    }
}

fn rename_select_cb<W: RenameWalk>(
    walker: &mut Walker<'_, '_, RenameWalker<'_, W>>,
    select: &mut Select,
) -> WalkControl {
    match walker.context.visitor.enter_select(select) {
        Ok(WalkControl::Continue) => {}
        Ok(other) => return other,
        Err(error) => {
            walker.context.error = Some(error);
            return WalkControl::Abort;
        }
    }
    for source in &mut select.source.0 {
        if let OnOrUsing::On(expr) = &mut source.on_or_using {
            if walk_expr(walker, Some(expr)) == WalkControl::Abort {
                return WalkControl::Abort;
            }
        }
    }
    if let Some(with) = &mut select.with {
        if let Err(error) = walker.context.visitor.walk_ctes(with) {
            walker.context.error = Some(error);
            return WalkControl::Abort;
        }
    }
    WalkControl::Continue
}

fn walk_rename<W: RenameWalk>(
    visitor: &mut W,
    walk: impl FnOnce(&mut Walker<'_, '_, RenameWalker<'_, W>>),
) -> DbResult<()> {
    // The walker only reads this mode to include named window definitions.
    // The visitor retains exclusive access to the actual compiler ParseTail.
    let mut mode = Parse::default();
    mode.tail.mode = ParseMode::Rename;
    let mut walker = Walker {
        parse: &mut mode,
        expr_callback: Some(rename_expr_cb::<W>),
        select_callback: Some(rename_select_cb::<W>),
        select_exit: None,
        depth: 0,
        code: 0,
        flags: 0,
        context: RenameWalker {
            visitor,
            error: None,
        },
    };
    walk(&mut walker);
    walker.context.error.map_or(Ok(()), Err)
}

struct Unmap<'a, 'sql, P> {
    tokens: &'a mut RenameTokens<'sql>,
    provenance: &'a P,
    descend_into_selects: bool,
}

fn items<T>(values: &[T]) -> impl Iterator<Item = (u16, &T)> {
    (0..=u16::MAX).zip(values)
}

impl<P: RenameProvenance> Unmap<'_, '_, P> {
    fn elist(&mut self, list: &ExprList) {
        for term in &list.0 {
            if term.name_kind == ExprNameKind::Name && term.name.is_some() {
                if let Some(target) = self.provenance.expression_name_target(term) {
                    self.tokens.unmap(target);
                }
            }
        }
    }
    fn expr_token(&mut self, expr: &Expr) {
        let (token, qualifier) = self.provenance.expression_targets(expr);
        for target in [token, qualifier].into_iter().flatten() {
            self.tokens.unmap(target);
        }
    }

    fn source_tokens(&mut self, source: &SrcItem) {
        if let Some(target) = self.provenance.source_target(source) {
            self.tokens.unmap(target);
        }
        if let OnOrUsing::Using(ids) = &source.on_or_using {
            if let Some(list) = self.provenance.using_list_id(source) {
                for (item, _) in items(&ids.0) {
                    self.tokens.unmap(RenameTarget::Identifier { list, item });
                }
            }
        }
    }

    fn expr(&mut self, mut expr: &Expr) {
        loop {
            self.expr_token(expr);
            if expr
                .flags
                .intersects(ExprFlags::LEAF.union(ExprFlags::TOKEN_ONLY))
            {
                return;
            }
            if let Some(left) = &expr.left {
                self.expr(left);
            }
            if let Some(right) = &expr.right {
                expr = right;
                continue;
            }
            match &expr.arguments {
                ExprArguments::Select(select) => {
                    if self.descend_into_selects {
                        self.select(select);
                    }
                    return;
                }
                ExprArguments::List(list) => self.exprs(list),
                ExprArguments::None => {}
            }
            if let ExprDetail::Window(window) = &expr.detail {
                self.window(window);
            }
            return;
        }
    }

    fn exprs(&mut self, list: &ExprList) {
        for item in &list.0 {
            self.expr(&item.expr);
        }
    }

    fn window(&mut self, window: &Window) {
        self.exprs(&window.order_by);
        self.exprs(&window.partition);
        if let Some(filter) = &window.filter {
            self.expr(filter);
        }
        for bound in [&window.start, &window.end] {
            if let FrameBound::Preceding(expr) | FrameBound::Following(expr) = bound {
                self.expr(expr);
            }
        }
    }

    fn select(&mut self, mut select: &Select) {
        loop {
            if select
                .flags
                .intersects(SelectFlags::VIEW.union(SelectFlags::COPY_CTE))
            {
                return;
            }
            self.elist(&select.result);
            for source in &select.source.0 {
                self.source_tokens(source);
                if let OnOrUsing::On(expr) = &source.on_or_using {
                    self.expr(expr);
                }
                if let SourceBinding::Subquery(subquery) = &source.binding {
                    self.select(&subquery.select);
                }
                if let SourceArguments::TableFunction(list) = &source.arguments {
                    self.exprs(list);
                }
            }
            if let Some(with) = &select.with {
                for cte in &with.ctes {
                    self.select(&cte.query);
                    self.elist(&cte.columns);
                }
            }
            for list in [&select.result, &select.group_by, &select.order_by] {
                self.exprs(list);
            }
            for expr in [&select.predicate, &select.having, &select.limit]
                .into_iter()
                .flatten()
            {
                self.expr(expr);
            }
            for window in &select.window_defs {
                self.window(window);
            }
            let Some(prior) = select.prior.as_deref() else {
                return;
            };
            select = prior;
        }
    }
}

struct ScopedUnmap<'a, 'scope, 'sql, 'draft, S> {
    context: &'a mut Context<'scope, 'sql, 'draft>,
    actions: &'a mut S,
}

impl<'sql, S: RenameServices> ScopedUnmap<'_, '_, 'sql, '_, S> {
    fn tokens(&mut self) -> Unmap<'_, 'sql, S> {
        Unmap {
            tokens: &mut self.context.tail().rename_tokens,
            provenance: self.actions,
            descend_into_selects: false,
        }
    }

    fn unmap_ctes(&mut self, with: &mut With, prepare: bool) -> DbResult<()> {
        let mut diagnostic = None;
        for cte in &mut with.ctes {
            if prepare {
                if let Err(error) = self.actions.prepare_rename_select(self.context, &mut cte.query) {
                    if !self.context.is_latched_sql_error(&error) {
                        return Err(error);
                    }
                    // A later expansion can replace a SELECT diagnostic even
                    // though the walker no longer descends into its expressions.
                    diagnostic = Some(error);
                }
            }
            if let Err(error) = walk_rename(self, |walker| {
                walk_select(walker, Some(&mut cte.query));
            }) {
                if !self.context.is_latched_sql_error(&error) {
                    return Err(error);
                }
                diagnostic = Some(error);
            }
            self.tokens().elist(&cte.columns);
        }
        diagnostic.map_or(Ok(()), Err)
    }
}

impl<S: RenameServices> RenameWalk for ScopedUnmap<'_, '_, '_, '_, S> {
    fn visit_expr(&mut self, expr: &Expr) -> DbResult<()> {
        self.tokens().expr_token(expr);
        Ok(())
    }

    fn enter_select(&mut self, select: &mut Select) -> DbResult<WalkControl> {
        if self.context.with_parse(|parse| Ok(parse.errors != 0))?
            || select.flags.intersects(SelectFlags::VIEW.union(SelectFlags::COPY_CTE))
        {
            return Ok(WalkControl::Prune);
        }
        let mut tokens = self.tokens();
        tokens.elist(&select.result);
        for source in &select.source.0 {
            tokens.source_tokens(source);
        }
        Ok(WalkControl::Continue)
    }

    fn walk_ctes(&mut self, with: &mut With) -> DbResult<()> {
        if !has_unexpanded_ctes(with) {
            return self.unmap_ctes(with, false);
        }
        let copy = self.actions.copy_rename_with(with)?;
        self.actions
            .with_rename_ctes(self.context, copy, |actions, context| {
                // The scope must still contain unexpanded queries when a CTE refers
                // to a sibling. Prepare and unmap the original definitions instead.
                ScopedUnmap { context, actions }.unmap_ctes(with, true)
            })
    }
}

fn has_unexpanded_ctes(with: &With) -> bool {
    with.ctes
        .first()
        .is_some_and(|cte| !cte.query.flags.contains(SelectFlags::EXPANDED))
}

pub(crate) fn unmap_rename_expr(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl RenameServices,
    expr: &mut Expr,
) -> DbResult<()> {
    let mode = mem::replace(&mut context.tail().mode, ParseMode::Unmap);
    let result = walk_rename(&mut ScopedUnmap { context, actions }, |walker| {
        walk_expr(walker, Some(expr));
    });
    context.tail().mode = mode;
    result
}

/// Clear token mappings when a reduction backend discards an expression.
pub fn sqlite3_rename_expr_unmap(
    parse: &mut Parse<'_>,
    provenance: &impl RenameProvenance,
    expr: &Expr,
) {
    let mode = mem::replace(&mut parse.tail.mode, ParseMode::Unmap);
    Unmap {
        tokens: &mut parse.tail.rename_tokens,
        provenance,
        descend_into_selects: parse.errors == 0,
    }
    .expr(expr);
    parse.tail.mode = mode;
}

/// Clear token mappings when a reduction backend discards an expression list.
pub fn sqlite3_rename_exprlist_unmap(
    parse: &mut Parse<'_>,
    provenance: &impl RenameProvenance,
    list: &ExprList,
) {
    let mut walker = Unmap {
        tokens: &mut parse.tail.rename_tokens,
        provenance,
        descend_into_selects: false,
    };
    walker.exprs(list);
    walker.elist(list);
}

#[derive(Clone, Copy)]
enum RenameOperation<'a> {
    Table {
        name: &'a [u8],
        target: Option<TableId>,
        legacy: bool,
        foreign_keys: bool,
    },
    Column {
        name: &'a [u8],
        target: TableId,
        column: u16,
        old: &'a [u8],
    },
    QuoteFix,
}

struct Discover<'a, 'scope, 'sql, 'draft, A> {
    context: &'a mut Context<'scope, 'sql, 'draft>,
    actions: &'a mut A,
    rename: RenameCtx<'sql>,
    operation: RenameOperation<'a>,
    trigger_table: Option<TableId>,
    object_name: &'a [u8],
    join_error: Option<DbError>,
}

impl<A: RenameServices> Discover<'_, '_, '_, '_, A> {
    fn select(&mut self, target: Option<RenameTarget>) -> DbResult<()> {
        self.rename
            .find(&mut self.context.tail().rename_tokens, target)
    }

    fn visit(&mut self, object: RenameObject) -> DbResult<()> {
        match object {
            RenameObject::Table {
                id,
                mut indexes,
                mut duplicate_indexes,
                mut rowid_alias_terms,
            } => {
                let mut table = self.context.take_transient_table(id)?;
                match &mut table.kind {
                    TableKind::View { select } => {
                        if !matches!(self.operation, RenameOperation::Table { legacy: true, .. }) {
                            select.flags.remove(SelectFlags::VIEW);
                            self.actions.prepare_rename_select(self.context, select)?;
                            walk_rename(self, |w| {
                                walk_select(w, Some(select));
                            })?;
                        }
                    }
                    TableKind::Ordinary {
                        foreign_keys,
                        defaults,
                        ..
                    } => match self.operation {
                        RenameOperation::Table {
                            name,
                            legacy,
                            foreign_keys: enabled,
                            ..
                        } => {
                            if !legacy || enabled {
                                for (ordinal, _) in foreign_keys.iter().enumerate().filter(
                                    |(_, key)| key.parent_name.eq_ignore_ascii_case(name),
                                ) {
                                    self.select(
                                        self.context
                                            .rename_foreign_key(ordinal)
                                            .map(RenameTarget::ForeignKeyParent),
                                    )?;
                                }
                            }
                            if table.name.eq_ignore_ascii_case(name) {
                                self.select(Some(RenameTarget::TableName(id)))?;
                                if !legacy {
                                    self.operation = RenameOperation::Table {
                                        name,
                                        target: Some(id),
                                        legacy,
                                        foreign_keys: enabled,
                                    };
                                    self.expressions(&mut table.checks_or_view_column_names)?;
                                }
                            }
                        }
                        RenameOperation::Column {
                            name, column, old, ..
                        } => {
                            let own = table.name.eq_ignore_ascii_case(name);
                            if own {
                                self.operation = RenameOperation::Column {
                                    name,
                                    target: id,
                                    column,
                                    old,
                                };
                                if usize::from(column) < table.columns.len() {
                                    self.select(Some(RenameTarget::ColumnName {
                                        table: id,
                                        column,
                                    }))?;
                                }
                                if table.integer_primary_key_column == Some(column) {
                                    if let Some(terms) = &mut rowid_alias_terms {
                                        for term in &terms.0 {
                                            let mut expr = &term.expr;
                                            while expr.flags.contains(ExprFlags::SKIP) {
                                                expr = expr.left.as_deref().ok_or_else(corrupt)?;
                                            }
                                            self.select(self.actions.expression_targets(expr).0)?;
                                        }
                                    }
                                }
                                self.expressions(&mut table.checks_or_view_column_names)?;
                                for index in indexes.iter_mut().chain(&mut duplicate_indexes) {
                                    self.expressions(&mut index.expressions)?;
                                }
                                self.expressions(defaults)?;
                            }
                            for (ordinal, key) in foreign_keys.iter().enumerate() {
                                let Some(key_id) = self.context.rename_foreign_key(ordinal)
                                else {
                                    continue;
                                };
                                let parent = key.parent_name.eq_ignore_ascii_case(name);
                                for (item, entry) in items(&key.columns) {
                                    if own && entry.child_index == column {
                                        self.select(Some(RenameTarget::ForeignKeyColumn {
                                            key: key_id,
                                            column: item,
                                        }))?;
                                    }
                                    if parent
                                        && entry
                                            .parent_name
                                            .as_deref()
                                            .is_some_and(|col| col.eq_ignore_ascii_case(old))
                                    {
                                        let slot = key.columns.len() + usize::from(item);
                                        let slot = u16::try_from(slot).map_err(|_| corrupt())?;
                                        self.select(Some(RenameTarget::ForeignKeyColumn {
                                            key: key_id,
                                            column: slot,
                                        }))?;
                                    }
                                }
                            }
                        }
                        RenameOperation::QuoteFix => {
                            self.expressions(&mut table.checks_or_view_column_names)?;
                            self.expressions(defaults)?;
                        }
                    },
                    TableKind::Virtual { .. } => {
                        if let RenameOperation::Table { name, .. } = self.operation {
                            if table.name.eq_ignore_ascii_case(name) {
                                self.select(Some(RenameTarget::TableName(id)))?;
                            }
                        }
                    }
                }
            }
            RenameObject::Index(mut index) => {
                if let RenameOperation::Table { legacy, .. } = self.operation {
                    self.select(self.context.rename_on_table())?;
                    if legacy {
                        return Ok(());
                    }
                } else {
                    self.expressions(&mut index.expressions)?;
                }
                self.expression(index.predicate.as_mut())?;
            }
            RenameObject::Trigger(mut trigger) => {
                let target = trigger_target(self.context, &trigger)?;
                self.trigger_table = Some(target.id);
                if let RenameOperation::Table {
                    target: rename,
                    legacy,
                    ..
                } = self.operation
                {
                    if Some(target.id) == rename {
                        self.select(self.context.rename_on_table())?;
                    }
                    if legacy {
                        return Ok(());
                    }
                }
                rename_resolve_trigger(self.context, self.actions, &mut trigger, target)?;
                self.visit_trigger(&mut trigger)?;
            }
        }
        Ok(())
    }

    fn expressions(&mut self, list: &mut ExprList) -> DbResult<()> {
        walk_rename(self, |w| {
            walk_expr_list(w, list);
        })
    }

    fn expression(&mut self, expr: Option<&mut Expr>) -> DbResult<()> {
        walk_rename(self, |w| {
            walk_expr(w, expr);
        })
    }

    fn elist_names(&mut self, list: &ExprList, old: &[u8]) -> DbResult<()> {
        for term in &list.0 {
            if term.name_kind == ExprNameKind::Name
                && term.name.as_deref().is_some_and(|name| name.eq_ignore_ascii_case(old))
            {
                self.select(self.actions.expression_name_target(term))?;
            }
        }
        Ok(())
    }

    fn idlist_names(
        &mut self,
        list: Option<&IdList>,
        id: Option<IdListId>,
        old: &[u8],
    ) -> DbResult<()> {
        if let Some((list, list_id)) = list.zip(id) {
            for (item, term) in items(&list.0) {
                if term.name.eq_ignore_ascii_case(old) {
                    self.select(Some(RenameTarget::Identifier {
                        list: list_id,
                        item,
                    }))?;
                }
            }
        }
        Ok(())
    }

    fn visit_trigger(&mut self, trigger: &mut Trigger) -> DbResult<()> {
        if let RenameOperation::Column { target, old, .. } = self.operation {
            if self.trigger_table == Some(target) {
                self.idlist_names(
                    trigger.columns.as_ref(),
                    self.actions.trigger_columns_id(trigger),
                    old,
                )?;
            }
        }
        self.expression(trigger.when.as_mut())?;
        for step in &mut trigger.steps {
            let updating = match self.operation {
                RenameOperation::Column { target, old, .. } => {
                    if let Some(source) = step.source.0.first() {
                        (rename_trigger_src_tab(self.context, source)? == Some(target))
                            .then_some(old)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let RenameOperation::Table {
                target: Some(target),
                ..
            } = self.operation
            {
                for source in &step.source.0 {
                    if rename_trigger_src_tab(self.context, source)? == Some(target) {
                        self.select(self.actions.source_target(source))?;
                    }
                }
            }
            match &mut step.kind {
                TriggerStepKind::Select(select) => walk_rename(self, |w| {
                    walk_select(w, Some(select));
                })?,
                TriggerStepKind::Insert {
                    values,
                    columns,
                    upsert,
                } => {
                    if let Some(old) = updating {
                        self.idlist_names(
                            columns.as_ref(),
                            self.actions.insert_columns_id(&step.source),
                            old,
                        )?;
                    }
                    walk_rename(self, |w| {
                        walk_select(w, Some(values));
                    })?;
                    for upsert in upsert {
                        if let Some(list) = &mut upsert.target {
                            self.expressions(list)?;
                        }
                        if let Some(list) = &mut upsert.set {
                            if let Some(old) = updating {
                                self.elist_names(list, old)?;
                            }
                            self.expressions(list)?;
                        }
                        self.expression(upsert.predicate.as_mut())?;
                        self.expression(upsert.target_where.as_mut())?;
                    }
                }
                TriggerStepKind::Update { set, predicate } => {
                    if let Some(old) = updating {
                        self.elist_names(set, old)?;
                    }
                    self.expressions(set)?;
                    self.expression(predicate.as_mut())?;
                }
                TriggerStepKind::Delete { predicate } => self.expression(predicate.as_mut())?,
                TriggerStepKind::Returning(list) => self.expressions(list)?,
            }
            for source in &mut step.source.0 {
                if let SourceBinding::Subquery(subquery) = &mut source.binding {
                    walk_rename(self, |w| {
                        walk_select(w, Some(&mut subquery.select));
                    })?;
                }
                if let SourceArguments::TableFunction(list) = &mut source.arguments {
                    self.expressions(list)?;
                }
                if let OnOrUsing::On(expr) = &mut source.on_or_using {
                    self.expression(Some(expr))?;
                }
            }
        }
        Ok(())
    }

    fn rename_column_join_check(
        &mut self,
        sources: &SrcList,
        target: TableId,
        old: &[u8],
    ) -> DbResult<()> {
        for (i, right) in sources.0.iter().enumerate().skip(1) {
            let OnOrUsing::Using(using) = &right.on_or_using else {
                continue;
            };
            if !using
                .0
                .iter()
                .any(|entry| entry.name.eq_ignore_ascii_case(old))
            {
                continue;
            }
            let mut matching_left = None;
            for left in &sources.0[..i] {
                if let Some(id) = left.table {
                    let table = self.actions.rename_source_table(self.context, left)?;
                    if column_index(table, old).is_some() {
                        matching_left = Some(id);
                        break;
                    }
                }
            }
            if right.table == Some(target) || matching_left == Some(target) {
                let (description, view) = if right.synthesized_using {
                    (
                        b" participates in a NATURAL JOIN".as_slice(),
                        b" in VIEW ".as_slice(),
                    )
                } else {
                    (
                        b" appears in a USING clause".as_slice(),
                        b" of VIEW ".as_slice(),
                    )
                };
                let place = if self.trigger_table.is_some() {
                    b" within TRIGGER ".as_slice()
                } else {
                    view
                };
                self.join_error = Some(error_parts(
                    ResultCode::ERROR,
                    &[
                        b"cannot rename ",
                        old,
                        b" because it",
                        description,
                        place,
                        self.object_name,
                    ],
                ));
                break;
            }
        }
        Ok(())
    }
}

impl<A: RenameServices> RenameWalk for Discover<'_, '_, '_, '_, A> {
    fn visit_expr(&mut self, expr: &Expr) -> DbResult<()> {
        let (token, qualifier) = self.actions.expression_targets(expr);
        let table = match expr.detail {
            ExprDetail::Table(table) => table,
            _ => None,
        };
        match self.operation {
            RenameOperation::Table {
                target: Some(target),
                ..
            } if expr.op == ExprOp::Column && table == Some(target) => {
                self.select(self.context.rename_column_qualifier(expr, qualifier))
            }
            RenameOperation::Column { target, column, .. }
                if i32::from(expr.column_or_variable) == i32::from(column)
                    && ((expr.op == ExprOp::Column && table == Some(target))
                        || (expr.op == ExprOp::Token(TK_TRIGGER)
                            && self.trigger_table == Some(target))) =>
            {
                self.select(token)
            }
            RenameOperation::QuoteFix
                if expr.op == ExprOp::Token(TK_STRING)
                    && expr.flags.contains(ExprFlags::DBL_QUOTED) =>
            {
                self.select(token)
            }
            _ => Ok(()),
        }
    }

    fn enter_select(&mut self, select: &mut Select) -> DbResult<WalkControl> {
        if select
            .flags
            .intersects(SelectFlags::VIEW.union(SelectFlags::COPY_CTE))
        {
            return Ok(WalkControl::Prune);
        }
        match self.operation {
            RenameOperation::Column { target, old, .. } => {
                self.rename_column_join_check(&select.source, target, old)?
            }
            RenameOperation::Table {
                target: Some(target),
                ..
            } => {
                for source in &select.source.0 {
                    if source.table == Some(target) {
                        self.select(self.actions.source_target(source))?;
                    }
                }
            }
            _ => {}
        }
        if let Some(with) = &mut select.with {
            if has_unexpanded_ctes(with) {
                let copy = self.actions.copy_rename_with(with)?;
                self.actions
                    .with_rename_ctes(self.context, copy, |actions, context| {
                        for cte in &mut with.ctes {
                            actions.prepare_rename_select(context, &mut cte.query)?;
                        }
                        Ok(())
                    })?;
            }
        }
        Ok(WalkControl::Continue)
    }
}

fn schema_slot(context: &Context<'_, '_, '_>, schema: core::sqliteint::SchemaId) -> DbResult<DbId> {
    context
        .connection()
        .databases
        .iter()
        .position(|db| db.schema == schema)
        .and_then(|slot| u8::try_from(slot).ok())
        .and_then(DbId::new)
        .ok_or_else(|| DbError::new(ResultCode::SCHEMA, "schema is no longer attached"))
}

fn trigger_target(context: &mut Context<'_, '_, '_>, trigger: &Trigger) -> DbResult<TriggerTable> {
    let slot = schema_slot(context, trigger.table_schema)?;
    let id = find_table_in_schema(context, slot, &trigger.table)?
        .ok_or_else(|| error_parts(ResultCode::ERROR, &[b"no such table: ", &trigger.table]))?;
    Ok(TriggerTable { db: slot, id })
}

fn rename_trigger_src_tab(
    context: &mut Context<'_, '_, '_>,
    source: &SrcItem,
) -> DbResult<Option<TableId>> {
    let Some(name) = source.name.as_deref() else {
        return Ok(None);
    };
    match &source.binding {
        SourceBinding::Subquery(_) => Ok(None),
        SourceBinding::Database(db) => {
            Ok(find_table(context, name, Some(db))?.map(|(_, table)| table))
        }
        SourceBinding::FixedSchema(schema) => {
            find_table_in_schema(context, schema_slot(context, *schema)?, name)
        }
        SourceBinding::Unqualified => Ok(find_table(context, name, None)?.map(|(_, table)| table)),
    }
}

fn rename_hide_target(source: &mut SrcList) {
    source.0.rotate_left(1);
    for item in &mut source.0 {
        if matches!(item.on_or_using, OnOrUsing::On(_)) {
            item.on_or_using = OnOrUsing::None;
        }
    }
}

fn resolve_trigger_exprs(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl RenameServices,
    sources: Option<&mut SrcList>,
    upsert: Option<UpsertId>,
    expr: Option<&mut Expr>,
    list: Option<&mut ExprList>,
) -> DbResult<()> {
    if expr.is_none() && list.is_none() {
        return Ok(());
    }
    let mut scopes = ResolverScopes::default();
    let sources = sources
        .map(|sources| scopes.add_sources(sources))
        .transpose()?;
    let mut frame = NameContext::new(sources, None);
    if let Some(upsert) = upsert {
        frame.context_use = NameContextUse::Upsert(upsert);
    }
    let frame = scopes.push(frame)?;
    actions.resolve_rename_expressions(context, &mut scopes, frame, expr, list)
}

fn rename_resolve_trigger(
    context: &mut Context<'_, '_, '_>,
    actions: &mut impl RenameServices,
    trigger: &mut Trigger,
    target: TriggerTable,
) -> DbResult<()> {
    actions.ensure_trigger_columns(context, target.db, target.id)?;
    let previous = context.with_parse(|p| Ok(p.trigger_op.replace(trigger.op)))?;
    let result = context.with_trigger_table(target.id, |context| {
        resolve_trigger_exprs(context, actions, None, None, trigger.when.as_mut(), None)?;
        for step in &mut trigger.steps {
            match &mut step.kind {
                TriggerStepKind::Select(select) => {
                    actions.prepare_rename_select(context, select)?
                }
                TriggerStepKind::Insert { values, .. } => {
                    actions.prepare_rename_select(context, values)?
                }
                _ => {}
            }
            if step.source.0.is_empty() {
                continue;
            }
            let target = locate_table_item(context, LocateFlags::default(), &step.source.0[0])?
                .ok_or_else(|| internal("missing trigger step target"))?
                .1;
            let mut source = actions.copy_rename_sources(&step.source)?;
            rename_hide_target(&mut source);
            let result = if let TriggerStepKind::Update { set, .. } = &mut step.kind {
                let mut result = mem::take(set);
                for term in &mut result.0 {
                    term.name_kind = ExprNameKind::Span;
                }
                Some(result)
            } else {
                None
            };
            let mut scope = context.with_parse(|parse| {
                select_new(
                    parse,
                    core::sqliteint::SelectSpec {
                        result,
                        sources: source,
                        predicate: None,
                        group_by: ExprList::default(),
                        having: None,
                        order_by: ExprList::default(),
                        flags: SelectFlags::default(),
                        limit: None,
                    },
                )
            })?;
            if let TriggerStepKind::Update { set, .. } = &mut step.kind {
                let prepared = actions.prepare_rename_select(context, &mut scope);
                for term in &mut scope.result.0 {
                    term.name_kind = ExprNameKind::Name;
                }
                *set = mem::take(&mut scope.result);
                prepared?;
            } else {
                actions.prepare_rename_select(context, &mut scope)?;
            }
            let mut sources = scope.source;
            let target_source = sources
                .0
                .pop()
                .ok_or_else(|| internal("empty trigger scope"))?;
            for source in &mut step.source.0 {
                if let SourceBinding::Subquery(subquery) = &mut source.binding {
                    actions.prepare_rename_select(context, &mut subquery.select)?;
                }
                if let OnOrUsing::On(on) = &mut source.on_or_using {
                    resolve_trigger_exprs(
                        context,
                        actions,
                        Some(&mut sources),
                        None,
                        Some(on),
                        None,
                    )?;
                }
            }
            sources.0.push(target_source);
            for source in &mut step.source.0 {
                if let SourceArguments::TableFunction(args) = &mut source.arguments {
                    resolve_trigger_exprs(
                        context,
                        actions,
                        Some(&mut sources),
                        None,
                        None,
                        Some(args),
                    )?;
                }
            }
            match &mut step.kind {
                TriggerStepKind::Update { set, predicate } => {
                    resolve_trigger_exprs(
                        context,
                        actions,
                        Some(&mut sources),
                        None,
                        predicate.as_mut(),
                        Some(set),
                    )?;
                }
                TriggerStepKind::Delete { predicate } => {
                    resolve_trigger_exprs(
                        context,
                        actions,
                        Some(&mut sources),
                        None,
                        predicate.as_mut(),
                        None,
                    )?;
                }
                TriggerStepKind::Insert { upsert, .. } => {
                    for upsert in upsert {
                        context.with_upsert_target(target, None, |context, id| {
                            for list in [&mut upsert.target, &mut upsert.set] {
                                resolve_trigger_exprs(
                                    context,
                                    actions,
                                    Some(&mut sources),
                                    Some(id),
                                    None,
                                    list.as_mut(),
                                )?;
                            }
                            for expr in [&mut upsert.predicate, &mut upsert.target_where] {
                                resolve_trigger_exprs(
                                    context,
                                    actions,
                                    Some(&mut sources),
                                    Some(id),
                                    expr.as_mut(),
                                    None,
                                )?;
                            }
                            Ok(())
                        })?;
                    }
                }
                TriggerStepKind::Select(_) | TriggerStepKind::Returning(_) => {}
            }
        }
        Ok(())
    });
    context.with_parse(|p| {
        p.trigger_op = previous;
        Ok(())
    })?;
    result
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AlterFunction {
    CheckType,
    RenameColumn,
    RenameTable,
    RenameTest,
    DropColumn,
    QuoteFix,
    DropConstraint,
    Fail,
    AddConstraint,
    FindConstraint,
}

/// Scope live compiler/callback capabilities to a single internal function
/// invocation. No function definition captures a connection or AST owner.
pub trait AlterRuntime {
    /// Lend the live catalog with the connection authorizer suspended, including
    /// for SQL reentered by callbacks. Restore the prior setting on every exit.
    fn with_authorizer_suspended_schema<T>(
        &mut self,
        lock_all: bool,
        inspect: impl FnOnce(&mut dyn CompileHost) -> DbResult<T>,
    ) -> DbResult<T>;

    fn with_authorizer_suspended_sql<T>(
        &mut self,
        execute: impl FnOnce(&mut dyn SqlHost) -> DbResult<T>,
    ) -> DbResult<T>;

    fn has_deferred_foreign_key_violations(&self) -> bool;
}

/// Restores the connection's saved flags as soon as rename reductions end.
pub struct RenameDqsGuard(Option<Box<dyn FnOnce()>>);

impl RenameDqsGuard {
    pub fn new(restore: impl FnOnce() + 'static) -> Self {
        Self(Some(Box::new(restore)))
    }
}

impl Drop for RenameDqsGuard {
    fn drop(&mut self) {
        if let Some(restore) = self.0.take() {
            restore();
        }
    }
}

fn rename_column_parse_error(error: DbError, kind: &[u8], name: &[u8], when: &[u8]) -> DbError {
    if error.message_bytes().is_empty() {
        return error;
    }
    let space = if when.is_empty() {
        b"".as_slice()
    } else {
        b" "
    };
    error_parts(
        ResultCode::ERROR,
        &[
            b"error in ",
            kind,
            b" ",
            name,
            space,
            when,
            b": ",
            error.message_bytes(),
        ],
    )
}

fn sql_text(bytes: Vec<u8>) -> Value {
    Value::Text {
        bytes,
        encoding: Encoding::Utf8,
    }
}

fn c_text(bytes: &[u8]) -> &[u8] {
    &bytes[..bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len())]
}

fn argument_text(value: FunctionValue<'_>) -> DbResult<Option<Vec<u8>>> {
    value
        .copy_cell()?
        .value_text(Encoding::Utf8)?
        .map(|bytes| concat(&[c_text(bytes)]))
        .transpose()
}

fn rename_db(host: &dyn CompileHost, name: &[u8]) -> DbResult<DbId> {
    find_db_name(host.connection().databases, Some(name))?.ok_or_else(corrupt)
}

fn rename_parse_sql<T>(
    host: &mut dyn CompileHost,
    options: ParseOptions<'_>,
    sql: &[u8],
    db: DbId,
    inspect: impl FnOnce(&mut Context<'_, '_, '_>, RenameObject, &mut CompilerActions) -> DbResult<T>,
) -> DbResult<T> {
    Context::with_rename_reductions_and_actions(
        sql,
        host,
        db,
        options,
        &mut CompilerActions::default(),
        inspect,
    )
    .map_err(|error| error.error)
}

enum RewriteResult {
    Edited(Vec<u8>),
    JoinError(DbError),
}

fn discover_rewrite<'a, A: RenameServices>(
    context: &mut Context<'_, '_, '_>,
    actions: &mut A,
    object: RenameObject,
    input: &[u8],
    name: &'a [u8],
    operation: RenameOperation<'a>,
    edit: RenameEdit<'_>,
) -> DbResult<RewriteResult> {
    let mut discovery = Discover {
        context,
        actions,
        rename: RenameCtx::default(),
        operation,
        trigger_table: None,
        object_name: name,
        join_error: None,
    };
    discovery.visit(object)?;
    if let Some(error) = discovery.join_error {
        Ok(RewriteResult::JoinError(error))
    } else {
        rename_edit_sql(input, discovery.rename, edit).map(RewriteResult::Edited)
    }
}

#[derive(Clone, Copy)]
struct StoredObject<'a> {
    sql: &'a [u8],
    kind: &'a [u8],
    name: &'a [u8],
    database: &'a [u8],
    temporary: bool,
}

impl StoredObject<'_> {
    fn parse_db(self, host: &dyn CompileHost) -> DbResult<DbId> {
        if self.temporary {
            Ok(DbId::TEMP)
        } else {
            rename_db(host, self.database)
        }
    }

    fn rewrite_result(self, result: DbResult<RewriteResult>, writable: bool) -> DbResult<Value> {
        match result {
            Ok(RewriteResult::Edited(bytes)) => Ok(sql_text(bytes)),
            Ok(RewriteResult::JoinError(error)) => Err(error),
            Err(error) if writable && error.code == ResultCode::ERROR => {
                concat(&[self.sql]).map(sql_text)
            }
            Err(error) if error.code == ResultCode::ERROR => {
                Err(rename_column_parse_error(error, self.kind, self.name, b""))
            }
            Err(error) => Err(error),
        }
    }
}

fn rename_column_func(
    runtime: &mut impl AlterRuntime,
    options: ParseOptions<'_>,
    stored: StoredObject<'_>,
    table: &[u8],
    column: i32,
    new: &[u8],
    quote: bool,
) -> DbResult<Value> {
    let Ok(column) = u16::try_from(column) else {
        return Ok(Value::Null);
    };
    runtime.with_authorizer_suspended_schema(true, |host| {
        let Some(db) = table_database(host.connection().databases, stored.database)? else {
            return Ok(Value::Null);
        };
        let catalog = host.schema(db)?;
        let Some(target) = lookup_table_in_schema(catalog.schema, db, table) else {
            return Ok(Value::Null);
        };
        let version = (catalog.id, catalog.schema.generation, catalog.schema.cookie);
        let descriptor = host.table(target)?;
        if descriptor.schema != version.0 {
            return Err(DbError::new(ResultCode::SCHEMA, "schema has changed"));
        }
        let Some(old) = descriptor.columns.get(usize::from(column)) else {
            return Ok(Value::Null);
        };
        let old = copy_bytes(&old.name)?;
        let parse_db = stored.parse_db(host)?;
        let writable = writable_schema(host.connection().flags);
        let result = rename_parse_sql(
            host,
            options,
            stored.sql,
            parse_db,
            |context, object, actions| {
                let catalog = context.catalog_schema(db)?;
                if (catalog.id, catalog.schema.generation, catalog.schema.cookie) != version {
                    return Err(DbError::new(ResultCode::SCHEMA, "schema has changed"));
                }
                discover_rewrite(
                    context,
                    actions,
                    object,
                    stored.sql,
                    stored.name,
                    RenameOperation::Column {
                        name: table,
                        target,
                        column,
                        old: &old,
                    },
                    RenameEdit::Identifier {
                        name: new,
                        always_quote: quote,
                    },
                )
            },
        );
        stored.rewrite_result(result, writable)
    })
}

fn rename_table_func(
    runtime: &mut impl AlterRuntime,
    options: ParseOptions<'_>,
    stored: StoredObject<'_>,
    old: &[u8],
    new: &[u8],
) -> DbResult<Value> {
    runtime.with_authorizer_suspended_schema(true, |host| {
        let db = rename_db(host, stored.database)?;
        let parse_db = stored.parse_db(host)?;
        let flags = host.connection().flags;
        let result = rename_parse_sql(
            host,
            options,
            stored.sql,
            parse_db,
            |context, object, actions| {
                let target = find_table_in_schema(context, db, old)?;
                discover_rewrite(
                    context,
                    actions,
                    object,
                    stored.sql,
                    stored.name,
                    RenameOperation::Table {
                        name: old,
                        target,
                        legacy: flags.contains(ConnectionFlags::LEGACY_ALTER),
                        foreign_keys: flags.contains(ConnectionFlags::FOREIGN_KEYS),
                    },
                    RenameEdit::Identifier {
                        name: new,
                        always_quote: true,
                    },
                )
            },
        );
        stored.rewrite_result(result, writable_schema(flags))
    })
}

fn rename_quotefix_func(
    runtime: &mut impl AlterRuntime,
    options: ParseOptions<'_>,
    database: &[u8],
    sql: &[u8],
) -> DbResult<Value> {
    runtime.with_authorizer_suspended_schema(true, |host| {
        let db = rename_db(host, database)?;
        let writable = writable_schema(host.connection().flags);
        let result = rename_parse_sql(
            host,
            options,
            sql,
            db,
            |context, object, actions| {
                discover_rewrite(
                    context,
                    actions,
                    object,
                    sql,
                    b"",
                    RenameOperation::QuoteFix,
                    RenameEdit::DoubleQuotedStrings,
                )
            },
        );
        match result {
            Ok(RewriteResult::Edited(bytes)) => Ok(sql_text(bytes)),
            Err(error) if writable && error.code == ResultCode::ERROR => {
                concat(&[sql]).map(sql_text)
            }
            Err(error) => Err(error),
            _ => Err(internal("quote fix returned an invalid rewrite outcome")),
        }
    })
}

fn rename_table_test(
    runtime: &mut impl AlterRuntime,
    options: ParseOptions<'_>,
    stored: StoredObject<'_>,
    when: Option<&[u8]>,
    no_dqs: bool,
) -> DbResult<Value> {
    runtime.with_authorizer_suspended_schema(false, |host| {
        let db = rename_db(host, stored.database)?;
        let parse_db = stored.parse_db(host)?;
        let flags = host.connection().flags;
        let legacy = flags.contains(ConnectionFlags::LEGACY_ALTER);
        let dqs = ConnectionFlags::DQS_DDL.union(ConnectionFlags::DQS_DML);
        let guard = if no_dqs && flags.intersects(dqs) {
            Some(host.suspend_rename_dqs()?)
        } else {
            None
        };
        let result = Context::with_rename_reduction_scope(
            stored.sql,
            host,
            parse_db,
            options,
            &mut CompilerActions::default(),
            guard,
            |context, object, actions| {
                match object {
                    RenameObject::Table { id, .. } if !legacy => {
                        if let TableKind::View { mut select } =
                            context.take_transient_table(id)?.kind
                        {
                            actions.prepare_rename_select(context, &mut select)?;
                        }
                    }
                    RenameObject::Trigger(mut trigger) => {
                        let target = trigger_target(context, &trigger)?;
                        if !legacy {
                            rename_resolve_trigger(context, actions, &mut trigger, target)?;
                        }
                        if target.db == db {
                            return Ok(Value::Integer(1));
                        }
                    }
                    _ => {}
                }
                Ok(Value::Null)
            },
        )
        .map_err(|error| error.error);
        match result {
            Ok(value) => Ok(value),
            Err(error) => {
                if let Some(when) = when.filter(|_| !writable_schema(flags)) {
                    Err(rename_column_parse_error(
                        error,
                        stored.kind,
                        stored.name,
                        when,
                    ))
                } else {
                    Ok(Value::Null)
                }
            }
        }
    })
}

fn check_type_func(
    sql_host: &mut dyn SqlHost,
    db: &[u8],
    table: &[u8],
    column: &[u8],
    kind: &[u8],
) -> DbResult<Value> {
    let query = sqlite3_mprintf(
        b"SELECT typeof(\"%w\") FROM \"%w\".\"%w\" LIMIT 1",
        &[text(column), text(db), text(table)],
        &mut PrintfContext::default(),
    )?;
    let statement = sql_host
        .prepare(query.as_ref(), PrepareFlags::default())?
        .ok_or_else(|| internal("missing prepared statement for ALTER type check"))?;
    let result = (|| match sql_host.step(statement)? {
        StepOutcome::Done => Ok(Value::Null),
        StepOutcome::Row => {
            let actual = sql_host
                .column_text(statement, 0)?
                .ok_or_else(|| internal("typeof() returned SQL NULL"))?;
            Ok(if actual.eq_ignore_ascii_case(kind) {
                Value::Null
            } else {
                Value::Integer(1)
            })
        }
    })();
    let finalized = sql_host.finalize(statement);
    result.and_then(|value| finalized.map(|()| value))
}

fn fail_constraint_func(message: Option<Vec<u8>>, code: i32) -> DbResult<Value> {
    let code = ResultCode(code);
    if code.0 <= 0 {
        return message
            .map_or_else(|| concat(&[canonical_error_message(code).as_bytes()]), Ok)
            .map(sql_text);
    }
    Err(match message {
        Some(message) => DbError::from_bytes(code, message),
        None => DbError::new(code, canonical_error_message(code)),
    })
}

fn canonical_error_message(code: ResultCode) -> &'static str {
    const ABORT_ROLLBACK: ResultCode = ResultCode(ResultCode::ABORT.0 | (2 << 8));
    match code {
        ABORT_ROLLBACK => "abort due to ROLLBACK",
        ResultCode::ROW => "another row available",
        ResultCode::DONE => "no more rows available",
        _ => match code.primary() {
            ResultCode::OK => "not an error",
            ResultCode::ERROR => "SQL logic error",
            ResultCode::PERM => "access permission denied",
            ResultCode::ABORT => "query aborted",
            ResultCode::BUSY => "database is locked",
            ResultCode::LOCKED => "database table is locked",
            ResultCode::NOMEM => "out of memory",
            ResultCode::READONLY => "attempt to write a readonly database",
            ResultCode::INTERRUPT => "interrupted",
            ResultCode::IOERR => "disk I/O error",
            ResultCode::CORRUPT => "database disk image is malformed",
            ResultCode::NOTFOUND => "unknown operation",
            ResultCode::FULL => "database or disk is full",
            ResultCode::CANTOPEN => "unable to open database file",
            ResultCode::PROTOCOL => "locking protocol",
            ResultCode::SCHEMA => "database schema has changed",
            ResultCode::TOOBIG => "string or blob too big",
            ResultCode::CONSTRAINT => "constraint failed",
            ResultCode::MISMATCH => "datatype mismatch",
            ResultCode::MISUSE => "bad parameter or other API misuse",
            ResultCode::AUTH => "authorization denied",
            ResultCode::RANGE => "column index out of range",
            ResultCode::NOTADB => "file is not a database",
            ResultCode::NOTICE => "notification message",
            ResultCode::WARNING => "warning message",
            _ => "unknown error",
        },
    }
}

impl AlterFunction {
    const ALL: [(Self, &'static [u8], i16); 10] = [
        (Self::CheckType, b"sqlite_check_type", 4),
        (Self::RenameColumn, b"sqlite_rename_column", 9),
        (Self::RenameTable, b"sqlite_rename_table", 7),
        (Self::RenameTest, b"sqlite_rename_test", 7),
        (Self::DropColumn, b"sqlite_drop_column", 3),
        (Self::QuoteFix, b"sqlite_rename_quotefix", 2),
        (Self::DropConstraint, b"sqlite_drop_constraint", 2),
        (Self::Fail, b"sqlite_fail", 2),
        (Self::AddConstraint, b"sqlite_add_constraint", 3),
        (Self::FindConstraint, b"sqlite_find_constraint", 2),
    ];

    fn stateless(self, arguments: &[FunctionValue<'_>]) -> DbResult<Option<Value>> {
        let value = match (self, arguments) {
            (Self::Fail, [message, code]) => {
                fail_constraint_func(argument_text(*message)?, code.int_value() as i32)?
            }
            (Self::FindConstraint, [sql, name]) => {
                match (argument_text(*sql)?, argument_text(*name)?) {
                    (Some(sql), Some(name)) => {
                        Value::Integer(i64::from(find_constraint_func(&sql, &name)?))
                    }
                    _ => Value::Null,
                }
            }
            (Self::AddConstraint, [sql, definition, column]) => match argument_text(*sql)? {
                Some(sql) => sql_text(add_constraint_func(
                    &sql,
                    &argument_text(*definition)?.unwrap_or_default(),
                    column.int_value() as i32,
                )?),
                None => Value::Null,
            },
            (Self::Fail | Self::FindConstraint | Self::AddConstraint, _) => {
                return Err(internal("invalid ALTER internal function arity"));
            }
            _ => return Ok(None),
        };
        Ok(Some(value))
    }

    fn invoke(
        self,
        runtime: &mut impl AlterRuntime,
        options: ParseOptions<'_>,
        arguments: &[FunctionValue<'_>],
    ) -> DbResult<Value> {
        let (_, _, arity) = Self::ALL
            .iter()
            .find(|(function, _, _)| *function == self)
            .ok_or_else(|| internal("unknown ALTER internal function"))?;
        if arguments.len() != *arity as usize {
            return Err(internal("invalid ALTER internal function arity"));
        }
        let string = |index: usize| argument_text(arguments[index]);
        let number = |index: usize| arguments[index].int_value() as i32;
        let flag = |index| number(index) != 0;
        match self {
            Self::Fail | Self::FindConstraint | Self::AddConstraint => self
                .stateless(arguments)?
                .ok_or_else(|| internal("missing stateless ALTER operation")),
            Self::DropConstraint => {
                let Some(sql) = string(0)? else {
                    return Ok(Value::Null);
                };
                let argument = arguments[1].copy_cell()?;
                let name;
                let constraint =
                    if matches!(argument.value_ref()?, core::vdbemem::ValueRef::Integer(_)) {
                        ConstraintTarget::NotNull(number(1))
                    } else if let Some(text) = string(1)? {
                        name = text;
                        ConstraintTarget::Named(name.as_slice())
                    } else {
                        skip_create_table(&sql)?;
                        return Ok(sql_text(sql));
                    };
                drop_constraint_func(
                    &sql,
                    constraint,
                    runtime.has_deferred_foreign_key_violations(),
                )
                .map(sql_text)
            }
            Self::CheckType => {
                let (Some(db), Some(table), Some(column), Some(kind)) =
                    (string(0)?, string(1)?, string(2)?, string(3)?)
                else {
                    return Ok(Value::Null);
                };
                runtime.with_authorizer_suspended_sql(|host| {
                    check_type_func(host, &db, &table, &column, &kind)
                })
            }
            Self::RenameColumn => {
                let (Some(sql), Some(database), Some(table), Some(new)) =
                    (string(0)?, string(3)?, string(4)?, string(6)?)
                else {
                    return Ok(Value::Null);
                };
                let kind = string(1)?.unwrap_or_default();
                let name = string(2)?.unwrap_or_default();
                let stored = StoredObject {
                    sql: &sql,
                    kind: &kind,
                    name: &name,
                    database: &database,
                    temporary: flag(8),
                };
                rename_column_func(runtime, options, stored, &table, number(5), &new, flag(7))
            }
            Self::RenameTable => {
                let (Some(database), Some(sql), Some(old), Some(new)) =
                    (string(0)?, string(3)?, string(4)?, string(5)?)
                else {
                    return Ok(Value::Null);
                };
                let kind = string(1)?.unwrap_or_default();
                let name = string(2)?.unwrap_or_default();
                let stored = StoredObject {
                    sql: &sql,
                    kind: &kind,
                    name: &name,
                    database: &database,
                    temporary: flag(6),
                };
                rename_table_func(runtime, options, stored, &old, &new)
            }
            Self::RenameTest => {
                let (Some(database), Some(sql)) = (string(0)?, string(1)?) else {
                    return Ok(Value::Null);
                };
                let kind = string(2)?.unwrap_or_default();
                let name = string(3)?.unwrap_or_default();
                let when = string(5)?;
                let stored = StoredObject {
                    sql: &sql,
                    kind: &kind,
                    name: &name,
                    database: &database,
                    temporary: flag(4),
                };
                rename_table_test(runtime, options, stored, when.as_deref(), flag(6))
            }
            Self::QuoteFix => {
                let (Some(database), Some(sql)) = (string(0)?, string(1)?) else {
                    return Ok(Value::Null);
                };
                rename_quotefix_func(runtime, options, &database, &sql)
            }
            Self::DropColumn => {
                let sql = string(1)?.ok_or_else(|| {
                    DbError::new(ResultCode::NOMEM, "missing stored CREATE statement")
                })?;
                let db = u8::try_from(number(0))
                    .ok()
                    .and_then(DbId::new)
                    .ok_or_else(corrupt)?;
                runtime.with_authorizer_suspended_schema(false, |host| {
                    if db.index() >= host.connection().databases.len() {
                        return Err(corrupt());
                    }
                    rename_parse_sql(host, options, &sql, db, |context, object, _| {
                        drop_column_func(context, object, &sql, number(2)).map(sql_text)
                    })
                })
                .map_err(|error| DbError::new(error.code, canonical_error_message(error.code)))
            }
        }
    }
}

/// Handle ALTER scalars from `VmHost::invoke_internal_scalar`; unrelated
/// internal functions remain the responsibility of their own providers.
pub fn invoke_alter_scalar(
    runtime: &mut impl AlterRuntime,
    options: ParseOptions<'_>,
    function: &FuncDef,
    args: &[FunctionValue<'_>],
) -> DbResult<Option<Value>> {
    if function.flags & SQLITE_FUNC_INTERNAL == 0 {
        return Ok(None);
    }
    let Some(&(alter, _, _)) = AlterFunction::ALL.iter().find(|(_, name, arity)| {
        function.arity == *arity && function.name.eq_ignore_ascii_case(name)
    }) else {
        return Ok(None);
    };
    alter.invoke(runtime, options, args).map(Some)
}

/// Register ALTER's internal scalars alongside the engine's other builtins.
/// Stateful operations are serviced by the VM host, not by these definitions.
pub fn sqlite3_alter_functions(builtins: &mut FuncDefHash) -> DbResult<()> {
    for (function, name, arity) in AlterFunction::ALL {
        builtins.insert(FuncDef::builtin(
            Arc::from(name),
            arity,
            BuiltinFunction::Internal,
            FunctionImplementation::Scalar(Arc::new(move |context, arguments| {
                match function.stateless(arguments) {
                    Ok(Some(value)) => context.set_result(value),
                    Ok(None) => {
                        context.set_error(internal("ALTER scalar requires the scoped VM host"))
                    }
                    Err(error)
                        if error.code == ResultCode::NOMEM
                            && !matches!(function, AlterFunction::Fail) =>
                    {
                        context.set_error_nomem()
                    }
                    Err(error) => context.set_error(error),
                }
            })),
        ))?;
    }
    Ok(())
}

#[cfg(test)]
mod native_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{ExprId, ExprOrigin};
    use core::vdbemem::Mem;

    use crate::delete::tests::{column, Host};

    #[test]
    fn trims_fragment_without_looking_inside_quoted_tokens() {
        assert_eq!(
            alter_rtrim_fragment(b"b TEXT DEFAULT '--;/*x*/' /* kept */ ; -- tail\n /* open"),
            b"b TEXT DEFAULT '--;/*x*/' /* kept */"
        );
        assert_eq!(alter_rtrim_fragment(b" -- nothing\n; "), b"");
    }

    #[test]
    fn inserts_constraints_at_the_correct_delimiter() {
        let sql = b"CREATE TABLE t(a TEXT DEFAULT (printf('%s,%s',1,2)), b INT, CHECK(b>0)) STRICT";
        assert_eq!(
            add_constraint_func(sql, b"NOT NULL ON CONFLICT FAIL", 1).unwrap(),
            b"CREATE TABLE t(a TEXT DEFAULT (printf('%s,%s',1,2)), b INT NOT NULL ON CONFLICT FAIL, CHECK(b>0)) STRICT"
        );
        assert_eq!(
            add_constraint_func(sql, b"CONSTRAINT c CHECK(length(a)>0)", -1).unwrap(),
            b"CREATE TABLE t(a TEXT DEFAULT (printf('%s,%s',1,2)), b INT, CHECK(b>0), CONSTRAINT c CHECK(length(a)>0)) STRICT"
        );
        assert_eq!(
            add_constraint_func(b"CREATE TABLE t(a CHECK((1)", b"NOT NULL", 0)
                .unwrap_err()
                .code,
            ResultCode::CORRUPT
        );
    }

    #[test]
    fn drops_quoted_checks_and_not_null_without_disturbing_adjacent_constraints() {
        let sql = b"CREATE TABLE t(a CONSTRAINT \"Zip\"\"Code\" CHECK (a IN (1, 2)) NOT NULL ON CONFLICT FAIL, b)";
        assert!(find_constraint_func(sql, b"zip\"code").unwrap());
        assert!(!find_constraint_func(sql, b"ZipCode").unwrap());
        assert_eq!(
            drop_constraint_func(sql, ConstraintTarget::Named(b"zip\"CODE"), false).unwrap(),
            b"CREATE TABLE t(a NOT NULL ON CONFLICT FAIL, b)"
        );
        assert_eq!(
            drop_constraint_func(sql, ConstraintTarget::NotNull(0), false).unwrap(),
            b"CREATE TABLE t(a CONSTRAINT \"Zip\"\"Code\" CHECK (a IN (1, 2)), b)"
        );
        assert_eq!(
            drop_constraint_func(sql, ConstraintTarget::NotNull(1), false).unwrap(),
            sql
        );
    }

    #[test]
    fn foreign_key_actions_and_deferrability_are_one_constraint() {
        let sql = b"CREATE TABLE t(a, b, CONSTRAINT fk FOREIGN KEY (a) \
                    REFERENCES generated(x) ON UPDATE SET DEFAULT NOT DEFERRABLE INITIALLY IMMEDIATE)";
        assert_eq!(
            drop_constraint_func(sql, ConstraintTarget::Named(b"FK"), false).unwrap(),
            b"CREATE TABLE t(a, b)"
        );
        assert_eq!(
            drop_constraint_func(sql, ConstraintTarget::Named(b"fk"), true)
                .unwrap_err()
                .message_bytes(),
            b"cannot drop foreign key fk: deferred foreign key violations are pending"
        );
        let unique = b"CREATE TABLE t(a CONSTRAINT u UNIQUE, b)";
        assert_eq!(
            drop_constraint_func(unique, ConstraintTarget::Named(b"u"), false)
                .unwrap_err()
                .message_bytes(),
            b"constraint may not be dropped: u"
        );
        assert_eq!(
            drop_constraint_func(unique, ConstraintTarget::Named(b"missing"), false)
                .unwrap_err()
                .message_bytes(),
            b"no such constraint: missing"
        );
    }

    fn token(sql: &[u8], offset: usize, len: usize) -> Token<'_> {
        Token {
            bytes: &sql[offset..offset + len],
            offset,
        }
    }

    #[test]
    fn rename_edits_only_mapped_tokens_and_preserves_quote_boundaries() {
        let sql = b"SELECT old, [old]\"alias\", 'old', t.old";
        let mut parse = Parse::default();
        parse.tail.mode = ParseMode::Rename;
        let first = RenameTarget::Expression(ExprId(1));
        let moved = RenameTarget::Expression(ExprId(2));
        let bracketed = RenameTarget::Expression(ExprId(3));
        let removed = RenameTarget::Expression(ExprId(4));
        sqlite3_rename_token_map(&mut parse, first, token(sql, 7, 3)).unwrap();
        sqlite3_rename_token_map(&mut parse, bracketed, token(sql, 12, 5)).unwrap();
        sqlite3_rename_token_map(&mut parse, removed, token(sql, sql.len() - 3, 3)).unwrap();
        sqlite3_rename_token_remap(&mut parse, first, Some(moved));
        sqlite3_rename_token_remap(&mut parse, removed, None);
        let mut rename = RenameCtx::default();
        for key in [bracketed, first, moved, removed] {
            rename
                .find(&mut parse.tail.rename_tokens, Some(key))
                .unwrap();
        }
        assert_eq!(
            rename_edit_sql(
                sql,
                rename,
                RenameEdit::Identifier {
                    name: b"new",
                    always_quote: false
                }
            )
            .unwrap(),
            b"SELECT new, \"new\" \"alias\", 'old', t.old"
        );

        let sql = b"SELECT \"\xff'\"'alias'";
        let rename = RenameCtx {
            selected: vec![token(sql, 7, 4)],
        };
        assert_eq!(
            rename_edit_sql(sql, rename, RenameEdit::DoubleQuotedStrings).unwrap(),
            b"SELECT '\xff''' 'alias'"
        );
    }

    fn rewrite_native(sql: &[u8], operation: RenameOperation<'_>) -> Vec<u8> {
        let mut host = Host::new();
        host.parent.columns = vec![
            column(b"first parent", Affinity::Integer),
            column(b"second parent", Affinity::Integer),
        ];
        host.parent.non_virtual_columns = 2;
        host.parent.row_estimate = core::util::log_est(1024);
        let rewrite = rename_parse_sql(
            &mut host, ParseOptions::default(), sql, DbId::MAIN,
            |context, object, actions| {
                discover_rewrite(
                    context,
                    actions,
                    object,
                    sql,
                    b"",
                    operation,
                    RenameEdit::Identifier {
                        name: b"renamed",
                        always_quote: false,
                    },
                )
            },
        )
        .unwrap();
        let RewriteResult::Edited(sql) = rewrite else {
            panic!("expected rewritten DDL");
        };
        sql
    }

    #[test]
    fn native_rename_rewrites_explicit_child_and_parent_foreign_key_columns() {
        use crate::delete::tests::{CHILD, PARENT};
        let sql = b"CREATE TABLE child([first child], [second child], z REFERENCES p(`second parent`), \
                    FOREIGN KEY ([first child], [second child]) REFERENCES p([first parent], \"second parent\"), \
                    FOREIGN KEY (z) REFERENCES other(\"second parent\"));";
        assert_eq!(
            rewrite_native(sql, RenameOperation::Column {
                name: b"p", target: PARENT, column: 1, old: b"second parent",
            }),
            b"CREATE TABLE child([first child], [second child], z REFERENCES p(\"renamed\"), \
              FOREIGN KEY ([first child], [second child]) REFERENCES p([first parent], \"renamed\"), \
              FOREIGN KEY (z) REFERENCES other(\"second parent\"));"
        );
        assert_eq!(
            rewrite_native(sql, RenameOperation::Column {
                name: b"child", target: CHILD, column: 1, old: b"second child",
            }),
            b"CREATE TABLE child([first child], \"renamed\", z REFERENCES p(`second parent`), \
              FOREIGN KEY ([first child], \"renamed\") REFERENCES p([first parent], \"second parent\"), \
              FOREIGN KEY (z) REFERENCES other(\"second parent\"));"
        );
    }

    #[test]
    fn native_rename_rewrites_the_on_table_in_stored_index_and_trigger_sql() {
        use crate::delete::tests::PARENT;
        for (sql, expected) in [
            (
                &b"CREATE INDEX ix ON [p] ([first parent]);"[..],
                &b"CREATE INDEX ix ON \"renamed\" ([first parent]);"[..],
            ),
            (
                &b"CREATE TRIGGER tr AFTER INSERT ON main.[p] BEGIN SELECT 'p'; END;"[..],
                &b"CREATE TRIGGER tr AFTER INSERT ON main.\"renamed\" BEGIN SELECT 'p'; END;"[..],
            ),
        ] {
            assert_eq!(
                rewrite_native(sql, RenameOperation::Table {
                    name: b"p", target: Some(PARENT), legacy: true, foreign_keys: false,
                }),
                expected
            );
        }
    }

    #[test]
    fn native_rename_rewrites_table_qualifiers_without_rewriting_aliases() {
        use crate::delete::tests::PARENT;

        for (sql, renamed_table, renamed_column) in [
            (
                b"CREATE VIEW v AS SELECT p.[first parent], main.[p].[second parent] FROM p;".as_slice(),
                b"CREATE VIEW v AS SELECT renamed.[first parent], main.\"renamed\".[second parent] FROM renamed;".as_slice(),
                b"CREATE VIEW v AS SELECT p.\"renamed\", main.[p].[second parent] FROM p;".as_slice(),
            ),
            (
                b"CREATE VIEW v AS SELECT p.[first parent] FROM p AS p;",
                b"CREATE VIEW v AS SELECT p.[first parent] FROM renamed AS p;",
                b"CREATE VIEW v AS SELECT p.\"renamed\" FROM p AS p;",
            ),
            (
                b"CREATE VIEW v AS SELECT 1 FROM p LEFT JOIN (SELECT 1) AS q ON p.[first parent];",
                b"CREATE VIEW v AS SELECT 1 FROM renamed LEFT JOIN (SELECT 1) AS q ON renamed.[first parent];",
                b"CREATE VIEW v AS SELECT 1 FROM p LEFT JOIN (SELECT 1) AS q ON p.\"renamed\";",
            ),
        ] {
            assert_eq!(
                rewrite_native(sql, RenameOperation::Table {
                    name: b"p", target: Some(PARENT), legacy: false, foreign_keys: false,
                }),
                renamed_table
            );
            assert_eq!(
                rewrite_native(sql, RenameOperation::Column {
                    name: b"p", target: PARENT, column: 0, old: b"first parent",
                }),
                renamed_column
            );
        }
    }

    #[test]
    fn native_rename_qualified_star_has_only_a_table_token() {
        use crate::delete::tests::PARENT;

        for (sql, renamed_table) in [
            (
                b"CREATE VIEW v AS SELECT p.* FROM p;".as_slice(),
                b"CREATE VIEW v AS SELECT renamed.* FROM renamed;".as_slice(),
            ),
            (
                b"CREATE VIEW v AS SELECT p.* FROM p AS p;",
                b"CREATE VIEW v AS SELECT p.* FROM renamed AS p;",
            ),
        ] {
            assert_eq!(
                rewrite_native(
                    sql,
                    RenameOperation::Table {
                        name: b"p",
                        target: Some(PARENT),
                        legacy: false,
                        foreign_keys: false,
                    }
                ),
                renamed_table,
            );
            assert_eq!(
                rewrite_native(
                    sql,
                    RenameOperation::Column {
                        name: b"p",
                        target: PARENT,
                        column: 0,
                        old: b"first parent",
                    }
                ),
                sql,
            );
        }
    }

    #[test]
    fn native_rename_preserves_trigger_pseudo_table_qualifiers() {
        use crate::delete::tests::PARENT;

        let sql = b"CREATE TRIGGER tr AFTER UPDATE ON p \
                    WHEN old.[first parent] <> new.[first parent] BEGIN SELECT 1; END;";
        assert_eq!(
            rewrite_native(sql, RenameOperation::Table {
                name: b"p", target: Some(PARENT), legacy: false, foreign_keys: false,
            }),
            b"CREATE TRIGGER tr AFTER UPDATE ON renamed \
              WHEN old.[first parent] <> new.[first parent] BEGIN SELECT 1; END;"
        );
        assert_eq!(
            rewrite_native(sql, RenameOperation::Column {
                name: b"p", target: PARENT, column: 0, old: b"first parent",
            }),
            b"CREATE TRIGGER tr AFTER UPDATE ON p \
              WHEN old.\"renamed\" <> new.\"renamed\" BEGIN SELECT 1; END;"
        );
    }

    #[test]
    fn native_rename_tracks_each_self_join_and_update_from_occurrence() {
        use crate::delete::tests::PARENT;
        let operation = RenameOperation::Table {
            name: b"p", target: Some(PARENT), legacy: false, foreign_keys: false,
        };
        assert_eq!(
            rewrite_native(b"CREATE VIEW v AS SELECT 1 FROM p AS l JOIN p AS r ON 1;", operation),
            b"CREATE VIEW v AS SELECT 1 FROM renamed AS l JOIN renamed AS r ON 1;"
        );
        assert_eq!(
            rewrite_native(
                b"CREATE TRIGGER tr AFTER INSERT ON p BEGIN \
                  UPDATE p SET [first parent] = 1 FROM p AS l JOIN p AS r ON 1; END;",
                operation,
            ),
            b"CREATE TRIGGER tr AFTER INSERT ON renamed BEGIN \
              UPDATE renamed SET [first parent] = 1 FROM renamed AS l JOIN renamed AS r ON 1; END;"
        );
    }

    #[test]
    fn native_rename_tracks_named_and_vector_set_entries_and_trigger_column_lists() {
        use crate::delete::tests::PARENT;
        assert_eq!(
            rewrite_native(
                b"CREATE TRIGGER tr AFTER UPDATE OF [second parent] ON p BEGIN \
                  UPDATE p SET [first parent] = 1, ([second parent]) = (2); \
                  INSERT INTO p([first parent], [second parent]) VALUES (1, 2); END;",
                RenameOperation::Column {
                    name: b"p", target: PARENT, column: 1, old: b"second parent",
                },
            ),
            b"CREATE TRIGGER tr AFTER UPDATE OF \"renamed\" ON p BEGIN \
              UPDATE p SET [first parent] = 1, (\"renamed\") = (2); \
              INSERT INTO p([first parent], \"renamed\") VALUES (1, 2); END;"
        );
    }

    #[test]
    fn alter_not_null_column_lookup_distinguishes_ignore_from_denial() {
        use crate::spine::CompileState;
        for (decision, expected, code) in [
            (Ok(AuthorizerDecision::Ignore), Some(0), None),
            (Ok(AuthorizerDecision::Deny), None, Some(ResultCode::AUTH)),
            (Err(DbError::new(ResultCode::ERROR, "authorizer malfunction")), None, Some(ResultCode::ERROR)),
        ] {
            let mut host = Host::new();
            host.parent.columns = vec![column(b"a", Affinity::Integer)];
            host.alter_auth = Some(decision);
            let mut parse = Parse::default();
            let mut state = CompileState::new(&mut host, &mut parse, 0);
            let mut context = Context::new(&mut state, ParseOptions::default(), Default::default(), 0);
            let source = SrcList(vec![SrcItem { name: Some(Box::from(&b"p"[..])), ..SrcItem::default() }]);
            let alter = alter_find_table(&mut context, &source).unwrap();
            assert_eq!(alter_find_col(&mut context, &alter, token(b"a", 0, 1)).unwrap(), expected);
            assert_eq!(parse.error.as_ref().map(|error| error.code), code);
        }
    }

    #[test]
    fn unmap_descends_into_original_selects_but_not_copied_view_bodies() {
        let expr = |offset| {
            Expr::new(
                ExprOp::Token(syntax::parse::TK_ID),
                ExprOrigin::Offset(offset),
            )
        };
        let sql = b"a b c";
        let mut tree = expr(0);
        tree.arguments = ExprArguments::Select(Box::new(Select {
            predicate: Some(expr(2)),
            prior: Some(Box::new(Select {
                predicate: Some(expr(4)),
                flags: SelectFlags::VIEW,
                ..Select::default()
            })),
            ..Select::default()
        }));
        let mut parse = Parse::default();
        parse.tail.mode = ParseMode::Rename;
        for offset in [0, 2, 4] {
            sqlite3_rename_token_map(
                &mut parse,
                RenameTarget::Expression(ExprId(offset as u32)),
                token(sql, offset, 1),
            )
            .unwrap();
        }
        {
            let mut host = Host::new();
            let tail = mem::take(&mut parse.tail);
            let mut state = crate::spine::CompileState::new(&mut host, &mut parse, 0);
            let mut context = Context::new(&mut state, ParseOptions::default(), tail, 0);
            let frame = crate::window::window_alloc(
                &mut CompilerActions::default(),
                |actions, expr| unmap_rename_expr(&mut context, actions, expr),
                core::sqliteint::WindowFrame::Rows,
                FrameBound::Preceding(Box::new(tree)),
                FrameBound::Current,
                core::sqliteint::FrameExclude::Unspecified,
                0,
            ).unwrap();
            assert!(matches!(frame.start, FrameBound::Preceding(expr) if expr.op == ExprOp::Token(syntax::parse::TK_NULL)));
            let tail = context.into_tail();
            drop(state);
            parse.tail = tail;
        }
        assert_eq!(parse.tail.mode, ParseMode::Rename);
        for offset in [0, 2] {
            assert!(parse
                .tail
                .rename_tokens
                .lookup(RenameTarget::Expression(ExprId(offset)))
                .is_none());
        }
        assert_eq!(
            parse
                .tail
                .rename_tokens
                .lookup(RenameTarget::Expression(ExprId(4))),
            Some(token(sql, 4, 1))
        );
    }

    struct Runtime(Host, bool);

    impl AlterRuntime for Runtime {
        fn with_authorizer_suspended_schema<T>(
            &mut self,
            lock_all: bool,
            inspect: impl FnOnce(&mut dyn CompileHost) -> DbResult<T>,
        ) -> DbResult<T> {
            assert_eq!(lock_all, self.1);
            inspect(&mut self.0)
        }

        fn with_authorizer_suspended_sql<T>(
            &mut self,
            _: impl FnOnce(&mut dyn SqlHost) -> DbResult<T>,
        ) -> DbResult<T> {
            unreachable!()
        }

        fn has_deferred_foreign_key_violations(&self) -> bool {
            unreachable!()
        }
    }

    fn call_alter(
        runtime: &mut Runtime,
        name: &[u8],
        values: impl IntoIterator<Item = Value>,
    ) -> DbResult<Value> {
        let mut builtins = FuncDefHash::default();
        sqlite3_alter_functions(&mut builtins).unwrap();
        let definition = builtins.overloads(name).next().unwrap();
        let cells: Vec<_> = values
            .into_iter()
            .map(|value| Mem::from_value(value, ValueSettings::default()))
            .collect();
        let arguments: Vec<_> = cells.iter().map(Mem::callback_value).collect();
        invoke_alter_scalar(runtime, ParseOptions::default(), definition, &arguments)
            .map(|value| value.expect("registered ALTER scalar"))
    }

    #[test]
    fn drop_constraint_validates_the_create_prefix_even_for_null() {
        let mut runtime = Runtime(Host::new(), false);
        let mut drop = |sql| call_alter(&mut runtime, b"sqlite_drop_constraint", [sql, Value::Null]);
        assert_eq!(
            drop(sql_text(b"not ddl".to_vec())).unwrap_err(),
            DbError::new(ResultCode::CORRUPT, "database disk image is malformed"),
        );
        let ddl = sql_text(b"CREATE TABLE p(a CHECK (a > 0))".to_vec());
        assert_eq!(drop(ddl.clone()).unwrap(), ddl);
        assert_eq!(drop(Value::Null).unwrap(), Value::Null);
    }

    #[test]
    fn rename_column_checks_the_live_target_before_parsing_stored_ddl() {
        let mut host = Host::new();
        host.parent.columns.push(column(b"a", Affinity::Integer));
        host.parent.non_virtual_columns = 1;
        let mut runtime = Runtime(host, true);
        let mut rename = |db: &[u8], table: &[u8], column| {
            let text = |value: &[u8]| sql_text(value.to_vec());
            call_alter(
                &mut runtime,
                b"sqlite_rename_column",
                [
                    text(b"not CREATE"),
                    text(b"table"),
                    text(b"p"),
                    text(db),
                    text(table),
                    Value::Integer(column),
                    text(b"new"),
                    Value::Integer(0),
                    Value::Integer(0),
                ],
            )
        };
        assert_eq!(rename(b"main", b"missing", 0).unwrap(), Value::Null);
        assert_eq!(rename(b"main", b"p", 1).unwrap(), Value::Null);
        assert_eq!(rename(b"missing", b"p", 0).unwrap(), Value::Null);
        assert_eq!(
            rename(b"main", b"p", 0).unwrap_err().code,
            ResultCode::CORRUPT,
        );
    }

    #[test]
    fn drop_column_uses_scoped_reduction_offsets_and_preserves_table_checks() {
        let sql = b"CREATE TABLE p(a CHECK (a IN (1,2)), b TEXT, CHECK (a>0))";
        let mut builtins = FuncDefHash::default();
        sqlite3_alter_functions(&mut builtins).unwrap();
        let definition = builtins.overloads(b"sqlite_drop_column").next().unwrap();
        let drop = |index| {
            let settings = ValueSettings::default();
            let db = Mem::from_value(Value::Integer(DbId::MAIN.index() as i64), settings);
            let sql = Mem::from_value(sql_text(sql.to_vec()), settings);
            let column = Mem::from_value(Value::Integer(index), settings);
            invoke_alter_scalar(
                &mut Runtime(Host::new(), false),
                ParseOptions::default(),
                definition,
                &[
                    db.callback_value(),
                    sql.callback_value(),
                    column.callback_value(),
                ],
            )
        };
        assert_eq!(
            drop(1).unwrap(),
            Some(sql_text(
                b"CREATE TABLE p(a CHECK (a IN (1,2)), CHECK (a>0))".to_vec()
            ))
        );
        assert_eq!(
            drop(0).unwrap(),
            Some(sql_text(b"CREATE TABLE p(b TEXT, CHECK (a>0))".to_vec()))
        );
        assert_eq!(drop(2).unwrap_err().code, ResultCode::CORRUPT);
    }

    #[test]
    fn registered_failure_callback_preserves_message_and_extended_code() {
        let mut builtins = FuncDefHash::default();
        sqlite3_alter_functions(&mut builtins).unwrap();
        let definition = builtins.overloads(b"sqlite_fail").next().unwrap();
        assert_eq!(definition.arity, 2);
        assert_ne!(definition.flags & SQLITE_FUNC_INTERNAL, 0);
        let settings = ValueSettings::default();
        let message = Mem::from_value(sql_text(b"bad \xff constraint".to_vec()), settings);
        let code = Mem::from_value(
            Value::Integer(i64::from(ResultCode::CONSTRAINT_TRIGGER.0)),
            settings,
        );
        let error = Mem::from_value(Value::Null, settings)
            .call_scalar(
                definition,
                &[message.callback_value(), code.callback_value()],
                None,
            )
            .unwrap_err();
        assert_eq!(error.code, ResultCode::CONSTRAINT_TRIGGER);
        assert_eq!(error.message_bytes(), b"bad \xff constraint");

        for value in [0, -1] {
            let code = Mem::from_value(Value::Integer(value), settings);
            let mut output = Mem::from_value(Value::Null, settings);
            output
                .call_scalar(definition, &[message.callback_value(), code.callback_value()], None)
                .unwrap();
            assert_eq!(
                output.value_text(Encoding::Utf8).unwrap(),
                Some(b"bad \xff constraint".as_slice()),
            );
        }
        let mut output = Mem::from_value(Value::Null, settings);
        let null = Mem::from_value(Value::Null, settings);
        let error = output
            .call_scalar(definition, &[null.callback_value(), code.callback_value()], None)
            .unwrap_err();
        assert_eq!(error, DbError::new(ResultCode::CONSTRAINT_TRIGGER, "constraint failed"));
    }
}
